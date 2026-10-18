(* Distributed under the terms of the MIT license. *)
(** Acceptance soundness for neutral case comparison. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique
  PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution
  PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv
  PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICUnivSubstitutionConv PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
  TemplateConversionContexts TemplateConversionInference TemplateConversionInferenceSoundness
  TemplateConversionTelescope TemplateConversionGlobalSoundness TemplateConversionEnvironment
  TemplateConversionCase TemplateConversionCaseTransport TemplateConversionProjection
  TemplateConversionSpine TemplateConversionSyntactic TemplateMetadataCompleteness
  TemplateConversionVariables TemplateConversionBlock TemplateConversionHeadReduction.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

From MetaRocq.SafeChecker Require Import TemplateConversionSimulation TemplateConversionComparison TemplateConversionCorrectness TemplateElaborationCompleteness PCUICConversionCongruence PCUICSafeConversionComplete.


From MetaRocq.PCUIC Require Import PCUICCaseInstantiation PCUICRenameTyp PCUICUnivSubst PCUICLiftSubst PCUICEquality.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.

Lemma template_context_arguments_trans Δ k :
 template_context_arguments (trans_local Δ) k = map trans (to_extended_list_k Δ k).
Proof.
 induction Δ as [|[na [b|] A s] Δ ih] in k |- *;
   rw ?to_extended_list_k_cons;
   cbn [trans_local map trans_decl template_context_arguments];
   rw ?map_app ?ih; reflexivity.
Qed.

Lemma template_extended_names names Δ k
 (size : #|names| = #|Δ|) :
 to_extended_list_k (map2 set_binder_name names Δ) k = to_extended_list_k Δ k.
Proof.
 induction names as [|na names ih] in Δ, k, size |- *; destruct Δ as [|d Δ];
   cbn in size; try discriminate; [reflexivity|].
 cbn [map2]. rw !to_extended_list_k_cons.
 destruct d as [old [b|] A s]; cbn [set_binder_name]; rw (ih Δ (S k) ltac:(lia)); reflexivity.
Qed.

Lemma template_named_context_length names Δ (size : #|names| = #|Δ|) :
 #|map2 set_binder_name names Δ| = #|Δ|.
Proof.
 induction names as [|na names ih] in Δ, size |- *; destruct Δ as [|d Δ];
   cbn in size |- *; try discriminate; [reflexivity|].
 f_equal. apply ih. lia.
Qed.

Section PredicateContext.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Theorem template_predicate_context_source {Γ ci p ps md id indices rawmd rawid}
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id indices
   (case_predicate_context ci.(ci_ind) md id p))
 (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd)
 (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
   (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid) :
 template_predicate_context ci rawmd rawid (template_erased_predicate p) =
 Some (trans_local (case_predicate_context ci.(ci_ind) md id p)).
Proof.
 pose proof (parameters := template_case_parameters wfΣ declared side).
 destruct side.
 unfold template_predicate_context.
 cbn [template_erased_predicate].
 rw (template_indices_context_trans _ _ _ _ _ _ _ block body parameters).
 unfold case_predicate_context, case_predicate_context_gen, pre_case_predicate_context_gen.
 rw inst_case_ind_predicate_context.
 assert (count : context_assumptions md.(ind_params) = #|p.(pparams)|).
 { rw (onNpars (on_declared_inductive (wfΣ := wfΣ) declared).1).
   exact (eq_sym (proj1 wf_pred)). }
 rw (case_predicate_head_args count (subst_instance_id_mdecl Σ _ _ cons)).
 change (Ast.pcontext (template_erased_predicate p)) with (map decl_name p.(pcontext)).
 unfold forget_types.
 destruct p.(pcontext) as [|d ctx] eqn:cache.
 - pose proof (size := All2_length conv_pctx). rw ind_predicate_context_length in size. discriminate.
 - cbn [map map2].
   assert (size : #|map decl_name ctx| = #|inst_case_context p.(pparams) p.(puinst) (expand_lets_ctx md.(ind_params) id.(ind_indices))|).
   { rw length_map inst_case_context_length expand_lets_ctx_length.
     pose proof (sizes := All2_length conv_pctx). rw ind_predicate_context_length in sizes. cbn in sizes. lia. }
   rw (template_context_names_trans _ _ size).
   rw template_context_arguments_trans (template_extended_names _ _ _ size).
   rw to_extended_list_k_subst PCUICLiftSubst.map_subst_instance_to_extended_list_k.
   assert (len : #|trans_local (map2 set_binder_name (map decl_name ctx)
       (inst_case_context p.(pparams) p.(puinst) (expand_lets_ctx md.(ind_params) id.(ind_indices))))| =
       #|expand_lets_ctx md.(ind_params) id.(ind_indices)|).
   { rw trans_local_length (template_named_context_length _ _ size) inst_case_context_length. reflexivity. }
   rw len. cbn [trans_local map trans_decl set_binder_name trans].
   change (Ast.puinst (template_erased_predicate p)) with p.(puinst).
   change (Ast.pparams (template_erased_predicate p)) with (map trans p.(pparams)).
   assert (lifted : map (Ast.lift #|expand_lets_ctx md.(ind_params) id.(ind_indices)| 0)
     (map trans p.(pparams)) = map trans
       (map (lift0 #|expand_lets_ctx md.(ind_params) id.(ind_indices)|) p.(pparams))).
   { rw !map_map. apply map_ext. intro a. symmetry. apply trans_lift. }
   rw lifted -map_app. reflexivity.
Qed.
End PredicateContext.

Definition template_compare_case_branches
 (compare : Ast.Env.context -> Ast.term -> Ast.term -> option bool)
 Γ ci md id p := fix branches k xs ys : option bool :=
 match xs,ys with
 | [],[] => Some true
 | x::xs,y::ys =>
   match nth_error id.(Ast.Env.ind_ctors) k with
   | None => None
   | Some cd => match template_branch_type ci md id p cd k x.(Ast.bcontext) with
     | None => None
     | Some (fields,_) => match template_context_names y.(Ast.bcontext) fields with
       | None => None
       | Some _ => template_and (compare (fields ++ Γ) x.(Ast.bbody) y.(Ast.bbody))
           (fun _ => branches (S k) xs ys)
       end
     end
   end
 | _,_ => Some false
 end.

Lemma template_branch_type_fields ci md id p cd k names fields result
 (computed : template_branch_type ci md id p cd k names = Some (fields,result)) :
 template_fields_context ci.(ci_ind) p.(Ast.puinst) md cd p.(Ast.pparams) names = Some fields.
Proof.
 unfold template_branch_type in computed.
 destruct (template_fields_context _ _ _ _ _ _) as [actual|] eqn:read; [|discriminate].
 destruct (template_parameter_values _ _ _) as [values|]; [|discriminate].
 destruct (template_motive_apply _ _ _ _ _) as [ty|]; [|discriminate].
 injection computed as <- <-. reflexivity.
Qed.

Section CaseBranchAcceptance.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).
Variable compare : Ast.Env.context -> Ast.term -> Ast.term -> option bool.
Hypothesis accepts : forall Γ t u A B,
 typing Σ Γ t A -> typing Σ Γ u B ->
 compare (trans_local Γ) (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.

Lemma template_case_branch_accepts {Γ ci md id p p' c c' brs brs' T U k cd br br' rawmd rawid fields result}
 (left : typing Σ Γ (tCase ci p c brs) T)
 (right : typing Σ Γ (tCase ci p' c' brs') U)
 (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
 (arguments : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
   (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
   (List.rev (ind_telescope md id p.(puinst))))
 (declared : declared_constructor Σ (ci.(ci_ind), k) md id cd)
 (judge_left : branch_judgement (Σ := Σ) Γ ci md id p p.(psort)
   (case_motive (case_predicate_context ci.(ci_ind) md id p) p) k cd br)
 (judge_right : branch_judgement (Σ := Σ) Γ ci md id p' p'.(psort)
   (case_motive (case_predicate_context ci.(ci_ind) md id p') p') k cd br')
 (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd)
 (raw_fields : template_branch_type ci rawmd rawid (template_erased_predicate p)
   (trans_constructor_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
     (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd)
   k (map decl_name br.(bcontext)) = Some (fields,result))
 (computed : compare (fields ++ trans_local Γ) (trans br.(bbody)) (trans br'.(bbody)) = Some true) :
 ∥ cumul_branch (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A) Γ p br br'
   (case_branch_type ci.(ci_ind) md id p br
     (case_motive (case_predicate_context ci.(ci_ind) md id p) p) k cd).2 ∥.
Proof.
 pose proof (ind_declared := proj1 declared).
 destruct (case_node_data (sq wfΣ) ind_declared (sq left)) as [[hret [hc [side branches]]]].
 pose proof (parameters := template_case_parameters wfΣ ind_declared side).
 assert (consistent : consistent_instance_ext Σ md.(ind_universes) p.(puinst)) by (destruct side; assumption).
 pose proof (fields_read := template_branch_type_fields _ _ _ _ _ _ _ _ _ raw_fields).
 rw (template_fields_context_branch _ _ _ _ _ _ block consistent parameters judge_left.1) in fields_read.
 injection fields_read as <-.
 destruct (case_branch_ctx_conv (sq wfΣ) instances declared
   (sq judge_left.1) (sq judge_right.1) (sq judge_left.2.1) (sq judge_right.2.1)
   (sq left) (sq right) (sq arguments)) as [contexts].
 pose proof (moved := context_conversion_typing (wfΣ := wfΣ)
   contexts judge_left.2.1 judge_right.2.2.1).
 assert (context_trans : trans_local (Γ ,,, inst_case_branch_context p br) =
   trans_local (inst_case_branch_context p br) ++ trans_local Γ) by apply map_app.
 rw -context_trans in computed.
 assert (left_context : (case_branch_type ci.(ci_ind) md id p br
   (case_motive (case_predicate_context ci.(ci_ind) md id p) p) k cd).1 = inst_case_branch_context p br).
 { change (case_branch_context ci.(ci_ind) md p (forget_types br.(bcontext)) cd = inst_case_branch_context p br).
   exact (case_branch_context_eq judge_left.1). }
 rw -left_context in computed.
 pose proof (compared := accepts _ _ _ _ _ judge_left.2.2.1 moved computed).
 exact (branch_comparison_alpha compared (sq judge_left.1) (sq judge_right.1)).
Qed.


Theorem template_case_branches_accepts {Γ ci md id p p' c c' brs brs' T U rawmd rawid}
 (left : typing Σ Γ (tCase ci p c brs) T)
 (right : typing Σ Γ (tCase ci p' c' brs') U)
 (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
 (arguments : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
   (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
   (List.rev (ind_telescope md id p.(puinst))))
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd)
 (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
   (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid)
 (computed : template_compare_case_branches compare (trans_local Γ) ci rawmd rawid
   (template_erased_predicate p) 0 (map template_erased_branch brs) (map template_erased_branch brs') = Some true) :
 ∥ ∑ typs, cumul_branches (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A)
   Γ p brs brs' typs ∥.
Proof.
 destruct (case_node_data (sq wfΣ) declared (sq left)) as [[hret [hc [side branches]]]].
 destruct (case_node_data (sq wfΣ) declared (sq right)) as [[hret' [hc' [side' branches']]]].
 destruct (case_branches_declared declared (case_branches_judgements (sq branches))) as [judges].
 destruct (case_branches_judgements (sq branches')) as [judges'].
 assert (walk : forall n ctors bs bs',
   All2i (branch_declared (Σ := Σ) Γ ci md id p p.(psort)
     (case_motive (case_predicate_context ci.(ci_ind) md id p) p)) n ctors bs ->
   All2i (branch_judgement (Σ := Σ) Γ ci md id p' p'.(psort)
     (case_motive (case_predicate_context ci.(ci_ind) md id p') p')) n ctors bs' ->
   template_compare_case_branches compare (trans_local Γ) ci rawmd rawid (template_erased_predicate p)
     n (map template_erased_branch bs) (map template_erased_branch bs') = Some true ->
   ∥ ∑ typs, cumul_branches (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A)
     Γ p bs bs' typs ∥).
 { intros n ctors bs bs' jl.
   induction jl as [|n cd br ctors bs judge tail ih] in bs' |- *; intros jr checked.
   - depelim jr. apply sq. exists []. constructor.
   - depelim jr. destruct judge as [hd jleft].
     cbn [map template_compare_case_branches] in checked.
     rw (template_translated_inductive_constructors _ _ _ _ _ _ body) nth_error_map (proj2 hd) in checked.
     cbn in checked.
     destruct (template_branch_type _ _ _ _ _ _ _) as [[fields result]|] eqn:raw_fields; [|discriminate].
     destruct (template_context_names _ _) as [names|]; [|discriminate].
     change (Ast.bbody (template_erased_branch br)) with (trans br.(bbody)) in checked.
     change (Ast.bbody (template_erased_branch y)) with (trans y.(bbody)) in checked.
     destruct (compare (fields ++ trans_local Γ) (trans br.(bbody)) (trans y.(bbody)))
       as [accepted|] eqn:compared; [|discriminate].
     destruct accepted; [|discriminate].
     destruct (template_case_branch_accepts left right instances arguments hd jleft b block raw_fields compared) as [converted].
     destruct (ih _ jr checked) as [[typs converted_tail]].
     apply sq. exists ((case_branch_type ci.(ci_ind) md id p br
       (case_motive (case_predicate_context ci.(ci_ind) md id p) p) n cd).2 :: typs).
     constructor; assumption. }
 exact (walk _ _ _ _ judges judges' computed).
Qed.
End CaseBranchAcceptance.

Local Notation "x &&? y" := (template_and x (fun _ => y)) (at level 45, right associativity).
Local Notation "'let*' x ':=' a 'in' b" :=
 (match a with Some x => b | None => None end) (at level 10, x pattern, a at level 100, b at level 200).

Definition template_compare_case_step declarations universes
 (compare_typed : Ast.Env.context -> Ast.term -> Ast.term -> option bool)
 Γ ci p c brs ci' p' c' brs' : option bool :=
 if eqb ci ci' then
   let* (_,id) := template_inductive declarations ci.(ci_ind) in
   universes.(template_instance_compare) p.(Ast.puinst) p'.(Ast.puinst) &&?
   template_compare_list (compare_typed Γ) p.(Ast.pparams) p'.(Ast.pparams) &&?
   compare_typed Γ c c' &&?
   (let* (md,_) := template_inductive declarations ci.(ci_ind) in
    let* predctx := template_predicate_context ci md id p in
    compare_typed (predctx ++ Γ) p.(Ast.preturn) p'.(Ast.preturn) &&?
    template_compare_case_branches compare_typed Γ ci md id p 0 brs brs')
 else Some false.

Lemma template_neutral_case_next declarations universes n Γ ci p c brs ci' p' c' brs' :
 template_compare_neutral declarations universes (S n) Γ
   (Ast.tCase ci p c brs) (Ast.tCase ci' p' c' brs') =
 if TemplateSyntacticComparison.template_syntax_equal (S n)
   (Ast.tCase ci p c brs) (Ast.tCase ci' p' c' brs') then Some true else
 template_compare_case_step declarations universes
   (template_compare_typed n (template_infer declarations universes n) (template_sort declarations universes n)
     (template_compare_with n (template_compare_worker declarations universes n)))
   Γ ci p c brs ci' p' c' brs'.
Proof. reflexivity. Qed.

Section NeutralCaseAcceptance.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (n : nat).
Local Abbreviation universes := (template_constraint_universes Σ).
Let compare_at := template_compare_typed n (template_infer declarations universes n)
 (template_sort declarations universes n)
 (template_compare_with n (template_compare_worker declarations universes n)).
Hypothesis typed_accepts : forall Γ t u A B,
 typing Σ Γ t A -> typing Σ Γ u B ->
 compare_at (trans_local Γ) (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Hypothesis shortcuts : forall Γ t u A B,
 typing Σ Γ t A -> typing Σ Γ u B ->
 TemplateSyntacticComparison.template_syntax_equal (S n) (trans t) (trans u) = true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.

Theorem template_neutral_cases_accepts {Γ ci ci' p p' c c' brs brs' T U}
 (left : typing Σ Γ (tCase ci p c brs) T)
 (right : typing Σ Γ (tCase ci' p' c' brs') U)
 (computed : template_compare_neutral declarations universes (S n) (trans_local Γ)
   (trans (tCase ci p c brs)) (trans (tCase ci' p' c' brs')) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv (tCase ci p c brs) (tCase ci' p' c' brs') T ∥.
Proof.
 change (template_compare_neutral declarations universes (S n) (trans_local Γ)
   (Ast.tCase ci (template_erased_predicate p) (trans c) (map template_erased_branch brs))
   (Ast.tCase ci' (template_erased_predicate p') (trans c') (map template_erased_branch brs')) = Some true) in computed.
 rw template_neutral_case_next in computed.
 destruct (TemplateSyntacticComparison.template_syntax_equal (S n)
   (Ast.tCase ci (template_erased_predicate p) (trans c) (map template_erased_branch brs))
   (Ast.tCase ci' (template_erased_predicate p') (trans c') (map template_erased_branch brs'))) eqn:shortcut.
 - exact (shortcuts _ _ _ _ _ left right shortcut).
 - unfold template_compare_case_step in computed.
   destruct (eqb ci ci') eqn:info; [|discriminate].
   apply ReflectEq.eqb_eq in info. subst ci'.
   destruct (inversion_tCase (wfΣ := wfΣ) left) as [md [id [indices [ps [declared rest]]]]].
   destruct (template_declared_inductive wfΣ translated declared) as [rawmd [rawid [[block body] lookup]]].
   rw lookup in computed.
   change (Ast.puinst (template_erased_predicate p)) with p.(puinst) in computed.
   change (Ast.puinst (template_erased_predicate p')) with p'.(puinst) in computed.
   destruct (universes.(template_instance_compare) p.(puinst) p'.(puinst)) as [inst|] eqn:instances; [|discriminate].
   destruct inst; [|discriminate].
   destruct (template_compare_list _ _ _) as [params|] eqn:parameters; [|discriminate].
   destruct params; [|discriminate].
   fold compare_at in computed.
   destruct (compare_at (trans_local Γ) (trans c) (trans c')) as [scrutinee|] eqn:scrutinees; [|discriminate].
   destruct scrutinee; [|discriminate].
   destruct (case_node_data (sq wfΣ) declared (sq left)) as [[hret [hc [side hbr]]]].
   destruct (case_node_data (sq wfΣ) declared (sq right)) as [[hret' [hc' [side' hbr']]]].
   rw (template_predicate_context_source wfΣ declared side block body) in computed.
   assert (context_trans : trans_local (Γ ,,, case_predicate_context ci.(ci_ind) md id p) =
     trans_local (case_predicate_context ci.(ci_ind) md id p) ++ trans_local Γ) by apply map_app.
   rw -context_trans in computed.
   change (Ast.preturn (template_erased_predicate p)) with (trans p.(preturn)) in computed.
   change (Ast.preturn (template_erased_predicate p')) with (trans p'.(preturn)) in computed.
   fold compare_at in computed.
   destruct (compare_at (trans_local (Γ ,,, case_predicate_context ci.(ci_ind) md id p))
     (trans p.(preturn)) (trans p'.(preturn))) as [returned|] eqn:returns; [|discriminate].
   destruct returned; [|discriminate].
   destruct (typed_accepts _ _ _ _ _ hc hc' scrutinees) as [converted_scrutinees].
   destruct (annotated_typing_boundary (wfΣ := wfΣ) hc) as [r head].
   destruct (annotated_typing_boundary (wfΣ := wfΣ) hc') as [r' head'].
   pose proof (compared_types := ComputationalSoundness.typing_types_comparison wfΣ
     (cumul_typing wfΣ _ Conv _ _ _ converted_scrutinees).2 hc' head).
   destruct (property1_ind_injective hInj _ _ _ _ _ _ _ _ _ head head' compared_types)
     as [md0 [id0 [declared0 [instance [instance' [same_instances arguments]]]]]].
   destruct (declared_inductive_inj
     (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
     (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared0)) as [-> ->].
   assert (typed_arguments : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
     (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
     (List.rev (ind_telescope md id p.(puinst)))).
   { eapply cumul_ctx_inst_impl; [exact arguments|]. intros a b A compared.
     exact (compared, cumul_typing wfΣ _ Conv _ _ _ compared). }
   destruct (case_predicate_ctx_conv (sq wfΣ) same_instances declared
     (sq left) (sq right) (sq typed_arguments)) as [contexts].
   pose proof (right_return := context_conversion_typing (wfΣ := wfΣ)
     contexts (typing_wf_local hret) hret').
   destruct (typed_accepts _ _ _ _ _ hret right_return returns) as [converted_returns].
   pose proof (sorts := sort_of_type_unique wfΣ hNorm hInj
     (cumul_typing wfΣ _ Conv _ _ _ converted_returns).2 right_return).
   pose proof (converted_branches := template_case_branches_accepts wfΣ compare_at typed_accepts
     left right same_instances typed_arguments declared block body computed).
   exact (case_frame_conversion (sq wfΣ) same_instances sorts declared (sq left) (sq right)
     (sq typed_arguments) (sq converted_scrutinees) (sq converted_returns) converted_branches).
Qed.
End NeutralCaseAcceptance.
