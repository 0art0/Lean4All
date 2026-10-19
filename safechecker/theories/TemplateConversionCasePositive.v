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
  TemplateConversionCase TemplateConversionProjection
  TemplateConversionSpine TemplateConversionSyntactic TemplateMetadataCompleteness
  TemplateConversionVariables TemplateConversionBlock TemplateConversionHeadReduction.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

From MetaRocq.SafeChecker Require Import TemplateConversionSimulation TemplateConversionComparison TemplateConversionCorrectness TemplateElaborationCompleteness PCUICConversionCongruence PCUICSafeConversionComplete TemplateConversionPositive TemplateConversionCaseTelescope.


From MetaRocq.PCUIC Require Import PCUICCaseInstantiation PCUICRenameTyp PCUICUnivSubst PCUICLiftSubst PCUICEquality.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.


Definition template_compare_case_branches
 (compare : Ast.Env.context -> Ast.term -> Ast.term -> option bool)
 Γ ci md id p := fix branches k xs ys : option bool :=
 match xs,ys with
 | [],[] => Some true
 | x::xs,y::ys =>
   match nth_error id.(Ast.Env.ind_ctors) k with
   | None => None
   | Some cd => match template_branch_application ci md id p cd k x.(Ast.bcontext) with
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

Lemma template_branch_application_fields ci md id p cd k names fields result
 (computed : template_branch_application ci md id p cd k names = Some (fields,result)) :
 template_fields_context ci.(ci_ind) p.(Ast.puinst) md cd p.(Ast.pparams) names = Some fields.
Proof.
 unfold template_branch_application in computed.
 destruct (template_fields_context _ _ _ _ _ _) as [actual|] eqn:read; [|discriminate].
 destruct (template_parameter_values _ _ _) as [values|]; [|discriminate].
 destruct (template_motive _ _ _ _) as [ty|]; [|discriminate].
 injection computed as <- <-. reflexivity.
Qed.

Definition template_compare_case_branches_at
 (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool)
 Γ ci md id p := fix branches k xs ys : option bool :=
 match xs,ys with
 | [],[] => Some true
 | x::xs,y::ys =>
   match nth_error id.(Ast.Env.ind_ctors) k with
   | None => None
   | Some cd => match template_branch_application ci md id p cd k x.(Ast.bcontext) with
     | None => None
     | Some (fields,result) => match template_context_names y.(Ast.bcontext) fields with
       | None => None
       | Some _ => template_and
           (compare (fields ++ Γ) result (template_relevance_sort ci.(ci_relevance))
             x.(Ast.bbody) y.(Ast.bbody))
           (fun _ => branches (S k) xs ys)
       end
     end
   end
 | _,_ => Some false
 end.

Local Notation "x &&? y" := (template_and x (fun _ => y)) (at level 45, right associativity).
Local Notation "'let*' x ':=' a 'in' b" :=
 (match a with Some x => b | None => None end) (at level 10, x pattern, a at level 100, b at level 200).

Definition template_compare_case_step declarations universes
 (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool)
 (compare_typed : Ast.Env.context -> Ast.term -> Ast.term -> option bool)
 Γ ci p c brs ci' p' c' brs' : option bool :=
 if eqb ci ci' then
   let* (md,id) := template_inductive declarations ci.(ci_ind) in
   match p.(Ast.pinvert),p'.(Ast.pinvert) with
   | Some indices,Some indices' =>
     universes.(template_instance_compare) p.(Ast.puinst) p'.(Ast.puinst) &&?
     template_compare_telescope (compare Γ) []
       (template_inductive_telescope p.(Ast.puinst) md id)
       (p.(Ast.pparams) ++ indices) (p'.(Ast.pparams) ++ indices') &&?
     compare Γ (Ast.mkApps (Ast.tInd ci.(ci_ind) p.(Ast.puinst)) (p.(Ast.pparams) ++ indices))
       (subst_instance p.(Ast.puinst) id.(Ast.Env.ind_sort)) c c' &&?
     (let* predctx := template_predicate_context ci md id p in
      template_compare_types compare (predctx ++ Γ) p.(Ast.preturn) p'.(Ast.preturn) &&?
      template_compare_case_branches_at compare Γ ci md id p 0 brs brs')
   | _,_ =>
     universes.(template_instance_compare) p.(Ast.puinst) p'.(Ast.puinst) &&?
     template_compare_list (compare_typed Γ) p.(Ast.pparams) p'.(Ast.pparams) &&?
     compare_typed Γ c c' &&?
     (let* predctx := template_predicate_context ci md id p in
      compare_typed (predctx ++ Γ) p.(Ast.preturn) p'.(Ast.preturn) &&?
      template_compare_case_branches compare_typed Γ ci md id p 0 brs brs')
   end
 else Some false.

Lemma template_neutral_case_next declarations universes n Γ ci p c brs ci' p' c' brs' :
 template_compare_neutral declarations universes (S n) Γ
   (Ast.tCase ci p c brs) (Ast.tCase ci' p' c' brs') =
 if TemplateSyntacticComparison.template_syntax_equal (S n)
   (Ast.tCase ci p c brs) (Ast.tCase ci' p' c' brs') then Some true else
 template_compare_case_step declarations universes
   (template_compare_with n (template_compare_worker declarations universes n))
   (template_compare_typed n (template_infer declarations universes n) (template_sort declarations universes n)
     (template_compare_with n (template_compare_worker declarations universes n)))
   Γ ci p c brs ci' p' c' brs'.
Proof. reflexivity. Qed.

Section CaseTypes.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma template_translated_sort kn count npars inst id raw :
  trans_one_ind_body kn count npars inst id = Some raw ->
  raw.(Ast.Env.ind_sort) = id.(ind_sort).
Proof.
  unfold trans_one_ind_body. destruct (ind_kelim id); [|discriminate].
  intro computed. inversion computed. reflexivity.
Qed.

Lemma template_case_motive_term {Γ ci p md id rawmd rawid}
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) md id p.(pindices)
   (case_predicate_context ci.(ci_ind) md id p))
 (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd)
 (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
   (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid) :
 template_motive ci rawmd rawid (template_erased_predicate p) =
 Some (trans (case_motive (case_predicate_context ci.(ci_ind) md id p) p)).
Proof.
 unfold template_motive.
 rw (template_predicate_context_source wfΣ declared side block body) /=.
 unfold case_motive. now rw trans_it_mkLambda_or_LetIn.
Qed.

(** A branch's type, computed as the typing rule states it. *)
Lemma template_case_branch_application {Γ ci p md id k cd br rawmd rawid}
 (declared : declared_constructor Σ (ci.(ci_ind), k) md id cd)
 (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) md id p.(pindices)
   (case_predicate_context ci.(ci_ind) md id p))
 (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd)
 (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
   (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid)
 (shape : eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd)) :
 template_branch_application ci rawmd rawid (template_erased_predicate p)
   (trans_constructor_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
     (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd)
   k (map decl_name br.(bcontext)) =
 Some (trans_local (inst_case_branch_context p br),
   trans (case_branch_type ci.(ci_ind) md id p br
     (case_motive (case_predicate_context ci.(ci_ind) md id p) p) k cd).2).
Proof.
 pose proof (parameters := template_case_parameters wfΣ (proj1 declared) side).
 pose proof side as side0.
 destruct side0 as [_ _ consistent _ cache _ _ _ _ _ _ _].
 pose proof (computed := template_branch_application_trans (Σ := Σ) (Γ := Γ) ci md cd rawmd rawid p br k
   _ block consistent parameters shape (template_case_motive_term (proj1 declared) side block body)).
 cbn zeta in computed. rw computed. do 2 f_equal.
 rw case_branch_type_snd trans_mkApps_app_spine; [exact (branch_type_spine_arity wfΣ declared cache)|].
 now rw trans_lift.
Qed.

Lemma template_case_branch_relevance {Γ ci p md id}
 (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) md id p.(pindices)
   (case_predicate_context ci.(ci_ind) md id p)) :
 Sort.is_sprop (template_relevance_sort ci.(ci_relevance)) = Sort.is_sprop p.(psort).
Proof.
 destruct side as [_ _ _ _ _ _ elim _ _ _ _ _].
 rw -elim. apply template_relevance_sort_of.
Qed.
End CaseTypes.

Section NeutralCaseAcceptance.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (n : nat).
Local Abbreviation universes := (template_constraint_universes Σ).
Local Abbreviation compare := (template_compare_with n (template_compare_worker declarations universes n)).
Hypothesis terms : forall Γ A s t u,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Hypothesis types : forall Γ A B sa sb,
 typing Σ Γ A (tSort sa) -> typing Σ Γ B (tSort sb) ->
 compare (trans_local Γ) (Ast.tSort sa) (Sort.super sa) (trans A) (trans B) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv A B (tSort sa) ∥.
Hypothesis shortcuts : forall Γ t u A B,
 typing Σ Γ t A -> typing Σ Γ u B ->
 TemplateSyntacticComparison.template_syntax_equal (S n) (trans t) (trans u) = true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.

Theorem template_case_branches_at_accepts {Γ ci md id p p' c c' brs brs' T U rawmd rawid}
 (left : typing Σ Γ (tCase ci p c brs) T)
 (right : typing Σ Γ (tCase ci p' c' brs') U)
 (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
 (sorts : compare_sort Σ Conv p.(psort) p'.(psort))
 (arguments : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
   (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
   (List.rev (ind_telescope md id p.(puinst))))
 (returns : cumulSpec0 typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p) Conv
   p.(preturn) p'.(preturn) (tSort p.(psort)))
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd)
 (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
   (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid)
 (computed : template_compare_case_branches_at compare (trans_local Γ) ci rawmd rawid
   (template_erased_predicate p) 0 (map template_erased_branch brs) (map template_erased_branch brs') = Some true) :
 ∥ ∑ typs, cumul_branches (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A)
   Γ p brs brs' typs ∥.
Proof.
 destruct (case_node_data (sq wfΣ) declared (sq left)) as [[hret [hc [side branches]]]].
 destruct (case_node_data (sq wfΣ) declared (sq right)) as [[hret' [hc' [side' branches']]]].
 destruct (case_branches_declared declared (case_branches_judgements (sq branches))) as [judges].
 destruct (case_branches_judgements (sq branches')) as [judges'].
 pose proof (relevant := template_case_branch_relevance side).
 assert (walk : forall k ctors bs bs',
   All2i (branch_declared (Σ := Σ) Γ ci md id p p.(psort)
     (case_motive (case_predicate_context ci.(ci_ind) md id p) p)) k ctors bs ->
   All2i (branch_judgement (Σ := Σ) Γ ci md id p' p'.(psort)
     (case_motive (case_predicate_context ci.(ci_ind) md id p') p')) k ctors bs' ->
   template_compare_case_branches_at compare (trans_local Γ) ci rawmd rawid (template_erased_predicate p)
     k (map template_erased_branch bs) (map template_erased_branch bs') = Some true ->
   ∥ ∑ typs, cumul_branches (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A)
     Γ p bs bs' typs ∥).
 { intros k ctors bs bs' jl.
   induction jl as [|k cd br ctors bs judge tail ih] in bs' |- *; intros jr checked.
   - depelim jr. apply sq. exists []. constructor.
   - depelim jr. destruct judge as [hd jleft].
     cbn [map template_compare_case_branches_at] in checked.
     rw (template_translated_inductive_constructors _ _ _ _ _ _ body) nth_error_map (proj2 hd) in checked.
     cbn in checked.
     change (map decl_name (bcontext br)) with (Ast.bcontext (template_erased_branch br)) in checked.
     rw (template_case_branch_application wfΣ hd side block body jleft.1) in checked.
     destruct (template_context_names _ _) as [names|]; [|discriminate].
     change (Ast.bbody (template_erased_branch br)) with (trans br.(bbody)) in checked.
     change (Ast.bbody (template_erased_branch y)) with (trans y.(bbody)) in checked.
     destruct (compare _ _ _ (trans br.(bbody)) (trans y.(bbody))) as [accepted|] eqn:compared; [|discriminate].
     destruct accepted; [|discriminate].
     rw (template_compare_relevance_only declarations universes n _ _ _ _ _ _ relevant) in compared.
     assert (context_trans : trans_local (Γ ,,, inst_case_branch_context p br) =
       trans_local (inst_case_branch_context p br) ++ trans_local Γ) by apply map_app.
     rw -context_trans in compared.
     assert (left_context : (case_branch_type ci.(ci_ind) md id p br
       (case_motive (case_predicate_context ci.(ci_ind) md id p) p) k cd).1 = inst_case_branch_context p br).
     { change (case_branch_context ci.(ci_ind) md p (forget_types br.(bcontext)) cd = inst_case_branch_context p br).
       exact (case_branch_context_eq jleft.1). }
     rw -left_context in compared.
     destruct (branch_body_moved_dep (sq wfΣ) (sq hInj) instances sorts (sq hd) (sq left) (sq right)
       (sq arguments) (sq returns) (sq jleft) (sq b) (sq b.2.2.1)) as [moved].
     destruct (terms _ _ _ _ _ jleft.2.2.2 jleft.2.2.1 moved compared) as [converted].
     destruct (branch_comparison_alpha (sq converted) (sq jleft.1) (sq b.1)) as [entry].
     destruct (ih _ jr checked) as [[typs rest]].
     apply sq. exists ((case_branch_type ci.(ci_ind) md id p br
       (case_motive (case_predicate_context ci.(ci_ind) md id p) p) k cd).2 :: typs).
     constructor; assumption. }
 exact (walk _ _ _ _ judges judges' computed).
Qed.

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
   change (Ast.pinvert (template_erased_predicate p)) with (Some (map trans p.(pindices))) in computed.
   change (Ast.pinvert (template_erased_predicate p')) with (Some (map trans p'.(pindices))) in computed.
   cbn iota beta in computed.
   change (Ast.puinst (template_erased_predicate p)) with p.(puinst) in computed.
   change (Ast.puinst (template_erased_predicate p')) with p'.(puinst) in computed.
   change (Ast.pparams (template_erased_predicate p)) with (map trans p.(pparams)) in computed.
   change (Ast.pparams (template_erased_predicate p')) with (map trans p'.(pparams)) in computed.
   destruct (universes.(template_instance_compare) p.(puinst) p'.(puinst)) as [inst|] eqn:instances; [|discriminate].
   destruct inst; [|discriminate].
   assert (same_instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst)).
   { rw template_constraint_instance_eqb in instances. injection instances as same.
     now apply normal_instance_eqb_spec. }
   destruct (case_node_data (sq wfΣ) declared (sq left)) as [[hret [hc [side hbr]]]].
   destruct (case_node_data (sq wfΣ) declared (sq right)) as [[hret' [hc' [side' hbr']]]].
   pose proof side as side0. destruct side0 as [_ _ cu _ _ _ _ ind_inst _ _ _ _].
   pose proof side' as side1. destruct side1 as [_ _ cu' _ _ _ _ ind_inst' _ _ _ _].
   pose proof (wfΓ := typing_wf_local left).
   rw (template_inductive_telescope_trans _ _ _ _ _ _ block body) -!map_app in computed.
   destruct (template_compare_telescope _ _ _ _ _) as [walked|] eqn:walk_test; [|discriminate].
   destruct walked; [|discriminate].
   assert (node_left : typing Σ Γ (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))
     (tSort (subst_instance p.(puinst) id.(ind_sort)))) by (eapply type_Ind; eassumption).
   assert (node_right : typing Σ Γ (tInd ci.(ci_ind) p'.(puinst) (p'.(pparams) ++ p'.(pindices)))
     (tSort (subst_instance p'.(puinst) id.(ind_sort)))) by (eapply type_Ind; eassumption).
   assert (telescope_wf : wf_local Σ (Γ ,,, List.rev (List.rev (ind_telescope md id p.(puinst))))).
   { rw List.rev_involutive. exact (conv_boundary_ind_telescope (wfΣ := wfΣ) wfΓ declared cu).1. }
   pose proof (right_arguments := ind_right_arguments (sq wfΣ) eq_refl declared same_instances
     (sq node_left) (sq node_right)).
   destruct (template_compare_telescope_sound wfΣ compare
     (fun Γ A s r t u sorted same l r' c => terms Γ A s t u sorted l r'
       (eq_trans (template_compare_relevance_only declarations universes n _ _ _ _ _ _ (eq_sym same)) c)) Γ _ _ _ (sq telescope_wf) (sq ind_inst) right_arguments walk_test) as [typed_arguments].
   destruct (compare _ _ _ (trans c) (trans c')) as [scrutinee|] eqn:scrutinees; [|discriminate].
   destruct scrutinee; [|discriminate].
   rw (template_translated_sort _ _ _ _ _ _ body) in scrutinees.
   change (Ast.mkApps (Ast.tInd ci.(ci_ind) p.(puinst)) (map trans (p.(pparams) ++ p.(pindices))))
     with (trans (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))) in scrutinees.
   assert (nodes : cumulSpec0 typing Σ Γ Conv (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))
     (tInd ci.(ci_ind) p'.(puinst) (p'.(pparams) ++ p'.(pindices)))
     (tSort (subst_instance p.(puinst) id.(ind_sort)))).
   { eapply cumul_Ind; [exact wfΓ|exact declared|exact cu|exact cu'|exact same_instances|].
     exact (cumul_ctx_inst_impl typed_arguments (fun _ _ _ c => c.1)). }
   assert (right_scrutinee : typing Σ Γ c' (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))).
   { eapply type_Cumul; [exact hc'|exact node_left|]. now apply cumul_Sym. }
   destruct (terms _ _ _ _ _ node_left hc right_scrutinee scrutinees) as [converted_scrutinees].
   rw (template_predicate_context_source wfΣ declared side block body) in computed.
   assert (context_trans : trans_local (Γ ,,, case_predicate_context ci.(ci_ind) md id p) =
     trans_local (case_predicate_context ci.(ci_ind) md id p) ++ trans_local Γ) by apply map_app.
   rw -context_trans in computed.
   change (Ast.preturn (template_erased_predicate p)) with (trans p.(preturn)) in computed.
   change (Ast.preturn (template_erased_predicate p')) with (trans p'.(preturn)) in computed.
   destruct (template_compare_types _ _ (trans p.(preturn)) (trans p'.(preturn))) as [returned|] eqn:returns; [|discriminate].
   destruct returned; [|discriminate].
   rw (template_compare_types_at_sort declarations universes n _ p.(psort)) in returns.
   destruct (case_predicate_ctx_conv (sq wfΣ) same_instances declared
     (sq left) (sq right) (sq typed_arguments)) as [contexts].
   pose proof (right_return := context_conversion_typing (wfΣ := wfΣ)
     contexts (typing_wf_local hret) hret').
   destruct (types _ _ _ _ _ hret right_return returns) as [converted_returns].
   pose proof (sorts := sort_of_type_unique wfΣ hNorm hInj
     (cumul_typing wfΣ _ Conv _ _ _ converted_returns).2 right_return).
   pose proof (converted_branches := template_case_branches_at_accepts
     left right same_instances sorts typed_arguments converted_returns declared block body computed).
   exact (case_frame_conversion (sq wfΣ) same_instances sorts declared (sq left) (sq right)
     (sq typed_arguments) (sq converted_scrutinees) (sq converted_returns) converted_branches).
Qed.
End NeutralCaseAcceptance.
