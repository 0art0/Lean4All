(* Distributed under the terms of the MIT license. *)
(** Declarative branch agreement preserved by successful Template case comparison. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique
  PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution
  PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv
  PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.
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

From MetaRocq.SafeChecker Require Import TemplateConversionSimulation TemplateConversionComparison TemplateConversionCorrectness TemplateElaborationCompleteness.

From MetaRocq.SafeChecker Require Import TemplateConversionCasePositive TemplateConversionAgreement PCUICConversionCongruence.
From MetaRocq.PCUIC Require Import PCUICEquality PCUICRenameTyp.

Section CaseBranchAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Variable compare : Ast.Env.context -> Ast.term -> Ast.term -> option bool.
Hypothesis complete : forall Γ t u A B answer,
 typing Σ Γ t A -> typing Σ Γ u B -> cumulSpec0 typing Σ Γ Conv t u A ->
 compare (trans_local Γ) (trans t) (trans u) = Some answer -> answer = true.

Theorem template_case_branches_agree {Γ ci md id p c brs T rawmd rawid brs' typs answer}
 (left : typing Σ Γ (tCase ci p c brs) T)
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd)
 (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
   (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid)
 (agreement : cumul_branches (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A) Γ p brs brs' typs)
 (computed : template_compare_case_branches compare (trans_local Γ) ci rawmd rawid
   (template_erased_predicate p) 0 (map template_erased_branch brs) (map template_erased_branch brs') = Some answer) :
 answer = true.
Proof.
 destruct (case_node_data (sq wfΣ) declared (sq left)) as [[hret [hc [side branches]]]].
 pose proof (parameters := template_case_parameters wfΣ declared side).
 assert (consistent : consistent_instance_ext Σ md.(ind_universes) p.(puinst)) by (destruct side; assumption).
 destruct (case_branches_declared declared (case_branches_judgements (sq branches))) as [judges].
 assert (walk : forall n ctors bs bs' typs answer,
   All2i (branch_declared (Σ := Σ) Γ ci md id p p.(psort)
     (case_motive (case_predicate_context ci.(ci_ind) md id p) p)) n ctors bs ->
   cumul_branches (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A) Γ p bs bs' typs ->
   template_compare_case_branches compare (trans_local Γ) ci rawmd rawid (template_erased_predicate p)
     n (map template_erased_branch bs) (map template_erased_branch bs') = Some answer -> answer = true).
 { intros n ctors bs bs' result_types result_answer jl.
   induction jl as [|n cd br ctors bs judge tail ih] in bs', result_types, result_answer |- *; intros related checked.
   - depelim related. now injection checked.
   - depelim related. destruct judge as [hd jleft].
     cbn [map template_compare_case_branches] in checked.
     rw (template_translated_inductive_constructors _ _ _ _ _ _ body) nth_error_map (proj2 hd) in checked.
     cbn in checked.
     destruct (template_branch_type _ _ _ _ _ _ _) as [[fields result]|] eqn:raw_fields; [|discriminate].
     destruct (template_context_names _ _) as [names|]; [|discriminate].
     change (Ast.bbody (template_erased_branch br)) with (trans br.(bbody)) in checked.
     change (Ast.bbody (template_erased_branch y)) with (trans y.(bbody)) in checked.
     destruct (compare (fields ++ trans_local Γ) (trans br.(bbody)) (trans y.(bbody)))
       as [accepted|] eqn:compared; [|discriminate].
     pose proof (fields_read := template_branch_type_fields _ _ _ _ _ _ _ _ _ raw_fields).
     rw (template_fields_context_branch _ _ _ _ _ _ block consistent parameters jleft.1) in fields_read.
     injection fields_read as <-.
     assert (context_trans : trans_local (Γ ,,, inst_case_branch_context p br) =
       trans_local (inst_case_branch_context p br) ++ trans_local Γ) by apply map_app.
     rw -context_trans in compared.
     lazymatch goal with entry : cumul_branch _ _ _ _ _ _ |- _ =>
       pose proof (converted := entry.2) end.
     pose proof (typed_bodies := cumul_typing wfΣ _ Conv _ _ _ converted).
     pose proof (yes := complete _ _ _ _ _ _ typed_bodies.1 typed_bodies.2 converted compared).
     subst accepted. exact (ih _ _ _ related checked). }
 exact (walk _ _ _ _ _ _ judges agreement computed).
Qed.


Lemma template_compare_list_conversions {Γ xs ys answer}
 (agreement : All2 (fun a b => ∑ A, cumulSpec0 typing Σ Γ Conv a b A) xs ys)
 (computed : template_compare_list (compare (trans_local Γ)) (map trans xs) (map trans ys) = Some answer) :
 answer = true.
Proof.
 induction agreement as [|a b xs ys [A converted] pairs ih] in answer, computed |- *.
 - now injection computed.
 - cbn [map template_compare_list] in computed.
   destruct (compare (trans_local Γ) (trans a) (trans b)) as [same|] eqn:compared; [|discriminate].
   pose proof (typed := cumul_typing wfΣ _ Conv _ _ _ converted).
   pose proof (yes := complete _ _ _ _ _ _ typed.1 typed.2 converted compared). subst same.
   exact (ih answer computed).
Qed.
End CaseBranchAgreement.

From MetaRocq.SafeChecker Require Import TemplateConversionGlobalPositive.

Section NeutralCaseAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (n : nat).
Local Abbreviation universes := (template_constraint_universes Σ).
Let compare_at := template_compare_typed n (template_infer declarations universes n)
 (template_sort declarations universes n)
 (template_compare_with n (template_compare_worker declarations universes n)).
Hypothesis complete : forall Γ t u A B answer,
 typing Σ Γ t A -> typing Σ Γ u B -> cumulSpec0 typing Σ Γ Conv t u A ->
 compare_at (trans_local Γ) (trans t) (trans u) = Some answer -> answer = true.

Theorem template_neutral_case_components_agree {Γ ci p p' c c' brs brs' T U md id typs indices answer}
 (left : typing Σ Γ (tCase ci p c brs) T) (right : typing Σ Γ (tCase ci p' c' brs') U)
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (predicate : cumul_predicate (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A)
   (compare_universe Σ Conv) Γ p p' (List.rev (ind_telescope md id p.(puinst))) p.(psort))
 (scrutinees : cumulSpec0 typing Σ Γ Conv c c'
   (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)))
 (branches : cumul_branches (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A) Γ p brs brs' typs)
 (computed : template_compare_neutral declarations universes (S n) (trans_local Γ)
   (trans (tCase ci p c brs)) (trans (tCase ci p' c' brs')) = Some answer) : answer = true.
Proof.
 change (template_compare_neutral declarations universes (S n) (trans_local Γ)
   (Ast.tCase ci (template_erased_predicate p) (trans c) (map template_erased_branch brs))
   (Ast.tCase ci (template_erased_predicate p') (trans c') (map template_erased_branch brs')) = Some answer) in computed.
 rw template_neutral_case_next in computed.
 destruct (TemplateSyntacticComparison.template_syntax_equal (S n)
   (Ast.tCase ci (template_erased_predicate p) (trans c) (map template_erased_branch brs))
   (Ast.tCase ci (template_erased_predicate p') (trans c') (map template_erased_branch brs'))) eqn:shortcut.
 - now injection computed.
 - unfold template_compare_case_step in computed. rw ReflectEq.eqb_refl in computed.
   destruct (template_declared_inductive wfΣ translated declared) as [rawmd [rawid [[block body] lookup]]].
   rw lookup in computed.
   destruct predicate as [arguments [instances [contexts returned]]].
   assert (instance_test : universes.(template_instance_compare) p.(puinst) p'.(puinst) = Some true).
   { rw template_constraint_instance_eqb. f_equal. now apply normal_instance_eqb_spec. }
   change (Ast.puinst (template_erased_predicate p)) with p.(puinst) in computed.
   change (Ast.puinst (template_erased_predicate p')) with p'.(puinst) in computed.
   rw instance_test in computed.
   destruct (case_node_data (sq wfΣ) declared (sq left)) as [[hret [hc [side hbr]]]].
   destruct (case_node_data (sq wfΣ) declared (sq right)) as [[hret' [hc' [side' hbr']]]].
   assert (count : #|p.(pparams)| = #|p'.(pparams)|).
   { destruct side, side'. exact (eq_trans (proj1 wf_pred) (eq_sym (proj1 wf_pred0))). }
   pose proof (pairs := cumul_ctx_inst_All2 arguments).
   destruct (All2_app_inv _ _ _ _ _ _ _ count pairs) as [params indices_pairs].
   fold compare_at in computed.
   destruct (template_compare_list _ _ _) as [parameters|] eqn:parameter_test; [|discriminate].
   pose proof (yes := template_compare_list_conversions wfΣ compare_at complete params parameter_test). subst parameters.
   destruct (compare_at (trans_local Γ) (trans c) (trans c')) as [scrutinee|] eqn:scrutinee_test; [|discriminate].
   pose proof (typed_scrutinees := cumul_typing wfΣ _ Conv _ _ _ scrutinees).
   pose proof (yes := complete _ _ _ _ _ _ typed_scrutinees.1 typed_scrutinees.2 scrutinees scrutinee_test). subst scrutinee.
   rw (template_predicate_context_source wfΣ declared side block body) in computed.
   assert (context_trans : trans_local (Γ ,,, case_predicate_context ci.(ci_ind) md id p) =
     trans_local (case_predicate_context ci.(ci_ind) md id p) ++ trans_local Γ) by apply map_app.
   rw -context_trans in computed.
   change (Ast.preturn (template_erased_predicate p)) with (trans p.(preturn)) in computed.
   change (Ast.preturn (template_erased_predicate p')) with (trans p'.(preturn)) in computed.
   fold compare_at in computed.
   destruct (compare_at (trans_local (Γ ,,, case_predicate_context ci.(ci_ind) md id p))
     (trans p.(preturn)) (trans p'.(preturn))) as [returns|] eqn:return_test; [|discriminate].
   assert (cache : eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) md id)) by (destruct side; assumption).
   rw -(case_predicate_context_eq cache) in returned.
   pose proof (typed_returns := cumul_typing wfΣ _ Conv _ _ _ returned).
   pose proof (yes := complete _ _ _ _ _ _ typed_returns.1 typed_returns.2 returned return_test). subst returns.
   exact (template_case_branches_agree wfΣ compare_at complete left declared block body branches computed).
Qed.

Theorem template_neutral_cases_agree {Γ ci ci' p p' c c' brs brs' T U answer}
 (left : typing Σ Γ (tCase ci p c brs) T) (right : typing Σ Γ (tCase ci' p' c' brs') U)
 (agreement : declarative_neutral_agree Σ Γ (tCase ci p c brs) (tCase ci' p' c' brs'))
 (computed : template_compare_neutral declarations universes (S n) (trans_local Γ)
   (trans (tCase ci p c brs)) (trans (tCase ci' p' c' brs')) = Some answer) : answer = true.
Proof.
 depelim agreement. eapply (template_neutral_case_components_agree left right); eassumption.
Qed.
End NeutralCaseAgreement.
