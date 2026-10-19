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
  TemplateConversionCase TemplateConversionProjection
  TemplateConversionSpine TemplateConversionSyntactic TemplateMetadataCompleteness
  TemplateConversionVariables TemplateConversionBlock TemplateConversionHeadReduction.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

From MetaRocq.SafeChecker Require Import TemplateConversionSimulation TemplateConversionComparison TemplateConversionCorrectness TemplateElaborationCompleteness.

From MetaRocq.SafeChecker Require Import TemplateConversionCasePositive TemplateConversionAgreement PCUICConversionCongruence.
From MetaRocq.PCUIC Require Import PCUICEquality PCUICRenameTyp.

From MetaRocq.SafeChecker Require Import TemplateConversionGlobalPositive TemplateConversionPositive
  TemplateConversionCaseTelescope.

Section NeutralCaseAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (n : nat).
Local Abbreviation universes := (template_constraint_universes Σ).
Local Abbreviation compare := (template_compare_with n (template_compare_worker declarations universes n)).
Hypothesis complete : forall Γ A s t u answer,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 cumulSpec0 typing Σ Γ Conv t u A ->
 compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some answer -> answer = true.

Theorem template_case_branches_at_agree {Γ ci md id p c brs T rawmd rawid brs' typs answer}
 (left : typing Σ Γ (tCase ci p c brs) T)
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd)
 (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
   (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid)
 (agreement : cumul_branches (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A) Γ p brs brs' typs)
 (computed : template_compare_case_branches_at compare (trans_local Γ) ci rawmd rawid
   (template_erased_predicate p) 0 (map template_erased_branch brs) (map template_erased_branch brs') = Some answer) :
 answer = true.
Proof.
 destruct (case_node_data (sq wfΣ) declared (sq left)) as [[hret [hc [side branches]]]].
 destruct (case_branches_declared declared (case_branches_judgements (sq branches))) as [judges].
 pose proof (relevant := template_case_branch_relevance side).
 assert (walk : forall k ctors bs bs' typs answer,
   All2i (branch_declared (Σ := Σ) Γ ci md id p p.(psort)
     (case_motive (case_predicate_context ci.(ci_ind) md id p) p)) k ctors bs ->
   cumul_branches (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A) Γ p bs bs' typs ->
   template_compare_case_branches_at compare (trans_local Γ) ci rawmd rawid (template_erased_predicate p)
     k (map template_erased_branch bs) (map template_erased_branch bs') = Some answer -> answer = true).
 { intros k ctors bs bs' result_types result_answer jl.
   induction jl as [|k cd br ctors bs judge tail ih] in bs', result_types, result_answer |- *; intros related checked.
   - depelim related. now injection checked.
   - depelim related. destruct judge as [hd jleft].
     cbn [map template_compare_case_branches_at] in checked.
     rw (template_translated_inductive_constructors _ _ _ _ _ _ body) nth_error_map (proj2 hd) in checked.
     cbn in checked.
     change (map decl_name (bcontext br)) with (Ast.bcontext (template_erased_branch br)) in checked.
     rw (template_case_branch_application wfΣ hd side block body jleft.1) in checked.
     destruct (template_context_names _ _) as [names|]; [|discriminate].
     change (Ast.bbody (template_erased_branch br)) with (trans br.(bbody)) in checked.
     change (Ast.bbody (template_erased_branch y)) with (trans y.(bbody)) in checked.
     destruct (compare _ _ _ (trans br.(bbody)) (trans y.(bbody))) as [accepted|] eqn:compared; [|discriminate].
     rw (template_compare_relevance_only declarations universes n _ _ _ _ _ _ relevant) in compared.
     assert (context_trans : trans_local (Γ ,,, inst_case_branch_context p br) =
       trans_local (inst_case_branch_context p br) ++ trans_local Γ) by apply map_app.
     rw -context_trans in compared.
     assert (left_context : (case_branch_type ci.(ci_ind) md id p br
       (case_motive (case_predicate_context ci.(ci_ind) md id p) p) k cd).1 = inst_case_branch_context p br).
     { change (case_branch_context ci.(ci_ind) md p (forget_types br.(bcontext)) cd = inst_case_branch_context p br).
       exact (case_branch_context_eq jleft.1). }
     lazymatch goal with entry : cumul_branch _ _ _ _ _ _ |- _ =>
       pose proof (converted := entry.2) end.
     cbn beta in converted. rw -left_context in converted compared.
     pose proof (retargeted := conv_retarget (wfΣ := wfΣ) converted jleft.2.2.1).
     pose proof (typed_bodies := cumul_typing wfΣ _ Conv _ _ _ retargeted).
     pose proof (yes := complete _ _ _ _ _ _ jleft.2.2.2 typed_bodies.1 typed_bodies.2 retargeted compared).
     subst accepted. exact (ih _ _ _ related checked). }
 exact (walk _ _ _ _ _ _ judges agreement computed).
Qed.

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
   change (Ast.pinvert (template_erased_predicate p)) with (Some (map trans p.(pindices))) in computed.
   change (Ast.pinvert (template_erased_predicate p')) with (Some (map trans p'.(pindices))) in computed.
   cbn iota beta in computed.
   destruct predicate as [arguments [instances [contexts returned]]].
   assert (instance_test : universes.(template_instance_compare) p.(puinst) p'.(puinst) = Some true).
   { rw template_constraint_instance_eqb. f_equal. now apply normal_instance_eqb_spec. }
   change (Ast.puinst (template_erased_predicate p)) with p.(puinst) in computed.
   change (Ast.puinst (template_erased_predicate p')) with p'.(puinst) in computed.
   change (Ast.pparams (template_erased_predicate p)) with (map trans p.(pparams)) in computed.
   change (Ast.pparams (template_erased_predicate p')) with (map trans p'.(pparams)) in computed.
   rw instance_test in computed.
   destruct (case_node_data (sq wfΣ) declared (sq left)) as [[hret [hc [side hbr]]]].
   pose proof side as side0. destruct side0 as [_ _ cu _ _ _ _ ind_inst _ _ _ _].
   pose proof (wfΓ := typing_wf_local left).
   assert (telescope_wf : wf_local Σ (Γ ,,, List.rev (List.rev (ind_telescope md id p.(puinst))))).
   { rw List.rev_involutive. exact (conv_boundary_ind_telescope (wfΣ := wfΣ) wfΓ declared cu).1. }
   rw (template_inductive_telescope_trans _ _ _ _ _ _ block body) -!map_app in computed.
   destruct (template_compare_telescope _ _ _ _ _) as [walked|] eqn:walk_test; [|discriminate].
   pose proof (yes := template_compare_telescope_complete wfΣ compare
     (fun Γ A s r t u b sorted same l r' cv c => complete Γ A s t u b sorted l r' cv
       (eq_trans (template_compare_relevance_only declarations universes n _ _ _ _ _ _ (eq_sym same)) c)) Γ _ _ _ _
     (sq telescope_wf) arguments walk_test). subst walked.
   assert (node_left : typing Σ Γ (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))
     (tSort (subst_instance p.(puinst) id.(ind_sort)))) by (eapply type_Ind; eassumption).
   pose proof (retargeted := conv_retarget (wfΣ := wfΣ) scrutinees hc).
   destruct (compare _ _ _ (trans c) (trans c')) as [scrutinee|] eqn:scrutinee_test; [|discriminate].
   rw (template_translated_sort _ _ _ _ _ _ body) in scrutinee_test.
   change (Ast.mkApps (Ast.tInd ci.(ci_ind) p.(puinst)) (map trans (p.(pparams) ++ p.(pindices))))
     with (trans (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))) in scrutinee_test.
   pose proof (typed_scrutinees := cumul_typing wfΣ _ Conv _ _ _ retargeted).
   pose proof (yes := complete _ _ _ _ _ _ node_left typed_scrutinees.1 typed_scrutinees.2
     retargeted scrutinee_test). subst scrutinee.
   rw (template_predicate_context_source wfΣ declared side block body) in computed.
   assert (context_trans : trans_local (Γ ,,, case_predicate_context ci.(ci_ind) md id p) =
     trans_local (case_predicate_context ci.(ci_ind) md id p) ++ trans_local Γ) by apply map_app.
   rw -context_trans in computed.
   change (Ast.preturn (template_erased_predicate p)) with (trans p.(preturn)) in computed.
   change (Ast.preturn (template_erased_predicate p')) with (trans p'.(preturn)) in computed.
   destruct (template_compare_types _ _ (trans p.(preturn)) (trans p'.(preturn))) as [returns|] eqn:return_test; [|discriminate].
   rw (template_compare_types_at_sort declarations universes n _ p.(psort)) in return_test.
   assert (cache : eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) md id)) by (destruct side; assumption).
   rw -(case_predicate_context_eq cache) in returned.
   assert (sort_sort : typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p) (tSort p.(psort))
     (tSort (Sort.super p.(psort)))).
   { eapply type_Sort; [exact (typing_wf_local hret)|exact (typing_wf_sort wfΣ hret)]. }
   pose proof (typed_returns := cumul_typing wfΣ _ Conv _ _ _ returned).
   pose proof (yes := complete _ _ _ _ _ _ sort_sort typed_returns.1 typed_returns.2 returned return_test).
   subst returns.
   exact (template_case_branches_at_agree left declared block body branches computed).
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
