From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts TemplateConversionBackend
 TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectDeclarationCheck
 TemplateDirectConversionModel TemplateConversionCumul TemplateConversionEnvironmentModel
 TemplateConversionSplitInferred TemplateConversionSplitTotality TemplateConversionPartialProofs
 TemplateConversionFoundations TemplateConversionSplitTypes PCUICSafeConversionView TemplateNatArithmeticBackend
 TemplateNatArithmeticBackendProofs TemplateNatBooleanBackend TemplateNatBooleanBackendProofs TemplateNatWorkerBackend TemplateNatWorkerBackendProofs TemplateNatArithmeticSource TemplateDirectCheckCompleteness TemplateDirectDeclarationCheckCompleteness.
From MetaRocq.UntypedSafeChecker Require Import UntypedOpaqueConversion UntypedOpaqueCorrectness.
From Partial Require Import Partial Util.
Import TemplateConversionTwoContextsInferredTotal TemplateConversionTwoContextsLocalModel.
Local Open Scope type_scope.
From MetaRocq.Utils Require Import CertifiedShortcut.
From MetaRocq.SafeChecker Require Import TemplateNatContextStage TemplateNatStagedContext
 TemplateNatOracleBooleanHead TemplateCertifiedStrategy TemplateNatArithmeticValidation.

(** Backend of the sorted reference leaves of the LN checker: the arithmetic
    worker proposals, preceded on the Boolean heads nominated by
    [oracle_boolean_head_selected] by the context-validated Boolean oracle.
    Lean terms contain no fixpoints, so the oracle's source check runs with
    the guard that accepts none. *)
Definition leaf_guard (_ : bool) (_ : Ast.Env.context)
 (_ : TemplateBasicAst.mfixpoint Ast.term) : bool := false.
Definition leaf_validate declarations universes valid_sort valid_instance :=
 @arithmetic_stage_validate arithmetic_stage_context declarations universes valid_sort valid_instance.
Definition leaf_proposal declarations universes valid_sort valid_instance q :=
 if oracle_boolean_head_selected q then
  p_bind (oracle_boolean_head_proposal
    (leaf_validate declarations universes valid_sort valid_instance)
    leaf_guard declarations universes valid_sort valid_instance arithmetic_oracle_fuel q)
   (fun answer => match answer with
    | Some _ => p_ret answer
    | None => TemplateNatWorkerBackend.arithmetic_checked_proposal declarations universes valid_sort valid_instance q end)
 else TemplateNatWorkerBackend.arithmetic_checked_proposal declarations universes valid_sort valid_instance q.
Definition leaf_selected declarations q :=
 TemplateNatWorkerBackend.arithmetic_checked_selected declarations q || oracle_boolean_head_selected q.
Definition leaf_driver declarations universes valid_sort valid_instance :
 template_split_driver declarations universes :=
 template_reselect_driver declarations universes
 (template_shortcut_driver declarations universes (template_completed_backend declarations universes)
  (leaf_proposal declarations universes valid_sort valid_instance)
  (leaf_selected declarations) (TemplateNatWorkerBackend.arithmetic_all_terms_selected declarations))
 (TemplateNatWorkerBackend.arithmetic_execution_selected (leaf_selected declarations)).

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 declarations (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 valid_sort valid_instance
 (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u).

Local Notation validate := (leaf_validate declarations (template_universes Σ) valid_sort valid_instance).
Local Lemma leaf_validate_total raw : exists result, validate raw ↦ result.
Proof.
 destruct (@arithmetic_stage_correct _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  (staged_context_correct wfΣ hInj hHeads hNorm hComparison declarations translated
    valid_sort valid_instance sorts instances) raw) as [result [run _]].
 now exists result.
Qed.
Local Lemma leaf_validated raw : validate raw ↦ Some tt ->
 ∥ ∑ Γ, wf_local Σ Γ * (trans_local Γ = raw) ∥.
Proof.
 intros run.
 destruct (@arithmetic_stage_correct _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  (staged_context_correct wfΣ hInj hHeads hNorm hComparison declarations translated
    valid_sort valid_instance sorts instances) raw) as [result [other spec]].
 assert (same : result = Some tt).
 { destruct run as [ready first], other as [_ second].
   transitivity (value _ ready); [symmetry; apply second|apply first]. }
 subst result. exact spec.
Qed.
Local Lemma leaf_guard_valid : direct_recursive_guard_spec (Σ := Σ) leaf_guard.
Proof. intros is_cofix Γ ds _ _ _ impossible. discriminate impossible. Qed.

Lemma leaf_proposal_sound :
 proposal_sound (TemplateSplit.step declarations (template_universes Σ))
  (leaf_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 pose proof (TemplateNatWorkerBackendProofs.arithmetic_checked_proposal_sound wfΣ hInj hHeads hNorm hComparison
   declarations translated valid_sort valid_instance sorts instances) as worker.
 intros q result observed. unfold leaf_proposal in observed.
 destruct oracle_boolean_head_selected; [|now eapply worker].
 apply arithmetic_validation_bind_inv in observed as [[answer|] [first rest]].
 - apply arithmetic_validation_return_inv in rest; injection rest as <-.
   eapply (oracle_boolean_head_proposal_sound wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances validate leaf_validated
     leaf_guard leaf_guard_valid). exact first.
 - now eapply worker.
Qed.
Lemma leaf_proposal_total :
 proposal_total (leaf_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intro q. unfold leaf_proposal.
 pose proof (TemplateNatWorkerBackendProofs.arithmetic_checked_proposal_total wfΣ hInj hHeads hNorm hComparison
   declarations translated valid_sort valid_instance sorts instances q) as second.
 destruct oracle_boolean_head_selected; [|exact second].
 pose proof (oracle_boolean_head_proposal_total wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances validate leaf_validated leaf_validate_total
     leaf_guard leaf_guard_valid arithmetic_oracle_fuel q) as first.
 assert (run_first : _ ↦ value _ first) by (split; [exact first|intros other; apply unique_value]).
 match goal with |- context [p_bind ?p ?k] =>
  assert (runs : exists result, p_bind p k ↦ result) end.
 { destruct (value _ first) as [answer|] eqn:first_value.
   - exists (Some answer). eapply hasdef_bind; [exact run_first|]. apply hasdef_ret.
   - exists (value _ second). eapply hasdef_bind; [exact run_first|].
     split; [exact second|intros other; apply unique_value]. }
 destruct runs as [result [ready returned]]. exact ready.
Qed.
Definition leaf_certified_backend :
 template_split_backend declarations (template_universes Σ) :=
 template_reselect_backend declarations (template_universes Σ)
 (@template_shortcut_backend declarations (template_universes Σ)
  (template_completed_backend declarations (template_universes Σ))
  (leaf_proposal declarations (template_universes Σ) valid_sort valid_instance)
  (leaf_selected declarations) (TemplateNatWorkerBackend.arithmetic_all_terms_selected declarations)
  leaf_proposal_sound leaf_proposal_total)
 (TemplateNatWorkerBackend.arithmetic_execution_selected (leaf_selected declarations)).
End Correctness.
