From MetaRocq.SafeChecker Require Import TemplateConversionTwoContexts.
(* Distributed under the terms of the MIT license. *)
(** Definedness and completeness of the public almost-untyped lazy-delta comparator. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.UntypedSafeChecker Require Import UntypedSource.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Reflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAlphaAdmissible
  PCUICAnnotatedSpine PCUICAnnotatedTypingBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalSound.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionSimulations TemplateConversionVerdicts TemplateConversionAgreements TemplateConversionSplitNeutrals TemplateCheckCompleteness PCUICConversionCongruence.
From MetaRocq.Utils Require Import PartialFixpoint.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph
  UntypedConversionSoundness UntypedRecordSoundness UntypedCaseSoundness UntypedFixSoundness.
From MetaRocq.PCUIC Require PCUICWfUniverses.
From MetaRocq.PCUIC Require Import PCUICGlobalEnv PCUICEquality PCUICConversionBoundary PCUICCtxInst.
From MetaRocq.PCUIC.Typing Require Import PCUICSubstCongr.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From Partial Require Import Util Partial PFix.
From Equations.Prop Require Import DepElim.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC Require PCUICAnnotatedTypingUnique PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComparisonInduction PCUICChainCollapse.
From MetaRocq.SafeChecker Require PCUICSafeConversionElChains TemplateCheckCompleteness.
Import TemplateConversionSimulations.TemplateConversionSpine
  TemplateConversionSimulations.TemplateConversionSyntactic
  TemplateConversionVerdicts.TemplateConversionErasureCoherence.
Set Default Goal Selector "!".

From MetaRocq.SafeChecker Require Import TemplateConversionLazyDelta TemplateConversionLazyDeltaCorrectness TemplateConversionLazyDeltaBackend.
From MetaRocq.UntypedSafeChecker Require Import UntypedNeutralSoundness UntypedLocalSoundness.
Import TemplateLazyDeltaCorrectness.
Local Open Scope type_scope.

From MetaRocq.UntypedSafeChecker Require Import UntypedLazyDeltaSoundness UntypedGlobalCompleteness
  UntypedCompleteness UntypedRecordCompleteness UntypedNeutralCompleteness UntypedCaseCompleteness.
From MetaRocq.SafeChecker Require Import TemplateConversionLazyDeltaCompleteness.
From MetaRocq.SafeChecker Require Import TemplateConversionDeltaHeightCorrectness.
Section Completeness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations}
   .
Local Abbreviation universes := (template_universes Σ).
Context `{backend : template_split_backend declarations universes}.
Context (translated : untyped_source_contract Σ declarations backend).


Let reference_obligations :=
  completeness_from_neutral (pst := pst)
   (engine := reference_execution declarations universes)
   (engine_correct := UntypedCompletenessSteps.reference_execution_correct wfΣ hInj hHeads hNorm hComparison translated) wfΣ hInj hHeads hNorm hComparison translated
    (neutral_obligations_from (pst := pst) (engine := reference_execution declarations universes)
   (engine_correct := UntypedCompletenessSteps.reference_execution_correct wfΣ hInj hHeads hNorm hComparison translated) wfΣ hInj hHeads hNorm hComparison translated
      (neutral_shapes_complete (pst := pst) (engine := reference_execution declarations universes)
   (engine_correct := UntypedCompletenessSteps.reference_execution_correct wfΣ hInj hHeads hNorm hComparison translated) wfΣ hInj hHeads hNorm hComparison translated)
      (tops_complete (pst := pst) (engine := reference_execution declarations universes)
   (engine_correct := UntypedCompletenessSteps.reference_execution_correct wfΣ hInj hHeads hNorm hComparison translated) wfΣ hInj hHeads hNorm hComparison translated)).

Lemma untyped_lazy_delta_reference_defined Γ t u A B s r
  (left : typing Σ Γ t A) (right : typing Σ Γ u B)
  (sortedL : typing Σ Γ A (tSort s)) (sortedR : typing Σ Γ B (tSort r))
  (comparable : lazy_delta_base_types Σ Γ A B) :
  exists answer : bool, untyped_reference_conversion declarations universes (trans_local Γ) (trans t) (trans u) ↦ Some answer.
Proof.
  destruct (@TypingCertificates.deep_type_normalization_in cf gc Σ hNorm Γ t A s left sortedL)
    as [nA [n certificate]].
  pose proof (progress := @untyped_progress cf gc pc pst Σ declarations backend (reference_execution declarations universes) reference_obligations
    (utask_values Γ t u A B s r n nA certificate) left right sortedL sortedR comparable).
  destruct progress as [answer [computed _]]. exists answer.
  exact (untyped_graph_value _ _ _ _ computed).
Qed.

Theorem untyped_argument_complete Γ t u A s
    (left : typing Σ Γ t A) (right : typing Σ Γ u A) (sorted : typing Σ Γ A (tSort s)) :
  exists answer,
    untyped_argument_conversion declarations universes (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
    (answer = true <-> ∥ convSpec0 typing Σ Γ t u A ∥).
Proof.
  eapply (@lazy_delta_complete cf gc pc pst gcc Σ wfΣ hInj hHeads hNorm hComparison
    declarations (untyped_reference_conversion declarations universes) _ (lazy_delta_base_types Σ) (fun _ _ _ x => x) _ _
    Γ t u A s left right sorted).
  Unshelve.
  - exact (untyped_lazy_delta_reference_sound wfΣ hInj hHeads hNorm hComparison translated).
  - exact untyped_lazy_delta_reference_defined.
  - exact (UntypedGlobalCompleteness.untyped_reference_complete wfΣ hInj hHeads hNorm hComparison translated).
Qed.
Lemma untyped_argument_defined Γ t u A B s r
    (left : typing Σ Γ t A) (right : typing Σ Γ u B)
    (sortedL : typing Σ Γ A (tSort s)) (sortedR : typing Σ Γ B (tSort r))
    (related : lazy_delta_base_types Σ Γ A B) :
  exists answer : bool, untyped_argument_conversion declarations universes (trans_local Γ) (trans t) (trans u) ↦ Some answer.
Proof.
  eapply (@lazy_delta_defined cf gc pc pst gcc Σ wfΣ hInj hHeads hNorm hComparison
    declarations (untyped_reference_conversion declarations universes) _ (lazy_delta_base_types Σ) (fun _ _ _ x => x) _
    Γ t u A B s r left right sortedL sortedR related).
  Unshelve.
  - exact (untyped_lazy_delta_reference_sound wfΣ hInj hHeads hNorm hComparison translated).
  - exact untyped_lazy_delta_reference_defined.
Qed.
Theorem untyped_height_complete Γ t u A s
    (left : typing Σ Γ t A) (right : typing Σ Γ u A) (sorted : typing Σ Γ A (tSort s)) :
  exists answer,
    untyped_height_conversion declarations universes (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
    (answer = true <-> ∥ convSpec0 typing Σ Γ t u A ∥).
Proof.
  exact (delta_height_common wfΣ hInj hHeads hNorm
    (source_constants _ _ _ translated)
    _ (lazy_delta_base_types Σ) (fun _ _ _ x => x) untyped_argument_defined untyped_argument_complete Γ t u A s left right sorted).
Qed.
Lemma untyped_height_defined Γ t u A B s r
    (left : typing Σ Γ t A) (right : typing Σ Γ u B)
    (sortedL : typing Σ Γ A (tSort s)) (sortedR : typing Σ Γ B (tSort r))
    (related : lazy_delta_base_types Σ Γ A B) :
  exists answer : bool, untyped_height_conversion declarations universes (trans_local Γ) (trans t) (trans u) ↦ Some answer.
Proof.
  exact (delta_height_progress wfΣ hInj hHeads hNorm
    (source_constants _ _ _ translated)
    _ (lazy_delta_base_types Σ) untyped_argument_defined Γ t u A B s r left right sortedL sortedR related).
Qed.
Theorem untyped_frontend_complete Γ t u A s
    (left : typing Σ Γ t A) (right : typing Σ Γ u A) (sorted : typing Σ Γ A (tSort s)) :
  exists answer,
    untyped_frontend_conversion declarations universes (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
    (answer = true <-> ∥ convSpec0 typing Σ Γ t u A ∥).
Proof.
  eapply (@lazy_delta_complete cf gc pc pst gcc Σ wfΣ hInj hHeads hNorm hComparison
    declarations (untyped_height_conversion declarations universes) _ (lazy_delta_base_types Σ) (fun _ _ _ x => x) _ _
    Γ t u A s left right sorted).
  Unshelve.
  - exact (untyped_height_reference_sound wfΣ hInj hHeads hNorm hComparison translated).
  - exact untyped_height_defined.
  - exact untyped_height_complete.
Qed.
(** On well-typed comparisons the optimization preserves both verdicts, not
    just successful reference executions. *)
Theorem untyped_frontend_agrees_with_reference Γ t u A s
    (left : typing Σ Γ t A) (right : typing Σ Γ u A) (sorted : typing Σ Γ A (tSort s)) :
  exists answer,
    untyped_reference_conversion declarations universes (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
    untyped_frontend_conversion declarations universes (trans_local Γ) (trans t) (trans u) ↦ Some answer.
Proof.
  destruct (UntypedGlobalCompleteness.untyped_reference_complete wfΣ hInj hHeads hNorm
    hComparison translated Γ t u A s left right sorted) as [original [reference correct_reference]].
  destruct (untyped_frontend_complete Γ t u A s left right sorted) as [answer [computed correct]].
  assert (same : answer = original).
  { destruct answer, original; try reflexivity.
    - pose proof (proj2 correct_reference (proj1 correct eq_refl)). discriminate.
    - pose proof (proj2 correct (proj1 correct_reference eq_refl)). discriminate. }
  subst answer. exists original. now split.
Qed.
End Completeness.
