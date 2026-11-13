(* Distributed under the terms of the MIT license. *)
(** Lift an inferred-comparison contract through positive lazy delta. Both
    ordinary conversion and comparison of sorted type codes are preserved. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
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
From MetaRocq.UntypedSafeChecker Require Import UntypedNeutralSoundness.
Import TemplateLazyDeltaCorrectness.
Local Open Scope type_scope.

From MetaRocq.SafeChecker Require Import TemplateConversionLazyDeltaSoundness.
From MetaRocq.SafeChecker Require Import TemplateConversionLazyDeltaCompleteness.
Section Inferred.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations}
  (reference : Ast.Env.context -> Ast.term -> Ast.term -> partial (option bool))
  (ordinary_complete : forall Γ t u A s,
    typing Σ Γ t A -> typing Σ Γ u A -> typing Σ Γ A (tSort s) ->
    exists answer : bool, reference (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
      (answer = true <-> ∥ convSpec0 typing Σ Γ t u A ∥))
  (types_complete : forall Γ X Y a b,
    typing Σ Γ X (tSort a) -> typing Σ Γ Y (tSort b) ->
    exists answer : bool, reference (trans_local Γ) (trans X) (trans Y) ↦ Some answer /\
      (answer = true <-> ∥ PCUICConversionChain.Chain Σ Γ X Y ∥)).
Local Abbreviation universes := (template_universes Σ).

Lemma lazy_delta_inferred_reference_sound Γ' t' u' : reference Γ' t' u' ↦ Some true ->
  lazy_delta_comparison_sound (Σ := Σ) Γ' t' u'.
Proof.
  intros computed Γ t u -> -> -> A B left right chain.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) left) as [s sorted].
  pose proof (at_left := PCUICChainCollapse.chain_retype wfΣ
    (PCUICConversionChain.chain_sym chain) right).
  destruct (ordinary_complete Γ t u A s left at_left sorted) as [answer [run correct]].
  apply correct. pose proof (same := hasdef_unique _ _ _ run computed). now injection same.
Qed.

Lemma lazy_delta_inferred_reference_defined Γ t u A B s r
    (left : typing Σ Γ t A) (right : typing Σ Γ u B)
    (sortedL : typing Σ Γ A (tSort s)) (sortedR : typing Σ Γ B (tSort r))
    (comparable : lazy_delta_base_types Σ Γ A B) :
  exists answer : bool, reference (trans_local Γ) (trans t) (trans u) ↦ Some answer.
Proof.
  destruct comparable as [chain|[a [b [-> ->]]]].
  - pose proof (at_left := PCUICChainCollapse.chain_retype wfΣ
      (PCUICConversionChain.chain_sym chain) right).
    destruct (ordinary_complete Γ t u A s left at_left sortedL) as [answer [run _]]. now exists answer.
  - destruct (types_complete Γ t u a b left right) as [answer [run _]]. now exists answer.
Qed.

Theorem lazy_delta_inferred_common Γ t u A s
    (left : typing Σ Γ t A) (right : typing Σ Γ u A) (sorted : typing Σ Γ A (tSort s)) :
  exists answer : bool,
    TemplateLazyDeltaBackend.compare reference declarations universes (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
    (answer = true <-> ∥ convSpec0 typing Σ Γ t u A ∥).
Proof.
  exact (lazy_delta_complete (related_base := fun _ _ _ x => x) wfΣ hInj hHeads hNorm hComparison reference
    lazy_delta_inferred_reference_sound
    lazy_delta_inferred_reference_defined ordinary_complete
    Γ t u A s left right sorted).
Qed.

Theorem lazy_delta_inferred_types Γ X Y a b
    (left : typing Σ Γ X (tSort a)) (right : typing Σ Γ Y (tSort b)) :
  exists answer : bool,
    TemplateLazyDeltaBackend.compare reference declarations universes (trans_local Γ) (trans X) (trans Y) ↦ Some answer /\
    (answer = true <-> ∥ PCUICConversionChain.Chain Σ Γ X Y ∥).
Proof.
  exact (lazy_delta_types_complete (related_base := fun _ _ _ x => x) wfΣ hInj hHeads hNorm hComparison reference
    lazy_delta_inferred_reference_sound
    lazy_delta_inferred_reference_defined types_complete
    Γ X Y a b left right).
Qed.
End Inferred.
