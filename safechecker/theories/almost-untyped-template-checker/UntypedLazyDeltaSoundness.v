From MetaRocq.SafeChecker Require Import TemplateConversionTwoContexts.
(* Distributed under the terms of the MIT license. *)
(** Soundness of the public almost-untyped lazy-delta comparator. *)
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

From MetaRocq.SafeChecker Require Import TemplateConversionLazyDeltaSoundness TemplateConversionLazyDelta TemplateConversionLazyDeltaCorrectness TemplateConversionLazyDeltaBackend.
From MetaRocq.UntypedSafeChecker Require Import UntypedNeutralSoundness UntypedLocalSoundness.
Import TemplateLazyDeltaCorrectness.
Local Open Scope type_scope.

From MetaRocq.SafeChecker Require Import TemplateConversionDeltaHeightCorrectness.
Section Soundness.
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

Lemma untyped_lazy_delta_reference_sound Γ' t' u' :
  untyped_reference_conversion declarations universes Γ' t' u' ↦ Some true ->
  lazy_delta_comparison_sound (Σ := Σ) Γ' t' u'.
Proof.
  intros computed Γ t u -> -> -> A B left right chain.
  exact (untyped_convertible_conversion wfΣ hInj hHeads hNorm hComparison
    (untyped_reference_checker_sound wfΣ hInj hHeads hNorm hComparison translated Γ t u computed) left right chain).
Qed.

Theorem untyped_argument_checker_sound Γ t u :
  untyped_argument_conversion declarations universes (trans_local Γ) (trans t) (trans u) ↦ Some true ->
  untyped_convertible (Σ := Σ) Γ t u.
Proof.
  intro computed.
  destruct (lazy_delta_acceptance_origin wfΣ hInj hHeads hNorm hComparison
    (untyped_reference_conversion declarations universes) untyped_lazy_delta_reference_sound
    _ _ _ computed) as [fallback|neutral].
  - exact (untyped_reference_checker_sound wfΣ hInj hHeads hNorm hComparison translated Γ t u fallback).
  - exact (neutral_convertible_sound wfΣ hInj hHeads hNorm hComparison neutral
      eq_refl Γ t u eq_refl eq_refl eq_refl).
Qed.
Theorem untyped_height_checker_sound Γ t u :
  untyped_height_conversion declarations universes (trans_local Γ) (trans t) (trans u) ↦ Some true ->
  untyped_convertible (Σ := Σ) Γ t u.
Proof.
  exact (delta_height_sound wfΣ hInj hHeads hNorm
    (source_constants _ _ _ translated)
    _ untyped_argument_checker_sound Γ t u).
Qed.
Lemma untyped_height_reference_sound Γ' t' u' :
  untyped_height_conversion declarations universes Γ' t' u' ↦ Some true ->
  lazy_delta_comparison_sound (Σ := Σ) Γ' t' u'.
Proof.
  intros computed Γ t u -> -> -> A B left right chain.
  exact (untyped_convertible_conversion wfΣ hInj hHeads hNorm hComparison
    (untyped_height_checker_sound Γ t u computed) left right chain).
Qed.
Theorem untyped_frontend_checker_sound Γ t u :
  untyped_frontend_conversion declarations universes (trans_local Γ) (trans t) (trans u) ↦ Some true ->
  untyped_convertible (Σ := Σ) Γ t u.
Proof.
  intro computed.
  destruct (lazy_delta_acceptance_origin wfΣ hInj hHeads hNorm hComparison
    (untyped_height_conversion declarations universes) untyped_height_reference_sound
    _ _ _ computed) as [fallback|neutral].
  - exact (untyped_height_checker_sound Γ t u fallback).
  - exact (neutral_convertible_sound wfΣ hInj hHeads hNorm hComparison neutral
      eq_refl Γ t u eq_refl eq_refl eq_refl).
Qed.
End Soundness.
