(* Distributed under the terms of the MIT license. *)
(** Source preservation for opaque weak-head exposure.  Recursive calls retain
    both their real execution graph and their source conversion invariant. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedProjection PCUICAnnotatedSpine PCUICConversionBoundary PCUICWfUniverses PCUICClosedTyp.
From MetaRocq.PCUIC Require Import PCUICBranchInstantiation PCUICGlobalEnv PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalSound
  PCUICComputationalNormalSound PCUICNormalCertificate PCUICNormalInjectivity
  PCUICComputationalNormalCertification PCUICDeepNormal PCUICNormalComparisonInduction.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  TemplateConversionTwoContexts TemplateConversionExecution TemplateConversionDeltaFree
  TemplateConversionDeltaFocus TemplateConversionDeltaFocusSoundness
  TemplateConversionSimulations TemplateConversionDeltaHeightSoundness.
From Partial Require Import Util Partial PFix.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.
Import ListNotations.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Local Opaque computational_image.

From MetaRocq.SafeChecker Require Import TemplateConversionFoundations
  TemplateConversionHeadRanks TemplateConversionPartialProofs TemplateConversionDeltaFreeSoundness TemplateConversionDeltaFreeApplications TemplateConversionDeltaFreeCaseSoundness TemplateConversionEnvironmentModel.
Import TemplateConversionFoundations.TemplateConversionTranslation.
Import TemplateConversionFoundations.TemplateConversionContexts.
Import TemplateDeltaFreeSource ComputationalSoundness.

From MetaRocq.SafeChecker Require Import TemplateConversionDeltaFreeSteps TemplateConversionDeltaFreeTotality TemplateConversionSourceGuards TemplateConversionDeltaFreeConstantSoundness TemplateConversionDeltaFreeQuotSoundness.
From MetaRocq.UntypedSafeChecker Require Import UntypedSource.

Module TemplateDeltaFreeCorrectness.
Section Source.
Context {pc : PositivityCriterion} {pst : PositivityStable}
 {cf : checker_flags} {gc : GuardChecker}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 `{backend : template_split_backend declarations (template_universes Σ)}
 (source : untyped_source_contract Σ declarations backend).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation invariant := (call_invariant (Σ:=Σ) declarations).

Theorem expose_total Γ t A
 (typed : typing Σ Γ t A) (relevant : is_relevant typing Σ Γ A) :
 exists raw, TemplateDeltaFree.expose declarations universes (trans_local Γ) (trans t) ↦ Some raw.
Proof.
 destruct relevant as [s [sorted [relevant]]].
 have nonproof : Sort.is_sprop s = false := PCUICNormalComparisonInduction.relevant_sort_not_sprop s relevant.
 destruct (source_value_head_total Σ declarations backend source Γ t A s typed sorted nonproof)
   as [H [[converted normal] retained]].
 pose proof (TemplateDeltaFreeTotality.translated_quotient_bodies_opaque wfΣ
   (source_constants Σ declarations backend source)) as opaque.
 destruct (TemplateDeltaFreeTotality.retained_head_totality declarations universes backend opaque
   (trans_local Γ) (trans t) (trans H) retained) as [raw [execution _]].
 exists raw. exact (proj1 (computational_pfix_graph_iff
   (TemplateDeltaFree.step declarations universes)
   (request_whnf (trans_local Γ) (trans t)) (Some raw)) execution).
Qed.

Let quot_lift_dispatch := TemplateDeltaFreeQuotSource.quot_lift_dispatch wfΣ hNorm hInj hHeads
 (source_constants Σ declarations backend source).

Let constant_dispatch := TemplateDeltaFreeConstantSource.constant_dispatch wfΣ hNorm hInj
 (source_constants Σ declarations backend source) quot_lift_dispatch.

Theorem expose_sound Γ t A raw
 (typed : typing Σ Γ t A) (relevant : is_relevant typing Σ Γ A) :
 TemplateDeltaFree.expose declarations universes (trans_local Γ) (trans t) ↦ Some raw ->
 result (Σ:=Σ) Γ t A (Some raw).
Proof.
 apply (TemplateDeltaFreeSteps.expose_sound wfΣ hNorm hInj hHeads declarations constant_dispatch
   (source_environment Σ declarations backend source)
   (source_singleton_guard wfΣ hInj hHeads hNorm hComparison source) Γ t A raw typed relevant).
Qed.

Theorem expose_total_sound Γ t A
 (typed : typing Σ Γ t A) (relevant : is_relevant typing Σ Γ A) :
 exists raw, TemplateDeltaFree.expose declarations universes (trans_local Γ) (trans t) ↦ Some raw /\
   result (Σ:=Σ) Γ t A (Some raw).
Proof.
 destruct (expose_total Γ t A typed relevant) as [raw computed].
 exists raw. split; [exact computed|exact (expose_sound Γ t A raw typed relevant computed)].
Qed.
End Source.
End TemplateDeltaFreeCorrectness.
