(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
(** * Typing and universe lemmas for annotated metadata *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCtxInst
  PCUICAnnotatedTypingBoundary PCUICGlobalEnv PCUICAnnotatedProjection PCUICWfUniverses PCUICEquality PCUICCases PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalForms.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView TemplateBidirectional TemplateAnnotationSearch
  TemplateAnnotationCompleteness.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Record validation_settings {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env_ext) := {
  validation_environment : wf Σ;
  validation_injectivity : Property1 Σ;
  validation_normalization : TypingCertificates.DeepNormalizationIn Σ;
  validation_comparison_injectivity : DeclarativeComparisonInjectivity Σ;
  validation_normalizer : annotated_head_exposure (Σ);
  validation_guard : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}
}.

Arguments validation_environment {cf gc pc pst Σ} _.
Arguments validation_injectivity {cf gc pc pst Σ} _.
Arguments validation_normalization {cf gc pc pst Σ} _.
Arguments validation_comparison_injectivity {cf gc pc pst Σ} _.
Arguments validation_normalizer {cf gc pc pst Σ} _.
Arguments validation_guard {cf gc pc pst Σ} _ _ _ _.
