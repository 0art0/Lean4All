(* Distributed under the terms of the MIT license. *)
(** The annotation-only rejection fixture has no pair of typing certificates
    under the existing recovery hypotheses. This is a logical regression, not
    a computation test quantified over possibly inconsistent typing witnesses. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionComplete
  PCUICSafeConversionViewTests TemplateFixpointCompleteness
  TemplateConversionCoherence TemplateConversionParityTests.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
#[local] Existing Instance sprop_checker_flags.

Theorem projection_parameter_fixture_has_no_typed_pair
  (wfΣ : wf view_record_env) (hInj : Property1 view_record_env)
  (hNorm : TypingCertificates.DeepNormalizationIn view_record_env)
  (hComparison : DeclarativeComparisonInjectivity view_record_env)
  (guards : forall kind Γ ds, {guard kind view_record_env Γ ds} +
    {~ guard kind view_record_env Γ ds})
  (compatible : annotation_recursive_compatibility (Σ := view_record_env))
  (ht : ∥ typing view_record_env view_app_context
    (view_par_proj [tInd view_record_ind [] []] (tRel 0)) view_boxed_record ∥)
  (hu : ∥ typing view_record_env view_app_context
    (view_par_proj [view_boxed_record] (tRel 0)) view_boxed_record ∥)
  (hAs : ∥ typing view_record_env view_app_context view_boxed_record (tSort Sort.type1) ∥) :
  False.
Proof.
  pose proof (accepted := certified_view_equal_erasure wfΣ hInj hNorm hComparison
    guards compatible ht hu hAs projection_parameter_annotations_have_identical_erasure).
  assert (rejected : conversion_answer
    (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) ht hu hAs) = false).
  { reflexivity. }
  congruence.
Qed.
