(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
(** * Certified executable annotation recovery

    Annotation derivations are the reference judgment for Template inputs.
    Recovery covers every constructor of that judgment, including mutual
    fixpoints and cofixpoints.  Its result is typed at the reference type and
    convertible to the reference term; readback records cast removal and
    eta expansion. The public entry points instantiate the syntax normalizer;
    certified normalization supplies bounds for that evaluator. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComplete.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView PCUICNormalization
  PCUICCertifiedNormalizationFuel
  TemplateBidirectional TemplateAnnotationSearch TemplateAnnotationCompleteness
  TemplateMetadataCompleteness TemplateElaborationCompleteness
  TemplateFixpointCompleteness TemplateRecursiveIntegration TemplateTypingCompleteness.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Template Require Ast.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Recovery.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) (conversion_budget head_fuel : nat)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

Local Definition normalize : annotation_normalization_function (Σ := Σ) :=
  normalization_from_deep_normalization (sq wfΣ) (sq hNorm) (sq hInj) (sq hComparison) guards.

(** The head evaluator makes the sort reader complete at every shallow budget. *)
Let reads := read_type_sort_total wfΣ hInj hNorm normalize head_fuel.

(** The public search runs the syntax evaluator with certified fuel bounds. *)
Definition infer_template_annotations fuel Γ (hwΓ : ∥ wf_local Σ Γ ∥) raw :
    option (inferred_term (Σ := Σ) Γ raw) :=
  infer_template (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize conversion_budget head_fuel
    guards fuel Γ hwΓ raw.

Definition check_template_annotations fuel {Γ} (hwΓ : ∥ wf_local Σ Γ ∥) raw {A s}
    (expected : ∥ typing Σ Γ A (tSort s) ∥) : option (checked_term (Σ := Σ) Γ raw A) :=
  check_template (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize conversion_budget head_fuel
    guards fuel hwΓ raw expected.

Context (compatible : annotation_recursive_compatibility (Σ := Σ)).

Local Definition recovery_settings : validation_settings Σ :=
  {| validation_environment := wfΣ;
     validation_injectivity := hInj;
     validation_normalization := hNorm;
     validation_comparison_injectivity := hComparison;
     validation_normalizer := normalize;
     validation_conversion_budget := conversion_budget;
     validation_head_fuel := head_fuel;
     validation_guard := guards |}.

(** Typing of the PCUIC source suffices for recovery of its erasure. The
    reconstructed caches and inferred type may differ; its subject agrees
    with the source at the source's assigned type. *)
Theorem infer_typed_template_annotations_complete {Γ t A}
    (typed : typing Σ Γ t A) (hwΓ : ∥ wf_local Σ Γ ∥) :
  eventually (fun fuel =>
    {result : inferred_term (Σ := Σ) Γ (trans t) &
      (infer_template_annotations fuel Γ hwΓ (trans t) = Some result) *
      ∥ cumulSpec0 typing Σ Γ Conv t result.π1 A ∥}).
Proof.
  destruct (typed_erasure_inference_complete recovery_settings compatible typed)
    as [bound complete].
  exists bound. intros fuel enough.
  exact (complete fuel enough Γ (map_squash (fun h => cumul_ctx_pb_refl h) hwΓ) hwΓ).
Qed.

Theorem typed_annotation_recovery_complete {Γ t A s}
    (typed : typing Σ Γ t A) (hwΓ : ∥ wf_local Σ Γ ∥)
    (expected : ∥ typing Σ Γ A (tSort s) ∥) :
  eventually (fun fuel =>
    {result : checked_term (Σ := Σ) Γ (trans t) A &
      (check_template_annotations fuel hwΓ (trans t) expected = Some result) *
      ∥ cumulSpec0 typing Σ Γ Conv t result.π1 A ∥}).
Proof.
  destruct (infer_typed_template_annotations_complete typed hwΓ) as [bound complete].
  exists bound. intros fuel enough.
  destruct (complete fuel enough) as [inferred [found agreement]].
  destruct (answered (check_reconstructed_term wfΣ hInj hNorm hComparison normalize
    conversion_budget head_fuel expected inferred agreement))
    as [result [checked subjects]].
  exists result. split; [|exact subjects].
  unfold check_template_annotations, check_template.
  unfold infer_template_annotations in found.
  now rw found.
Qed.

(** The caller supplies neither an annotation derivation nor a fuel bound. *)
Theorem recover_typed_template_annotations {Γ t A} (typed : typing Σ Γ t A) :
  ∥ {s & {expected : ∥ typing Σ Γ A (tSort s) ∥ &
    {fuel : nat & {result : checked_term (Σ := Σ) Γ (trans t) A &
      (check_template_annotations fuel (sq (typing_wf_local typed)) (trans t) expected = Some result) *
      ∥ cumulSpec0 typing Σ Γ Conv t result.π1 A ∥}}}} ∥.
Proof.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [s expected].
  destruct (typed_annotation_recovery_complete typed (sq (typing_wf_local typed)) (sq expected))
    as [bound complete].
  destruct (complete bound (Nat.le_refl bound)) as [result certified].
  apply sq. exists s, (sq expected), bound, result. exact certified.
Qed.

(** An inference derivation suffices to check the recovered term at its
    reference type, even if inference chooses a different convertible type. *)
Theorem annotation_recovery_complete {Γ raw t A s}
    (derivation : annotation_derivation wfΣ hInj hNorm hComparison normalize conversion_budget
      (ej_infer Γ raw t A)) (hwΓ : ∥ wf_local Σ Γ ∥)
    (expected : ∥ typing Σ Γ A (tSort s) ∥) :
  eventually (fun fuel =>
    {result : checked_term (Σ := Σ) Γ raw A &
      (check_template_annotations fuel hwΓ raw expected = Some result) *
      ∥ cumulSpec0 typing Σ Γ Conv t result.π1 A ∥}).
Proof.
  destruct (infer_annotation_complete wfΣ hInj hNorm hComparison normalize conversion_budget
    head_fuel guards compatible derivation hwΓ) as [bound complete].
  exists bound. intros fuel enough.
  destruct (complete fuel enough) as [inferred [found agreement]].
  destruct (answered (check_reconstructed_term wfΣ hInj hNorm hComparison normalize
    conversion_budget head_fuel expected inferred agreement))
    as [result [checked subjects]].
  exists result. split; [|exact subjects]. unfold check_template_annotations, check_template. now rw found.
Qed.

(** Completeness computes a sufficient fuel bound.  Neither fuel nor a
    separate certificate for the reference type is required from the caller.
    The reference type's sort comes from the reference derivation, which is
    propositional, so the whole statement is: the search succeeds at some
    sufficient fuel.  What computes is the search, not this bound. *)
Theorem recover_template_annotations {Γ raw t A}
    (derivation : annotation_derivation wfΣ hInj hNorm hComparison normalize conversion_budget
      (ej_infer Γ raw t A)) (hwΓ : ∥ wf_local Σ Γ ∥) :
  ∥ {s & {expected : ∥ typing Σ Γ A (tSort s) ∥ &
    {fuel : nat & {result : checked_term (Σ := Σ) Γ raw A &
      (check_template_annotations fuel hwΓ raw expected = Some result) *
      ∥ cumulSpec0 typing Σ Γ Conv t result.π1 A ∥}}}} ∥.
Proof.
  pose proof (typed := annotation_recovery wfΣ hInj hNorm hComparison normalize
    conversion_budget derivation hwΓ).
  destruct typed as [typed0]. apply sq.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typed0) as [s expected].
  destruct (annotation_recovery_complete derivation hwΓ (sq expected)) as [bound complete].
  destruct (complete bound (Nat.le_refl bound)) as [result certified].
  exists s, (sq expected), bound, result. exact certified.
Qed.

(** Two reference reconstructions of the same input agree up to conversion.
    Both searches use the same ambient context and a common sufficient fuel. *)
Theorem annotation_reconstructions_convertible {Γ raw t u A B}
    (left : annotation_derivation wfΣ hInj hNorm hComparison normalize conversion_budget
      (ej_infer Γ raw t A))
    (right : annotation_derivation wfΣ hInj hNorm hComparison normalize conversion_budget
      (ej_infer Γ raw u B)) (hwΓ : ∥ wf_local Σ Γ ∥) :
  ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
  destruct (infer_annotation_complete wfΣ hInj hNorm hComparison normalize conversion_budget
    head_fuel guards compatible left hwΓ) as [boundL completeL].
  destruct (infer_annotation_complete wfΣ hInj hNorm hComparison normalize conversion_budget
    head_fuel guards compatible right hwΓ) as [boundR completeR].
  destruct (completeL (Nat.max boundL boundR) (Nat.le_max_l _ _))
    as [resultL [foundL conversionL]].
  destruct (completeR (Nat.max boundL boundR) (Nat.le_max_r _ _))
    as [resultR [foundR conversionR]].
  rw foundL in foundR. inversion foundR; subst resultR.
  pose proof (cl := conversionL). destruct cl as [conversionL0].
  pose proof (cr := conversionR). destruct cr as [conversionR0].
  pose proof (rec := annotation_recovery wfΣ hInj hNorm hComparison normalize
    conversion_budget left hwΓ).
  destruct rec as [rec0]. apply sq.
  eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) rec0)
    |exact conversionL0|].
  exact (reconstructed_subject_retype wfΣ
    (cumul_Sym typing Σ Γ Conv u resultL.π1 B conversionR0)
    (cumul_typing wfΣ Γ Conv t resultL.π1 A conversionL0).2).
Qed.

(** Their assigned types agree as well, including when casts or recovered
    annotations lead the two derivations to choose different types. *)
Theorem annotation_reconstruction_types_convertible {Γ raw t u A B}
    (left : annotation_derivation wfΣ hInj hNorm hComparison normalize conversion_budget
      (ej_infer Γ raw t A))
    (right : annotation_derivation wfΣ hInj hNorm hComparison normalize conversion_budget
      (ej_infer Γ raw u B)) (hwΓ : ∥ wf_local Σ Γ ∥) :
  ∥ {s & cumulSpec0 typing Σ Γ Conv A B (tSort s)} ∥.
Proof.
  pose proof (conv := annotation_reconstructions_convertible left right hwΓ).
  destruct conv as [conv0].
  pose proof (rec := annotation_recovery wfΣ hInj hNorm hComparison normalize
    conversion_budget right hwΓ).
  destruct rec as [rec0]. apply sq.
  exact (reconstructed_type_conversion wfΣ conv0 rec0).
Qed.
End Recovery.
