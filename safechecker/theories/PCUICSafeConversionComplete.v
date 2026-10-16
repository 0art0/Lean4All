(* Distributed under the terms of the MIT license. *)
(** * Total conversion without computational deep normalization *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require Export PCUICSafeConversionView PCUICSafeConversionAttemptTotal.
From MetaRocq.SafeChecker Require Import PCUICSafeConversion PCUICEqualityDec.

Section CompleteViews.
Context {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥)
 (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
 (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).

Definition certified_view_comparison : typed_view_comparator (Σ := Σ) :=
 total_comparator_of_attempt (try_isconv_term_view_congruence wfΣ hInj hNorm hComparison)
   (try_isconv_term_view_congruence_total wfΣ hInj hNorm hComparison).

Definition isconv_term_view_complete {Γ t u A s}
 (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
 (hs : ∥ typing Σ Γ A (tSort s) ∥) :=
 isconv_term_view_using wfΣ hInj hNorm hComparison certified_view_comparison ht hu hs.

Theorem isconv_term_view_complete_iff {Γ t u A s}
 (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
 (hs : ∥ typing Σ Γ A (tSort s) ∥) :
 conversion_answer (isconv_term_view_complete ht hu hs) = true <~>
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof. apply conversion_result_iff. Qed.

(** Compatibility entry point: the normalization argument is retained for
    existing clients and is not evaluated. New clients can use
    [certified_view_comparison] directly. *)
Definition deep_comparison (_normalize : normalization_function (Σ := Σ)) : typed_view_comparator :=
  certified_view_comparison.

Definition isconv_term_or_refute normalize {Γ t u A s}
    (hl : ∥ typing Σ Γ t A ∥) (hr : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :=
  isconv_or_refute wfΣ hInj hNorm hComparison (deep_comparison normalize) hl hr hAs.
Definition isconv_view_well_founded normalize :=
  isconv_view_well_founded_using wfΣ hInj hNorm hComparison (deep_comparison normalize).
Definition guarded_case_head_step normalize :=
  guarded_case_head_step_using wfΣ hInj hNorm hComparison (complete_view_attempt (isconv_view_well_founded normalize)).
Definition guarded_head_step normalize :=
  guarded_head_step_using wfΣ hInj hNorm hComparison (complete_view_attempt (isconv_view_well_founded normalize)).
Definition guarded_neutral_head_typed normalize {Γ A} t (typed : ∥ typing Σ Γ t A ∥) :=
  guarded_neutral_head_typed_using wfΣ hInj hNorm hComparison (complete_view_attempt (isconv_view_well_founded normalize)) t typed.
Definition isconv_view_retained normalize := isconv_view_retained_using wfΣ hInj hNorm hComparison (deep_comparison normalize).
Definition isconv_term_view normalize {Γ t u A s}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :=
  isconv_term_view_using wfΣ hInj hNorm hComparison (deep_comparison normalize) ht hu hAs.
Definition isconv_template_view normalize {Γ A v w}
    (left : typed_translation (Σ := Σ) Γ A v) (right : typed_translation (Σ := Σ) Γ A w) :=
  isconv_template_view_using wfΣ hInj hNorm hComparison (deep_comparison normalize) left right.

(** Reflexive inputs conclude before reduction. *)
Theorem isconv_term_view_reflexive normalize {Γ t A s}
    (ht hu : ∥ typing Σ Γ t A ∥) (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
  conversion_answer (isconv_term_view normalize ht hu hAs) = true.
Proof.
  unfold isconv_term_view, isconv_term_view_using.
  destruct (Classes.eq_dec t t) as [same|different]; [reflexivity|congruence].
Qed.

Theorem isconv_term_view_iff normalize {Γ t u A s}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
  (conversion_answer (isconv_term_view normalize ht hu hAs) = true) <~>
  ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof. apply conversion_result_iff. Qed.

Theorem isconv_term_view_proof normalize {Γ t u A}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort sSProp) ∥) :
  conversion_answer (isconv_term_view normalize ht hu hAs) = true.
Proof.
  apply isconv_term_view_iff. sq. apply cumul_PI; try assumption.
  exists sSProp. exact (hAs, eq_refl).
Qed.

(** Rejection is exactly the absence of declarative conversion. *)
Theorem isconv_term_view_rejection_iff normalize {Γ t u A s}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
  (conversion_answer (isconv_term_view normalize ht hu hAs) = false) <~>
  (∥ cumulSpec0 typing Σ Γ Conv t u A ∥ -> False).
Proof. apply conversion_result_rejection_iff. Qed.

Theorem isconv_template_view_iff normalize {Γ A v w}
    (left : typed_translation (Σ := Σ) Γ A v)
    (right : typed_translation (Σ := Σ) Γ A w) :
  (conversion_answer (isconv_template_view normalize left right) = true) <~>
  ∥ translated_conversion left right ∥.
Proof. apply conversion_result_iff. Qed.

(** Checking the translations decides conversion of the original PCUIC terms. *)
Theorem isconv_translated_terms_view_iff normalize {Γ t u A s}
    (ht : typing Σ Γ t A) (hu : typing Σ Γ u A) (hAs : typing Σ Γ A (tSort s)) :
  (conversion_answer (isconv_template_view normalize
    (translate_typed ht hAs) (translate_typed hu hAs)) = true) <~>
  ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof. apply conversion_result_iff. Qed.

Theorem isconv_term_view_agrees normalize {Γ t u A s}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
  conversion_answer (isconv_term_view normalize ht hu hAs) =
  conversion_answer (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs).
Proof. apply conversion_result_answer_agrees. Qed.

End CompleteViews.
