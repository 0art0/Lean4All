(* Distributed under the terms of the MIT license. *)
(** * Total conversion without computational deep normalization *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require Export PCUICSafeConversionView PCUICSafeConversionAttemptTotal.
From MetaRocq.SafeChecker Require Import PCUICSafeConversion.
From MetaRocq.PCUIC Require Import PCUICIndProjCheck.

Section CompleteViews.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : ∥ wf Σ ∥) (hInj : ∥ DeepTypeCtorInjStatement Σ ∥) (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥)
 (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
 (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).

Definition certified_view_comparison : typed_view_comparator (Σ := Σ) :=
 total_comparator_of_attempt (try_isconv_term_view_congruence wfΣ hInj hHeads hNorm hComparison)
   (try_isconv_term_view_congruence_total wfΣ hInj hHeads hNorm hComparison).

(** The checker's entry points. None takes a normalization function: the
    complete comparator is built from the totality proof above. *)
Definition isconv_term_or_refute {Γ t u A s}
    (hl : ∥ typing Σ Γ t A ∥) (hr : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :=
  isconv_or_refute wfΣ hInj hHeads hNorm hComparison certified_view_comparison hl hr hAs.
Definition isconv_view_well_founded :=
  isconv_view_well_founded_using wfΣ hInj hHeads hNorm hComparison certified_view_comparison.
Definition guarded_case_head_step :=
  guarded_case_head_step_using wfΣ hInj hNorm hComparison (complete_view_attempt isconv_view_well_founded).
Definition guarded_head_step :=
  guarded_head_step_using wfΣ hInj hHeads hNorm hComparison (complete_view_attempt isconv_view_well_founded).
Definition guarded_neutral_head_typed {Γ A} t (typed : ∥ typing Σ Γ t A ∥) :=
  guarded_neutral_head_typed_using wfΣ hInj hHeads hNorm hComparison (complete_view_attempt isconv_view_well_founded) t typed.
Definition isconv_view_retained := isconv_view_retained_using wfΣ hInj hHeads hNorm hComparison certified_view_comparison.
Definition isconv_term_view {Γ t u A s}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :=
  isconv_term_view_using wfΣ hInj hHeads hNorm hComparison certified_view_comparison ht hu hAs.
Definition isconv_template_view {Γ A v w}
    (left : typed_translation (Σ := Σ) Γ A v) (right : typed_translation (Σ := Σ) Γ A w) :=
  isconv_template_view_using wfΣ hInj hHeads hNorm hComparison certified_view_comparison left right.

(** Reflexive inputs conclude before reduction. *)
Theorem isconv_term_view_reflexive {Γ t A s}
    (ht hu : ∥ typing Σ Γ t A ∥) (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
  conversion_answer (isconv_term_view ht hu hAs) = true.
Proof.
  unfold isconv_term_view, isconv_term_view_using.
  destruct (Classes.eq_dec t t) as [same|different]; [reflexivity|congruence].
Qed.

Theorem isconv_term_view_iff {Γ t u A s}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
  (conversion_answer (isconv_term_view ht hu hAs) = true) <~>
  ∥ convSpec0 typing Σ Γ  t u A ∥.
Proof. apply conversion_result_iff. Qed.

Theorem isconv_term_view_proof {Γ t u A}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort sSProp) ∥) :
  conversion_answer (isconv_term_view ht hu hAs) = true.
Proof.
  apply isconv_term_view_iff. sq. apply conv_PI; try assumption.
  exists sSProp. exact (hAs, box eq_refl).
Qed.

(** Rejection is exactly the absence of declarative conversion. *)
Theorem isconv_term_view_rejection_iff {Γ t u A s}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
  (conversion_answer (isconv_term_view ht hu hAs) = false) <~>
  (∥ convSpec0 typing Σ Γ  t u A ∥ -> False).
Proof. apply conversion_result_rejection_iff. Qed.

Theorem isconv_template_view_iff {Γ A v w}
    (left : typed_translation (Σ := Σ) Γ A v)
    (right : typed_translation (Σ := Σ) Γ A w) :
  (conversion_answer (isconv_template_view left right) = true) <~>
  ∥ translated_conversion left right ∥.
Proof. apply conversion_result_iff. Qed.

(** Checking the translations decides conversion of the original PCUIC terms. *)
Theorem isconv_translated_terms_view_iff {Γ t u A s}
    (ht : typing Σ Γ t A) (hu : typing Σ Γ u A) (hAs : typing Σ Γ A (tSort s)) :
  (conversion_answer (isconv_template_view
    (translate_typed ht hAs) (translate_typed hu hAs)) = true) <~>
  ∥ convSpec0 typing Σ Γ  t u A ∥.
Proof. apply conversion_result_iff. Qed.

(** The deep comparator [isconv_term] is kept as a reference implementation;
    this is the only place a normalization function appears. *)
Theorem isconv_term_view_agrees normalize {Γ t u A s}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
  conversion_answer (isconv_term_view ht hu hAs) =
  conversion_answer (isconv_term wfΣ hInj hHeads hNorm hComparison normalize ht hu hAs).
Proof. apply conversion_result_answer_agrees. Qed.

End CompleteViews.
