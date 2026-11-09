(* Distributed under the terms of the MIT license. *)
(** * Exposing a type's weak-head form without a normalizer

    Annotation recovery reads sorts and products off the weak-head form of a
    type. This file computes that form with the certified head reduction the
    conversion checker uses: ordinary steps, and singleton iota guarded by the
    total certified comparison. Termination comes from [DeepNormalizationIn]
    through accessibility, and the stopping point is weak-head normal because
    the guarded step makes progress on every term that has a step. No
    normalization function is involved. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAlphaAdmissible PCUICWfUniverses.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView
  PCUICSafeConversionAttemptProperties PCUICSafeConversionHeadProgress
  PCUICSafeConversionComplete.
From Stdlib Require Import Init.Wf.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

(** What an exposure certifies: the exposed form is weak-head normal, and at
    every sort the type lives at, the form is typed there and convertible to
    the type. This is what recovery uses to retype a term along the exposure. *)
Definition exposed_head {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env_ext) Γ A u : Type :=
  (forall s, typing Σ Γ A (tSort s) ->
    typing Σ Γ u (tSort s) * cumulSpec0 typing Σ Γ Conv A u (tSort s))
  * C.whnf Σ Γ u.

Lemma super_sort_not_sprop s : Sort.is_sprop (Sort.super s) = false.
Proof. destruct s; reflexivity. Qed.

Section Exposure.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
  (hInj : ∥ DeepTypeCtorInjStatement Σ ∥) (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥) (hNorm : ∥ C.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).

(** Singleton guards are decided by the total certified comparison, so every
    guard query the head search can issue gets a verdict. *)
Definition exposure_guards : typed_view_attempt (Σ := Σ) :=
  complete_view_attempt (certified_view_comparison wfΣ hInj hHeads hNorm hComparison).

Lemma exposure_guards_cover Γ t :
  neutral_guard_queries_total exposure_guards Γ t.
Proof. intros ci p c brs position d left right sorted. discriminate. Qed.

(** One certified head step to a term that is a type. Restricting the steps
    to types makes the relation well founded everywhere, which is what lets
    [Acc_intro_generator] supply a transparent prefix. *)
Definition sorted_head_step Γ (x y : term) : Prop :=
  inhabited (C.whred1 Σ Γ y x) /\ ∥ ∑ s, typing Σ Γ x (tSort s) ∥.

Lemma sorted_head_step_accessible Γ t :
  Acc (fun x y => inhabited (C.whred1 Σ Γ y x)) t -> Acc (sorted_head_step Γ) t.
Proof.
  induction 1 as [t _ ih]. constructor. intros u [step _]. exact (ih u step).
Qed.

Lemma sorted_head_step_well_founded Γ : well_founded (sorted_head_step Γ).
Proof.
  intro t. constructor. intros u [_ [[s typed]]].
  apply sorted_head_step_accessible.
  pose proof wfΣ as [w].
  exact (certified_weak_head_accessible_sq wfΣ hInj hHeads hNorm hComparison (sq typed)
    (sq (type_Sort Σ Γ s (typing_wf_local typed) (typing_wf_sort w typed)))
    (super_sort_not_sprop s)).
Qed.

(** Retype along the conversion accumulated so far, at any sort of [A]. *)
Lemma exposed_conversion (w : wf Σ) {Γ A t T}
    (converted : cumulSpec0 typing Σ Γ Conv A t T) s
    (hA : typing Σ Γ A (tSort s)) :
  typing Σ Γ t (tSort s) * cumulSpec0 typing Σ Γ Conv A t (tSort s).
Proof.
  pose proof (retargeted := conv_retarget (wfΣ := w) converted hA).
  exact ((cumul_typing w Γ Conv A t (tSort s) retargeted).2, retargeted).
Qed.

Lemma exposed_step_sorted {Γ A t T}
    (sortedA : ∥ ∑ s, typing Σ Γ A (tSort s) ∥)
    (converted : ∥ cumulSpec0 typing Σ Γ Conv A t T ∥) :
  ∥ ∑ s, typing Σ Γ t (tSort s) ∥.
Proof.
  pose proof wfΣ as [w].
  destruct sortedA as [[s hA]]. destruct converted as [conv].
  exact (sq (existT _ s (exposed_conversion w conv s hA).1)).
Qed.

Lemma exposed_trans {Γ A t u T}
    (converted : ∥ cumulSpec0 typing Σ Γ Conv A t T ∥)
    (typed : ∥ typing Σ Γ t T ∥)
    (stepped : ∥ typing Σ Γ u T * cumulSpec0 typing Σ Γ Conv t u T ∥) :
  ∥ cumulSpec0 typing Σ Γ Conv A u T ∥.
Proof.
  pose proof wfΣ as [w].
  destruct converted as [c1]. destruct typed as [ht]. destruct stepped as [[_ c2]].
  apply sq. eapply cumul_Trans; [exact (typing_closed_context (wfΣ := w) ht)|exact c1|exact c2].
Qed.

(** The guarded step stops only at a weak-head normal form: it makes progress
    on every term that has a certified step, and its guard queries are all
    answered. *)
Lemma exposure_stop_whnf {Γ A t T}
    (sortedA : ∥ ∑ s, typing Σ Γ A (tSort s) ∥)
    (typed : ∥ typing Σ Γ t T ∥) (converted : ∥ cumulSpec0 typing Σ Γ Conv A t T ∥)
    (failed : guarded_head_step_using wfΣ hInj hHeads hNorm hComparison exposure_guards Γ t T typed = None) :
  ∥ exposed_head Σ Γ A t ∥.
Proof.
  pose proof wfΣ as [w].
  pose proof sortedA as [[s hA]]. pose proof converted as [conv].
  pose proof (exposed_conversion w conv s hA) as [ht _].
  assert (stuck : forall v, C.whred1 Σ Γ t v -> False).
  { intros v step.
    exact (guarded_head_step_progress wfΣ hInj hHeads hNorm hComparison exposure_guards Γ t T typed v step
      (exposure_guards_cover Γ t) failed). }
  destruct (certified_head_no_step_whnf hNorm Γ t (tSort s) (Sort.super s)
    (sq ht) (sq (type_Sort Σ Γ s (typing_wf_local ht) (typing_wf_sort w ht)))
    (super_sort_not_sprop s) stuck) as [normal].
  exact (sq ((fun s' hA' => exposed_conversion w conv s' hA'), normal)).
Qed.

Fixpoint exposure_loop Γ A T (sortedA : ∥ ∑ s, typing Σ Γ A (tSort s) ∥) t
    (accessible : Acc (sorted_head_step Γ) t)
    (typed : ∥ typing Σ Γ t T ∥) (converted : ∥ cumulSpec0 typing Σ Γ Conv A t T ∥)
    {struct accessible} : { u : term & ∥ exposed_head Σ Γ A u ∥ }.
Proof.
  destruct (guarded_head_step_using wfΣ hInj hHeads hNorm hComparison exposure_guards Γ t T typed)
    as [[u [step stepped]]|] eqn:outcome.
  - pose proof (exposed_trans converted typed stepped) as converted'.
    refine (exposure_loop Γ A T sortedA u (Acc_inv accessible _) (map_squash fst stepped) converted').
    split.
    + destruct step as [step]. exact (inhabits step).
    + exact (exposed_step_sorted sortedA converted').
  - exact (existT _ t (exposure_stop_whnf sortedA typed converted outcome)).
Defined.

(** Expose the weak-head form of a type [A], given any type [T] of [A] as data
    to type the head steps; recovery supplies the principal type. *)
Definition certified_head_exposure Γ A T (typed : ∥ typing Σ Γ A T ∥)
    (sortedA : ∥ ∑ s, typing Σ Γ A (tSort s) ∥) : { u : term & ∥ exposed_head Σ Γ A u ∥ }.
Proof.
  refine (exposure_loop Γ A T sortedA A
    (Acc_intro_generator 1000 (sorted_head_step_well_founded Γ) A) typed _).
  pose proof wfΣ as [w]. destruct typed as [ht].
  exact (sq (cumul_Refl typing Σ Γ Conv A T ht)).
Defined.
End Exposure.
