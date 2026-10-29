(* Distributed under the terms of the MIT license. *)
(** Comparison for joinable weak-head reductions, including changes of
    assigned type. No restriction is imposed on the normal forms. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalSound PCUICNormalComplete PCUICNormalInjectivity
  PCUICNormalFormEquality.
From Stdlib Require Import ssreflect ssrbool.

Section AbstractPositivity.
#[local] Remove Hints pcuic_positivity_criterion : typeclass_instances.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Import TypingCertificates.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section ReductionComparison.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ).

Lemma whnf_whred_identity {Γ t u} :
  whnf Σ Γ t -> whred Σ Γ t u -> u = t.
Proof.
  intros normal reduced. unfold whred in reduced. depelim reduced.
  - reflexivity.
  - exfalso. exact (deep_whnf_nostep wfΣ hNorm hInj normal reduced1).
Qed.

Lemma whnf_joinable_identity {Γ t u} :
  whred_joinable (Σ := Σ) Γ t u ->
  whnf Σ Γ t -> whnf Σ Γ u -> t = u.
Proof.
  intros [v [left right]] normal normal'.
  exact (eq_trans (eq_sym (whnf_whred_identity normal left))
    (whnf_whred_identity normal' right)).
Qed.

Lemma whnf_joinable_reducts {Γ t u t' u'} :
  whred_joinable (Σ := Σ) Γ t u ->
  whred Σ Γ t t' -> whnf Σ Γ t' ->
  whred Σ Γ u u' -> whnf Σ Γ u' -> t' = u'.
Proof.
  intros joined left normal right normal'.
  exact (whnf_joinable_identity
    (whred_joinable_red_r wfΣ right (whred_joinable_red_l wfΣ left joined)) normal normal').
Qed.

Theorem deep_type_joinable_comparison {Γ A B n m s s'} :
  whred_joinable (Σ := Σ) Γ A B ->
  deep_type Σ Γ A n s -> deep_type Σ Γ B m s' ->
  normal_form_eqb Σ n m = true × normal_sort_eqb Σ s s' = true.
Proof.
  intros joined left right.
  destruct (deep_type_reduction_certificate Σ _ _ _ _ left)
    as [A0 [redLeft headLeft]].
  destruct (deep_type_reduction_certificate Σ _ _ _ _ right)
    as [B0 [redRight headRight]].
  unfold deep_red_type in redLeft, redRight. depelim redLeft. depelim redRight.
  assert (same : A0 = B0).
  { eapply whnf_joinable_reducts; [exact joined| | | |]; eassumption. }
  subst B0.
  exact (normal_derivation_determinism wfΣ hNorm hInj _ headLeft _ _ headRight).
Qed.

Theorem deep_normal_joinable_comparison {Γ t u A B n m nA mA s s'} :
  whred_joinable (Σ := Σ) Γ t u ->
  whred_joinable (Σ := Σ) Γ A B ->
  deep_normal Σ Γ t n A nA s -> deep_normal Σ Γ u m B mA s' ->
  normal_form_eqb Σ n m = true × normal_form_eqb Σ nA mA = true
    × normal_sort_eqb Σ s s' = true.
Proof.
  intros terms types left right.
  pose proof (deep_type_joinable_comparison types
    (deep_normal_boundary Σ _ _ _ _ _ _ left)
    (deep_normal_boundary Σ _ _ _ _ _ _ right)) as annotations.
  split; [|exact annotations].
  pose proof (normal_sort_eqb_spec Σ s s') as sortSpec.
  pose proof (compare_sort_is_prop Conv s s'
    (proj1 sortSpec annotations.2)) as proofSort.
  destruct (Sort.is_sprop s) eqn:proof.
  - rw (deep_normal_prop_form left proof)
      (deep_normal_prop_form right (eq_sym proofSort)).
    exact annotations.1.
  - destruct (deep_normal_reduction_certificate left proof)
      as [A0 [t0 [[redA redT] headT]]].
    destruct (deep_normal_reduction_certificate right (eq_sym proofSort))
      as [B0 [u0 [[redB redU] headU]]].
    unfold deep_red_type in redA, redB. depelim redA. depelim redB.
    assert (sameType : A0 = B0).
    { eapply whnf_joinable_reducts; [exact types| | | |]; eassumption. }
    subst B0.
    destruct (deep_red_term_parts redT) as [reduceT normalT].
    destruct (deep_red_term_parts redU) as [reduceU normalU].
    pose proof (whnf_joinable_reducts terms reduceT normalT reduceU normalU) as sameTerm.
    subst u0.
    exact ((normal_derivation_determinism wfΣ hNorm hInj _ headT).1 _ _ _ headU).1.
Qed.

Corollary deep_normal_whred_retype {Γ t A B n m nA mA s s'} :
  whred Σ Γ A B ->
  deep_normal Σ Γ t n A nA s -> deep_normal Σ Γ t m B mA s' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros reduced left right.
  assert (types : whred_joinable (Σ := Σ) Γ A B).
  { exists B. split; [exact reduced|apply dn_red_refl]. }
  exact (deep_normal_joinable_comparison whred_joinable_refl types left right).1.
Qed.
End ReductionComparison.

End AbstractPositivity.

Set Default Goal Selector "!".
