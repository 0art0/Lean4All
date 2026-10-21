(* Distributed under the terms of the MIT license. *)
(** Occurrence conditions for substitution, expressed as variable support. *)
From MetaRocq.Utils Require Import utils MRPred.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst
  PCUICClosed PCUICOnFreeVars.
From MetaRocq.SafeChecker Require Import PCUICPositivityAnnotations PCUICPositivityPreservation.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

Definition substitution_occurrence_mask kn (σ : list term) k n :=
  if k <=? n then
    match nth_error σ (n - k) with Some b => no_ind_occ kn b | None => true end
  else true.

Lemma substitution_occurrence_mask_shift kn σ k j :
  substitution_occurrence_mask kn σ (j + k) ≐1
    shiftnP j (substitution_occurrence_mask kn σ k).
Proof.
  intros n. unfold substitution_occurrence_mask, shiftnP.
  destruct (Nat.ltb_spec n j) as [below|above]; cbn.
  - assert (inactive : (j + k <=? n) = false) by (apply Nat.leb_gt; lia).
    now rw inactive.
  - destruct (Nat.leb_spec0 k (n - j)) as [inside|outside].
    + assert (active : (j + k <=? n) = true) by (apply Nat.leb_le; lia).
      rw active. replace (n - (j + k)) with ((n - j) - k) by lia. reflexivity.
    + assert (inactive : (j + k <=? n) = false) by (apply Nat.leb_gt; lia).
      now rw inactive.
Qed.

Lemma erased_context_support (P : nat -> nat -> bool) Γ k :
  test_context_k (fun n => on_free_vars (P n)) k (erased_context Γ).
Proof.
  induction Γ as [|d Γ ih]; [reflexivity|].
  cbn [erased_context List.map test_context_k]. apply/andP; split; [exact ih|reflexivity].
Qed.

Theorem substitution_absence_support kn σ t k :
  no_ind_occ kn (subst σ k t) ->
  on_free_vars (substitution_occurrence_mask kn σ k) (annotation_skeleton t).
Proof.
  induction t in k |- * using term_forall_list_ind; intros source; cbn in *;
    autorewrite with map in *;
    unfold test_def, map_def_su, test_predicate_k, test_branch_k in *;
    cbn in *; rw ?erased_context_support;
    autorewrite with map in *; cbn in *;
    try setoid_rewrite <- substitution_occurrence_mask_shift;
    repeat (rtoProp; cbn in *; solve_all); try easy.
  1: { unfold substitution_occurrence_mask. destruct (k <=? n); [|reflexivity].
    destruct (nth_error σ (n - k)) as [b|]; [|reflexivity].
    unfold lift0 in source. now rw no_ind_occ_lift in source. }
  all: try apply erased_context_support.
  all: unfold erased_context; rw length_map; eauto.
Qed.

Theorem support_substitution_absence kn σ t k
    (source : no_ind_occ kn t)
    (variables : on_free_vars (substitution_occurrence_mask kn σ k) (annotation_skeleton t)) :
  no_ind_occ kn (subst σ k t).
Proof.
  induction t in k, source, variables |- * using term_forall_list_ind; cbn in *;
    autorewrite with map in *;
    unfold test_def, map_def_su, test_predicate_k, test_branch_k in *;
    cbn in *; autorewrite with map in *;
    try setoid_rewrite <- substitution_occurrence_mask_shift in variables;
    repeat (rtoProp; cbn in *; solve_all); try easy.
  1: { unfold substitution_occurrence_mask in variables.
    destruct (k <=? n); [|reflexivity].
    destruct (nth_error σ (n - k)) as [b|]; [|reflexivity].
    unfold lift0. now rw no_ind_occ_lift. }
  all: unfold erased_context in *; autorewrite with len in *; eauto.
Qed.

Lemma substitution_masks_equivalent kn σ τ
    (values : All2 (fun b b' => no_ind_occ kn b = no_ind_occ kn b') σ τ) k :
  substitution_occurrence_mask kn σ k ≐1 substitution_occurrence_mask kn τ k.
Proof.
  intros n. unfold substitution_occurrence_mask. destruct (k <=? n); [|reflexivity].
  destruct (nth_error σ (n - k)) as [b|] eqn:source.
  - destruct (All2_nth_error_Some _ _ values source) as [b' [target occurrence]].
    now rw target occurrence.
  - assert (target : nth_error τ (n - k) = None).
    { apply nth_error_None. apply nth_error_None in source. now rw -(All2_length values). }
    now rw target.
Qed.

(** Absence transport only needs the forward implication on substituted
    values; a recovered value may lose an occurrence of the block. *)
Lemma substitution_masks_preserve_absence kn σ τ
    (values : All2 (fun b b' => no_ind_occ kn b -> no_ind_occ kn b') σ τ) k :
  forall n, substitution_occurrence_mask kn σ k n ->
    substitution_occurrence_mask kn τ k n.
Proof.
  intros n absent. unfold substitution_occurrence_mask in *.
  destruct (k <=? n); [|reflexivity].
  destruct (nth_error σ (n - k)) as [b|] eqn:source.
  - destruct (All2_nth_error_Some _ _ values source) as [b' [target occurrence]].
    rw target. exact (occurrence absent).
  - assert (target : nth_error τ (n - k) = None).
    { apply nth_error_None. apply nth_error_None in source. now rw -(All2_length values). }
    now rw target.
Qed.
