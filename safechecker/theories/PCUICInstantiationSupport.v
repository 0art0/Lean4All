(* Distributed under the terms of the MIT license. *)
(** Positivity and occurrence support for simultaneous instantiation. *)
From MetaRocq.Utils Require Import utils MRPred.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction
  PCUICLiftSubst PCUICClosed PCUICOnFreeVars PCUICSigmaCalculus PCUICTyping.
From MetaRocq.SafeChecker Require Import PCUICPositivityAnnotations
  PCUICPositivityPreservation PCUICSubstitutionSupport.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma inst_occurrence_mask_up kn σ k :
  (fun n => no_ind_occ kn (up k σ n)) ≐1
  shiftnP k (fun n => no_ind_occ kn (σ n)).
Proof.
  intros n. unfold up, shiftnP.
  destruct (Nat.ltb_spec n k) as [below|above].
  - assert (inactive : (k <=? n) = false) by (apply Nat.leb_gt; lia).
    now rw inactive.
  - assert (active : (k <=? n) = true) by (apply Nat.leb_le; lia).
    rw active. rw -(lift0_rename k (σ (n - k))).
    unfold lift0. now rw no_ind_occ_lift.
Qed.

Lemma no_ind_occ_inst_reflect kn t σ :
  no_ind_occ kn (inst σ t) -> no_ind_occ kn t.
Proof.
  induction t in σ |- * using term_forall_list_ind; cbn in *;
    unfold map_predicate_shift, map_branch_shift, test_def, map_def in *;
    cbn in *; autorewrite with map in *;
    repeat (rtoProp; cbn in *; solve_all); try easy.
Qed.

Lemma instantiation_absence_support kn t σ :
  no_ind_occ kn (inst σ t) ->
  on_free_vars (fun n => no_ind_occ kn (σ n)) (annotation_skeleton t).
Proof.
  induction t in σ |- * using term_forall_list_ind; intros source; cbn in *;
    unfold map_predicate_shift, map_branch_shift, test_def, map_def,
      test_predicate_k, test_branch_k in *;
    cbn in *; autorewrite with map in *; rw ?erased_context_support;
    try setoid_rewrite <- inst_occurrence_mask_up;
    repeat (rtoProp; cbn in *; solve_all); try easy.
  all: try apply erased_context_support.
  all: unfold erased_context; autorewrite with len in *; eauto.
Qed.

Lemma support_instantiation_absence kn t σ
    (source : no_ind_occ kn t)
    (variables : on_free_vars (fun n => no_ind_occ kn (σ n)) (annotation_skeleton t)) :
  no_ind_occ kn (inst σ t).
Proof.
  induction t in σ, source, variables |- * using term_forall_list_ind; cbn in *;
    unfold map_predicate_shift, map_branch_shift, test_def, map_def,
      test_predicate_k, test_branch_k in *;
    cbn in *; autorewrite with map in *;
    try setoid_rewrite <- inst_occurrence_mask_up in variables;
    repeat (rtoProp; cbn in *; solve_all); try easy.
  all: unfold erased_context in *; autorewrite with len in *; eauto.
Qed.
