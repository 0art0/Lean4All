(* Distributed under the terms of the MIT license. *)
(** Positivity when substituted local values may contain the recursive block. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst
  PCUICClosed PCUICTyping.
From MetaRocq.SafeChecker Require Import PCUICPositivityPreservation PCUICPositivitySubstitution PCUICPositivityAnnotations.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Derive Signature for positive_cstr_arg.

Lemma no_ind_occ_change_substitution kn σ τ
    (values : All2 (fun b b' => no_ind_occ kn b = no_ind_occ kn b') σ τ) t k :
  no_ind_occ kn (subst σ k t) = no_ind_occ kn (subst τ k t).
Proof.
  induction t in k |- * using term_forall_list_ind; cbn in *;
    autorewrite with map; unfold test_predicate, test_branch, test_def, map_def in *;
    cbn in *; solve_all; try easy.
  1: {
    destruct (Nat.leb k n); [|reflexivity].
    destruct (nth_error σ (n - k)) as [b|] eqn:source.
    - destruct (All2_nth_error_Some _ _ values source) as [b' [target same]].
      rw target. unfold lift0. rw !no_ind_occ_lift. exact same.
    - assert (target : nth_error τ (n - k) = None).
      { apply nth_error_None. apply nth_error_None in source. now rw -(All2_length values). }
      now rw target.
  }
  all: repeat progress (f_equal; solve_all).
Qed.

(** Compatibility is a relation on replacement values, rather than a ban on
    recursive occurrences. Lifting accounts for binders crossed by substitution.
    Closure is supplied by typing of the reconstructed term. *)
Definition positive_value_replacement kn md i (b b' : term) : Type :=
  (no_ind_occ kn b = no_ind_occ kn b') *
  ((forall k Γ Γ', closedn #|Γ'| (lift0 k b') ->
      positive_cstr_arg kn md Γ (lift0 k b) ->
      positive_cstr_arg kn md Γ' (lift0 k b')) *
   (forall k Γ Γ', closedn #|Γ'| (lift0 k b') ->
      positive_cstr kn md i Γ (lift0 k b) ->
      positive_cstr kn md i Γ' (lift0 k b'))).

(** Nonrecursive values can change freely: the reconstructed value is a
    positive argument, and an absent source cannot be a constructor conclusion. *)
Lemma nonrecursive_value_replacement kn md i b b'
    (source_absent : no_ind_occ kn b) (target_absent : no_ind_occ kn b') :
  positive_value_replacement kn md i b b'.
Proof.
  split; [now rw source_absent target_absent|]. split.
  - intros k Γ Γ' closed positive. apply pos_arg_closed.
    unfold no_block_occ. apply/andP; split; [exact closed|].
    unfold lift0. now rw no_ind_occ_lift.
  - intros k Γ Γ' closed positive.
    pose proof (occurs := positive_constructor_occurs kn md i Γ _ positive).
    unfold lift0 in occurs. rw no_ind_occ_lift source_absent in occurs. discriminate occurs.
Qed.

Lemma replacement_occurrences kn md i σ τ
    (values : All2 (positive_value_replacement kn md i) σ τ) :
  All2 (fun b b' => no_ind_occ kn b = no_ind_occ kn b') σ τ.
Proof. eapply All2_impl; [exact values|]. intros b b' replacement. exact replacement.1. Qed.

Section Replacement.
Context (kn : kername) (md : mutual_inductive_body) (i : nat) (σ τ : list term)
  (values : All2 (positive_value_replacement kn md i) σ τ).
Let occurrences := replacement_occurrences kn md i σ τ values.

Lemma changed_substitution_block_absence Γ Γ' t k
    (source : no_block_occ kn Γ (subst σ k t))
    (closed : closedn #|Γ'| (subst τ k t)) :
  no_block_occ kn Γ' (subst τ k t).
Proof.
  unfold no_block_occ in *. move/andP: source=> [_ absent].
  apply/andP; split; [exact closed|].
  now rw -(no_ind_occ_change_substitution kn σ τ occurrences t k).
Qed.

Theorem positive_argument_replace_values Γ u (positive : positive_cstr_arg kn md Γ u) :
  forall t k Γ', u = subst σ k t -> closedn #|Γ'| (subst τ k t) ->
    positive_cstr_arg kn md Γ' (subst τ k t).
Proof.
  induction positive; intros t k Γ' same closed.
  - apply pos_arg_closed. eapply changed_substitution_block_absence; [|exact closed].
    now rw -same.
  - destruct t; cbn [subst] in same, closed |- *; try discriminate same.
    + destruct (Nat.leb k n); [|discriminate same].
      destruct (nth_error σ (n - k)) as [selected|] eqn:source; [|discriminate same].
      destruct (All2_nth_error_Some _ _ values source) as [b' [target replacement]].
      rw target in closed |- *. apply (replacement.2.1 k Γ Γ' closed).
      rw -same. now apply pos_arg_concl with (idecl := idecl).
    + injection same as heads instances arguments. subst ind0 ui.
      apply pos_arg_concl with (idecl := idecl).
      * rw length_map. rw arguments length_map in e. exact e.
      * apply All_map. apply forallb_All in closed. apply All_map_inv in closed.
        rw arguments in a. apply All_map_inv in a.
        eapply All_impl; [exact (All_prod _ _ _ _ closed a)|].
        intros arg [arg_closed arg_absent].
        exact (changed_substitution_block_absence Γ Γ' arg k arg_absent arg_closed).
      * exact m.
  - destruct t; cbn [subst] in same, closed |- *; try discriminate same.
    + destruct (Nat.leb k n); [|discriminate same].
      destruct (nth_error σ (n - k)) as [selected|] eqn:source; [|discriminate same].
      destruct (All2_nth_error_Some _ _ values source) as [b' [target replacement]].
      rw target in closed |- *. apply (replacement.2.1 k Γ Γ' closed).
      rw -same. now apply pos_arg_let.
    + injection same as names sorts value_eq type_eq body_eq cache_eq.
      subst na s b ty ty' T. apply pos_arg_let.
      pose proof (closed_let := closed).
      cbn [closedn] in closed_let.
      move/andP: closed_let=> [/andP [/andP [value_closed _] body_closed] _].
      assert (substituted_closed : closedn #|Γ'|
        (subst0 [subst τ k t1] (subst τ (S k) t3))).
      { apply closedn_subst0.
        - cbn. now rw value_closed.
        - cbn. now rw Nat.add_1_r. }
      pose proof (rebuilt := IHpositive (subst0 [t1] t3) k Γ'
        ltac:(rw distr_subst; cbn; reflexivity)
        ltac:(rw distr_subst; cbn; exact substituted_closed)).
      rw distr_subst in rebuilt. cbn in rebuilt. exact rebuilt.
  - destruct t; cbn [subst] in same, closed |- *; try discriminate same.
    + destruct (Nat.leb k n); [|discriminate same].
      destruct (nth_error σ (n - k)) as [selected|] eqn:source; [|discriminate same].
      destruct (All2_nth_error_Some _ _ values source) as [b' [target replacement]].
      rw target in closed |- *. apply (replacement.2.1 k Γ Γ' closed).
      rw -same. now apply pos_arg_ass.
    + injection same as names sortsA sortsB domain_eq body_eq.
      subst na0 sA0 sB0 ty ty'.
      cbn [closedn] in closed. move/andP: closed=> [domain_closed body_closed].
      apply pos_arg_ass.
      * exact (changed_substitution_block_absence Γ Γ' t1 k i0 domain_closed).
      * exact (IHpositive t2 (S k) (Γ' ,, vass na sA (subst τ k t1)) eq_refl body_closed).
Qed.
Theorem positive_constructor_replace_values Γ u (positive : positive_cstr kn md i Γ u) :
  forall t k Γ', u = subst σ k t -> closedn #|Γ'| (subst τ k t) ->
    positive_cstr kn md i Γ' (subst τ k t).
Proof.
  induction positive; intros t k Γ' same closed.
  - destruct t; cbn [subst] in same, closed |- *; try discriminate same.
    + destruct (Nat.leb k n); [|discriminate same].
      destruct (nth_error σ (n - k)) as [selected|] eqn:source; [|discriminate same].
      destruct (All2_nth_error_Some _ _ values source) as [b' [target replacement]].
      rw target in closed |- *. apply (replacement.2.2 k Γ Γ' closed).
      rw -same. now apply pos_concl.
    + injection same as heads instances arguments. subst ind ui.
      apply pos_concl. apply All_map.
      apply forallb_All in closed. apply All_map_inv in closed.
      rw arguments in a. apply All_map_inv in a.
      eapply All_impl; [exact (All_prod _ _ _ _ closed a)|].
      intros arg [arg_closed arg_absent].
      exact (changed_substitution_block_absence Γ Γ' arg k arg_absent arg_closed).
  - destruct t; cbn [subst] in same, closed |- *; try discriminate same.
    + destruct (Nat.leb k n); [|discriminate same].
      destruct (nth_error σ (n - k)) as [selected|] eqn:source; [|discriminate same].
      destruct (All2_nth_error_Some _ _ values source) as [b' [target replacement]].
      rw target in closed |- *. apply (replacement.2.2 k Γ Γ' closed).
      rw -same. now apply pos_let.
    + injection same as names sorts value_eq type_eq body_eq cache_eq.
      subst na s b ty ty' T. apply pos_let.
      pose proof (closed_let := closed). cbn [closedn] in closed_let.
      move/andP: closed_let=> [/andP [/andP [value_closed _] body_closed] _].
      assert (substituted_closed : closedn #|Γ'|
        (subst0 [subst τ k t1] (subst τ (S k) t3))).
      { apply closedn_subst0.
        - cbn. now rw value_closed.
        - cbn. now rw Nat.add_1_r. }
      pose proof (rebuilt := IHpositive (subst0 [t1] t3) k Γ'
        ltac:(rw distr_subst; cbn; reflexivity)
        ltac:(rw distr_subst; cbn; exact substituted_closed)).
      rw distr_subst in rebuilt. cbn in rebuilt. exact rebuilt.
  - destruct t; cbn [subst] in same, closed |- *; try discriminate same.
    + destruct (Nat.leb k n); [|discriminate same].
      destruct (nth_error σ (n - k)) as [selected|] eqn:source; [|discriminate same].
      destruct (All2_nth_error_Some _ _ values source) as [b' [target replacement]].
      rw target in closed |- *. apply (replacement.2.2 k Γ Γ' closed).
      rw -same. now apply pos_ass.
    + injection same as names sortsA sortsB domain_eq body_eq.
      subst na0 sA0 sB0 ty ty'.
      cbn [closedn] in closed. move/andP: closed=> [domain_closed body_closed].
      apply pos_ass.
      * exact (positive_argument_replace_values _ _ p t1 k Γ' eq_refl domain_closed).
      * exact (IHpositive t2 (S k) (Γ' ,, vass na sA (subst τ k t1)) eq_refl body_closed).
Qed.
End Replacement.

Lemma lifted_arguments_absent kn Γ k args
    (absent : forallb (no_ind_occ kn) args)
    (closed : forallb (closedn #|Γ|) (map (lift0 k) args)) :
  All (no_block_occ kn Γ) (map (lift0 k) args).
Proof.
  assert (lifted_absent : forallb (no_ind_occ kn) (map (lift0 k) args)).
  { rw forallb_map. eapply forallb_impl; [|exact absent].
    intros arg member occurrence. unfold lift0. now rw no_ind_occ_lift. }
  apply forallb_All in closed. apply forallb_All in lifted_absent.
  eapply All_impl; [exact (All_prod _ _ _ _ closed lifted_absent)|].
  intros arg [arg_closed arg_absent]. unfold no_block_occ. apply/andP; now split.
Qed.

(** Saturated recursive values may acquire different nonrecursive arguments,
    including eta expansions. Equal annotation skeletons are unnecessary. *)
Theorem saturated_value_replacement kn md i ind args args'
    (source_absent : forallb (no_ind_occ kn) args)
    (target_absent : forallb (no_ind_occ kn) args')
    (count : #|args| = #|args'|) :
  positive_value_replacement kn md i
    (tInd ind (abstract_ind_instance md) args)
    (tInd ind (abstract_ind_instance md) args').
Proof.
  split; [cbn; now rw source_absent target_absent|]. split.
  - intros k Γ Γ' closed positive.
    assert (same_occurrence : no_ind_occ kn
        (lift0 k (tInd ind (abstract_ind_instance md) args)) =
      no_ind_occ kn (lift0 k (tInd ind (abstract_ind_instance md) args'))).
    { change (no_ind_occ kn (lift k 0 (tInd ind (abstract_ind_instance md) args)) =
        no_ind_occ kn (lift k 0 (tInd ind (abstract_ind_instance md) args'))).
      rw !no_ind_occ_lift. cbn. now rw source_absent target_absent. }
    cbn [lift0 lift] in positive, closed |- *.
    pose proof (arguments := lifted_arguments_absent kn Γ' k args' target_absent closed).
    depelim positive.
    + apply pos_arg_closed. unfold no_block_occ in *.
      move/andP: i0=> [_ source_occurrence]. apply/andP; split; [exact closed|].
      rw -same_occurrence. exact source_occurrence.
    + apply pos_arg_concl with (idecl := idecl).
      * rw length_map. rw length_map in e. now rw -count.
      * exact arguments.
      * exact m.
  - intros k Γ Γ' closed positive.
    cbn [lift0 lift] in positive, closed |- *.
    pose proof (arguments := lifted_arguments_absent kn Γ' k args' target_absent closed).
    depelim positive. now apply pos_concl.
Qed.

(** Rebuilding the open body may change erased annotations independently of
    rebuilding the recursive values. The substitution relation handles values;
    annotation transport handles the body after substitution. *)
Theorem positive_constructor_replace_annotated_body kn md i σ τ Γ Γ' body body'
    (values : All2 (positive_value_replacement kn md i) σ τ)
    (lengths : #|Γ| = #|Γ'|)
    (source_closed : closedn (#|Γ| + #|σ|) body)
    (values_closed : forallb (closedn #|Γ'|) τ)
    (same : same_computational_annotations body body')
    (closed : closedn #|Γ'| (subst0 τ body'))
    (positive : positive_cstr kn md i Γ (subst0 σ body)) :
  positive_cstr kn md i Γ' (subst0 τ body').
Proof.
  assert (original_body_closed : closedn #|Γ'| (subst0 τ body)).
  { apply closedn_subst0; [exact values_closed|].
    now rw -lengths -(All2_length values). }
  pose proof (replaced := positive_constructor_replace_values kn md i σ τ values
    Γ _ positive body 0 Γ' eq_refl original_body_closed).
  eapply positive_constructor_annotation_transport; [exact replaced| |exact closed].
  exact (same_annotations_subst τ τ 0 body body' eq_refl same).
Qed.

Theorem positive_argument_replace_annotated_body kn md i σ τ Γ Γ' body body'
    (values : All2 (positive_value_replacement kn md i) σ τ)
    (lengths : #|Γ| = #|Γ'|)
    (source_closed : closedn (#|Γ| + #|σ|) body)
    (values_closed : forallb (closedn #|Γ'|) τ)
    (same : same_computational_annotations body body')
    (closed : closedn #|Γ'| (subst0 τ body'))
    (positive : positive_cstr_arg kn md Γ (subst0 σ body)) :
  positive_cstr_arg kn md Γ' (subst0 τ body').
Proof.
  assert (original_body_closed : closedn #|Γ'| (subst0 τ body)).
  { apply closedn_subst0; [exact values_closed|].
    now rw -lengths -(All2_length values). }
  pose proof (replaced := positive_argument_replace_values kn md i σ τ values
    Γ _ positive body 0 Γ' eq_refl original_body_closed).
  eapply positive_argument_annotation_transport; [exact replaced| |exact closed].
  exact (same_annotations_subst τ τ 0 body body' eq_refl same).
Qed.
