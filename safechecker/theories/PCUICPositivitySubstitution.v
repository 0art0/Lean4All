(* Distributed under the terms of the MIT license. *)
(** Positivity through substitution of nonrecursive local values. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICClosed PCUICTyping.
From MetaRocq.SafeChecker Require Import PCUICPositivityPreservation PCUICFreshAbsence.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** Reflection only needs closure of the original argument: any occurrences
    introduced by substitution cannot invalidate positivity of that argument. *)
Lemma positive_argument_substitution_reflect kn md Γ u
    (positive : positive_cstr_arg kn md Γ u) :
  forall Δ σ k t, closedn #|Δ| t -> #|Δ| = (#|Γ| + #|σ|)%nat ->
    u = subst σ k t -> positive_cstr_arg kn md Δ t.
Proof.
  induction positive; intros Δ σ k t source_closed lengths same.
  - subst ty. apply pos_arg_closed. unfold no_block_occ in *.
    move/andP: i=> [_ absent]. apply/andP; split; [exact source_closed|].
    eapply no_ind_occ_subst_reflect; exact absent.
  - destruct t; cbn [subst] in same; try discriminate.
    + apply pos_arg_closed. unfold no_block_occ. cbn in source_closed |- *. now rw source_closed.
    + injection same as heads instances args_equal.
      subst ind0 ui. apply pos_arg_concl with (idecl := idecl).
      * rw args_equal length_map in e. exact e.
      * pose proof (closed_args := source_closed). cbn [closedn] in closed_args.
        rw args_equal in a. apply All_map_inv in a.
        apply forallb_All in closed_args.
        eapply All_impl; [exact (All_prod _ _ _ _ closed_args a)|].
        intros x [cx positive_x]. unfold no_block_occ in *.
        move/andP: positive_x=> [_ absent]. apply/andP; split; [exact cx|].
        eapply no_ind_occ_subst_reflect; exact absent.
      * exact m.
  - destruct t; cbn [subst] in same; try discriminate.
    + apply pos_arg_closed. unfold no_block_occ. cbn in source_closed |- *. now rw source_closed.
    + injection same as names sorts values types bodies caches.
      subst na s b ty ty' T.
      apply pos_arg_let. apply IHpositive with (σ := σ) (k := k).
      * cbn [closedn] in source_closed.
        move/andP: source_closed=> [/andP [/andP [value_closed _] body_closed] _].
        apply closedn_subst0; [cbn; now rw value_closed|cbn; now rw Nat.add_1_r].
      * exact lengths.
      * rw distr_subst. cbn. reflexivity.
  - destruct t; cbn [subst] in same; try discriminate.
    + apply pos_arg_closed. unfold no_block_occ. cbn in source_closed |- *. now rw source_closed.
    + injection same as names sortsA sortsB types bodies.
      subst na0 sA0 sB0 ty ty'.
      cbn [closedn] in source_closed. move/andP: source_closed=> [domain_closed body_closed].
      apply pos_arg_ass.
      * unfold no_block_occ in *. move/andP: i=> [_ absent].
        apply/andP; split; [exact domain_closed|].
        eapply no_ind_occ_subst_reflect; exact absent.
      * apply IHpositive with (σ := σ) (k := S k); [exact body_closed|cbn; lia|reflexivity].
Qed.

Lemma positive_constructor_occurs kn md i Γ t
    (positive : positive_cstr kn md i Γ t) :
  no_ind_occ kn t = false.
Proof.
  induction positive.
  - cbn. rw eqb_refl. reflexivity.
  - destruct (no_ind_occ kn (tLetIn na s b ty ty' T)) eqn:absent; [|reflexivity].
    cbn in absent. move/andP: absent=> [/andP [value _] body].
    assert (substituted : no_ind_occ kn (subst0 [b] ty')).
    { apply no_ind_occ_subst; [cbn; now rw value|exact body]. }
    now rw IHpositive in substituted.
  - cbn. now rw IHpositive Bool.andb_false_r.
Qed.

Lemma positive_constructor_substitution_reflect kn md i Γ u
    (positive : positive_cstr kn md i Γ u) :
  forall Δ σ k t, closedn #|Δ| t -> #|Δ| = (#|Γ| + #|σ|)%nat ->
    forallb (no_ind_occ kn) σ -> u = subst σ k t ->
    positive_cstr kn md i Δ t.
Proof.
  pose proof (positive_constructor_occurs _ _ _ _ _ positive) as occurs.
  induction positive; intros Δ σ k t source_closed lengths values_absent same.
  - destruct t; cbn [subst] in same; try discriminate.
    + exfalso. assert (absent : no_ind_occ kn (subst σ k (tRel n))).
      { apply no_ind_occ_subst; [exact values_absent|reflexivity]. }
      cbn [subst] in absent. rw -same in absent. now rw occurs in absent.
    + injection same as heads instances args_equal.
      subst ind ui. apply pos_concl.
      pose proof (closed_args := source_closed). cbn [closedn] in closed_args.
      rw args_equal in a. apply All_map_inv in a. apply forallb_All in closed_args.
      eapply All_impl; [exact (All_prod _ _ _ _ closed_args a)|].
      intros x [cx positive_x]. unfold no_block_occ in *.
      move/andP: positive_x=> [_ absent]. apply/andP; split; [exact cx|].
      eapply no_ind_occ_subst_reflect; exact absent.
  - destruct t; cbn [subst] in same; try discriminate.
    + exfalso. assert (absent : no_ind_occ kn (subst σ k (tRel n))).
      { apply no_ind_occ_subst; [exact values_absent|reflexivity]. }
      cbn [subst] in absent. rw -same in absent. now rw occurs in absent.
    + injection same as names sorts values types bodies caches.
      subst na s b ty ty' T.
      apply pos_let. apply IHpositive with (σ := σ) (k := k).
      * exact (positive_constructor_occurs _ _ _ _ _ positive).
      * cbn [closedn] in source_closed.
        move/andP: source_closed=> [/andP [/andP [value_closed _] body_closed] _].
        apply closedn_subst0; [cbn; now rw value_closed|cbn; now rw Nat.add_1_r].
      * exact lengths.
      * exact values_absent.
      * rw distr_subst. cbn. reflexivity.
  - destruct t; cbn [subst] in same; try discriminate.
    + exfalso. assert (absent : no_ind_occ kn (subst σ k (tRel n))).
      { apply no_ind_occ_subst; [exact values_absent|reflexivity]. }
      cbn [subst] in absent. rw -same in absent. now rw occurs in absent.
    + injection same as names sortsA sortsB types bodies.
      subst na0 sA0 sB0 ty ty'.
      cbn [closedn] in source_closed. move/andP: source_closed=> [domain_closed body_closed].
      apply pos_ass.
      * apply (positive_argument_substitution_reflect _ _ _ _ p Δ σ k t1); assumption || reflexivity.
      * apply IHpositive with (σ := σ) (k := S k); [exact (positive_constructor_occurs _ _ _ _ _ positive)|exact body_closed|cbn; lia|exact values_absent|reflexivity].
Qed.

Lemma no_block_occ_substitution_at kn Δ Γ σ k n t
    (source_length : #|Δ| = (n + k + #|σ|)%nat)
    (target_length : #|Γ| = (n + k)%nat)
    (values : forallb (fun v => closedn n v && no_ind_occ kn v) σ)
    (absent : no_block_occ kn Δ t) :
  no_block_occ kn Γ (subst σ k t).
Proof.
  unfold no_block_occ in *. move/andP: absent=> [closed absent].
  apply/andP; split.
  - rw target_length. apply closedn_subst.
    + eapply forallb_impl; [|exact values]. intros v member. now move/andP=> [cv _].
    + now rw -source_length.
  - apply no_ind_occ_subst; [|exact absent].
    eapply forallb_impl; [|exact values]. intros v member. now move/andP=> [_ av].
Qed.

Lemma positive_argument_substitution kn md Δ t
    (positive : positive_cstr_arg kn md Δ t) :
  forall Γ σ k n,
    #|Δ| = (n + k + #|σ|)%nat -> #|Γ| = (n + k)%nat ->
    forallb (fun v => closedn n v && no_ind_occ kn v) σ ->
    positive_cstr_arg kn md Γ (subst σ k t).
Proof.
  induction positive; intros Γ' σ k n source_length target_length values.
  - apply pos_arg_closed. eapply no_block_occ_substitution_at; eassumption.
  - cbn [subst]. apply pos_arg_concl with (idecl := idecl).
    + now rw length_map.
    + apply All_map. eapply All_impl; [exact a|].
      intros arg absent. eapply no_block_occ_substitution_at; eassumption.
    + exact m.
  - cbn [subst]. apply pos_arg_let.
    pose proof (IHpositive Γ' σ k n source_length target_length values) as substituted.
    rw distr_subst in substituted. cbn in substituted. exact substituted.
  - cbn [subst]. apply pos_arg_ass.
    + eapply no_block_occ_substitution_at; eassumption.
    + apply IHpositive with (n := n); [cbn; lia|cbn; lia|exact values].
Qed.

Lemma positive_constructor_substitution kn md i Δ t
    (positive : positive_cstr kn md i Δ t) :
  forall Γ σ k n,
    #|Δ| = (n + k + #|σ|)%nat -> #|Γ| = (n + k)%nat ->
    forallb (fun v => closedn n v && no_ind_occ kn v) σ ->
    positive_cstr kn md i Γ (subst σ k t).
Proof.
  induction positive; intros Γ' σ k n source_length target_length values.
  - cbn [subst]. apply pos_concl. apply All_map. eapply All_impl; [exact a|].
    intros arg absent. eapply no_block_occ_substitution_at; eassumption.
  - cbn [subst]. apply pos_let.
    pose proof (IHpositive Γ' σ k n source_length target_length values) as substituted.
    rw distr_subst in substituted. cbn in substituted. exact substituted.
  - cbn [subst]. apply pos_ass.
    + eapply positive_argument_substitution; eassumption.
    + apply IHpositive with (n := n); [cbn; lia|cbn; lia|exact values].
Qed.

(** Replacing nonrecursive values preserves positivity of the same open
    constructor telescope. The values may carry different annotations. *)
Theorem positive_constructor_change_substitution kn md i (Δ Γ : context) (t : term) (σ τ : list term)
    (source_closed : closedn #|Δ| t)
    (source_length : #|Δ| = (#|Γ| + #|σ|)%nat)
    (value_count : #|σ| = #|τ|)
    (source_values : forallb (no_ind_occ kn) σ)
    (target_values : forallb (no_block_occ kn Γ) τ)
    (positive : positive_cstr kn md i Γ (subst0 σ t)) :
  positive_cstr kn md i Γ (subst0 τ t).
Proof.
  pose proof (positive_constructor_substitution_reflect _ _ _ _ _ positive
    Δ σ 0 t source_closed source_length source_values eq_refl) as original.
  apply (positive_constructor_substitution _ _ _ _ _ original Γ τ 0 #|Γ|).
  - now rw Nat.add_0_r -value_count.
  - now rw Nat.add_0_r.
  - exact target_values.
Qed.

Theorem positive_argument_change_substitution kn md (Δ Γ : context) (t : term) (σ τ : list term)
    (source_closed : closedn #|Δ| t)
    (source_length : #|Δ| = (#|Γ| + #|σ|)%nat)
    (value_count : #|σ| = #|τ|)
    (target_values : forallb (no_block_occ kn Γ) τ)
    (positive : positive_cstr_arg kn md Γ (subst0 σ t)) :
  positive_cstr_arg kn md Γ (subst0 τ t).
Proof.
  pose proof (positive_argument_substitution_reflect _ _ _ _ positive
    Δ σ 0 t source_closed source_length eq_refl) as original.
  apply (positive_argument_substitution _ _ _ _ original Γ τ 0 #|Γ|).
  - now rw Nat.add_0_r -value_count.
  - now rw Nat.add_0_r.
  - exact target_values.
Qed.
