(* Distributed under the terms of the MIT license. *)
(** Uniqueness of normal forms, by induction on derivations.

    Two normalization derivations of the same judgment produce normal forms
    the comparator identifies, and the sorts they compute are equal modulo
    the ambient constraints. The proof is a single induction on one
    derivation, the other being inverted, and it is mutual with the absence
    of weak head steps from weak head normal forms: an irrelevant match is
    stuck exactly when the test on its two compared types fails, and the
    test is consistent across derivations because the normal forms of those
    types are unique. The type of a neutral is inferred, so two derivations
    agree on it up to weak head reduction; the same holds of the end of a
    spine.

    This is the artifact's [Det] (DecideConv/theories/Normal.v). It replaces
    the derivation of the test's consistency from constructor injectivity,
    and it is what the comparator's soundness and completeness rest on. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICUnivSubst PCUICCases PCUICCumulativitySpec PCUICTyping PCUICGlobalEnv
  PCUICNormal PCUICNormalReduction PCUICNormalFormEquality PCUICNormalSpine
  PCUICNormalSound PCUICNormalComplete.
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".

(** Two terms are JOINABLE when they weak head reduce to a common term. The
    inferred types of a neutral, and the ends of a spine, are unique up to
    this relation. *)
Definition whred_joinable {cf : checker_flags} Σ Γ (A B : term) : Type :=
  ∑ C, whred Σ Γ A C × whred Σ Γ B C.

Section Reduction.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma whred_refl {Γ t} : whred Σ Γ t t.
Proof using Type. apply dn_red_refl. Qed.

Lemma whred_trans {Γ t u v} : whred Σ Γ t u -> whred Σ Γ u v -> whred Σ Γ t v.
Proof using Type.
  unfold whred. intros h1 h2.
  remember (nj_red Γ t u) as j eqn:ej. revert t u ej h2.
  induction h1; intros tt uu ej h2; noconf ej.
  - exact h2.
  - eapply dn_red_step; [exact h1_1|exact (IHh1_2 _ _ eq_refl h2)].
Qed.

(** Two reductions from the same term are one a prefix of the other. Only
    determinism of steps is used. *)
Lemma whred_prefix {Γ t u v} :
  whred Σ Γ t u -> whred Σ Γ t v -> whred Σ Γ u v + whred Σ Γ v u.
Proof using wfΣ.
  unfold whred. intros h1.
  remember (nj_red Γ t u) as j eqn:ej. revert t u v ej.
  induction h1; intros tt uu vv ej h2; noconf ej.
  - left. exact h2.
  - depelim h2.
    + right. eapply dn_red_step; [exact h1_1|exact h1_2].
    + pose proof (deep_whred1_det h1_1 h2_1) as e. subst.
      exact (IHh1_2 _ _ _ eq_refl h2_2).
Qed.

Lemma whred_joinable_refl {Γ A} : whred_joinable Σ Γ A A.
Proof using Type. exists A. split; apply dn_red_refl. Qed.

Lemma whred_joinable_sym {Γ A B} : whred_joinable Σ Γ A B -> whred_joinable Σ Γ B A.
Proof using Type. intros [C [h1 h2]]. exists C. split; assumption. Qed.

(** Joinability is stable under reduction of either side. *)
Lemma whred_joinable_red_l {Γ A A' B} :
  whred Σ Γ A A' -> whred_joinable Σ Γ A B -> whred_joinable Σ Γ A' B.
Proof using wfΣ.
  intros r [C [h1 h2]].
  destruct (whred_prefix r h1) as [h|h].
  - exists C. split; assumption.
  - exists A'. split; [apply dn_red_refl|exact (whred_trans h2 h)].
Qed.

Lemma whred_joinable_red_r {Γ A B B'} :
  whred Σ Γ B B' -> whred_joinable Σ Γ A B -> whred_joinable Σ Γ A B'.
Proof using wfΣ.
  intros r h. apply whred_joinable_sym. apply (whred_joinable_red_l r).
  now apply whred_joinable_sym.
Qed.

(** Weak head normal shapes do not reduce. *)
Lemma whred_tProd {Γ na A B C} : whred Σ Γ (tProd na A B) C -> C = tProd na A B.
Proof using Type.
  unfold whred. intro h. depelim h; [reflexivity|]. exfalso. exact (deep_whred1_tProd h1).
Qed.

Lemma whred_tSort {Γ s C} : whred Σ Γ (tSort s) C -> C = tSort s.
Proof using Type.
  unfold whred. intro h. depelim h; [reflexivity|]. exfalso. exact (deep_whred1_tSort h1).
Qed.

Lemma whred_joinable_tProd {Γ na A B na' A' B'} :
  whred_joinable Σ Γ (tProd na A B) (tProd na' A' B') ->
  tProd na A B = tProd na' A' B'.
Proof using Type.
  intros [C [h1 h2]]. rw (whred_tProd h1) in h2. exact (whred_tProd h2).
Qed.

Lemma whred_joinable_tSort {Γ s s'} :
  whred_joinable Σ Γ (tSort s) (tSort s') -> s = s'.
Proof using Type.
  intros [C [h1 h2]]. rw (whred_tSort h1) in h2.
  pose proof (whred_tSort h2) as e. now noconf e.
Qed.

Lemma whred_joinable_ind {Γ i u args i' u' args'} :
  whred_joinable Σ Γ (mkApps (tInd i u) args) (mkApps (tInd i' u') args') ->
  mkApps (tInd i u) args = mkApps (tInd i' u') args'.
Proof using Type.
  intros [C [h1 h2]]. rw (deep_whred_ind h1) in h2. exact (deep_whred_ind h2).
Qed.

(** The end of a spine with no arguments is a reduct of its telescope. *)
Lemma spine_nil_red {Γ T ns T'} :
  normal_derivation Σ (nj_spine Γ T [] ns T') -> whred Σ Γ T T'.
Proof using Type.
  intro h. remember (nj_spine Γ T [] ns T') as j eqn:ej.
  revert T ns T' ej. induction h; intros T0 ns0 T0' ej; noconf ej.
  - apply dn_red_refl.
  - eapply dn_red_step; [apply dn_zeta|exact (IHh _ _ _ eq_refl)].
  - eapply dn_red_step; [exact h1|exact (IHh2 _ _ _ eq_refl)].
Qed.
End Reduction.

Section Sorts.
Context {cf : checker_flags} {Σ : global_env_ext}.

Lemma normal_sort_eqb_sort_of_product {s1 s1' s2 s2'} :
  normal_sort_eqb Σ s1 s1' = true -> normal_sort_eqb Σ s2 s2' = true ->
  normal_sort_eqb Σ (Sort.sort_of_product s1 s2) (Sort.sort_of_product s1' s2') = true.
Proof using Type.
  rw !normal_sort_eqb_spec. intros e1 e2.
  destruct s2, s2'; cbn in e2; try contradiction.
  - reflexivity.
  - cbn. change (eq_sort Σ (Sort.sup s1 (sType t)) (Sort.sup s1' (sType t0))).
    apply proper_sort_sup_eq_sort; [exact e1|exact e2].
Qed.

Lemma normal_sort_eqb_super {s s'} :
  normal_sort_eqb Σ s s' = true ->
  normal_sort_eqb Σ (Sort.super s) (Sort.super s') = true.
Proof using Type.
  rw !normal_sort_eqb_spec. intro e.
  destruct s, s'; cbn in e |- *; try contradiction; try reflexivity.
  unfold eq_universe in *. unfold_univ_rel. rw !val_succ. lia.
Qed.

Lemma normal_sort_eqb_prop_l {s} :
  normal_sort_eqb Σ sProp s = true -> s = sProp.
Proof using Type.
  rw normal_sort_eqb_spec. intro e. destruct s; cbn in e; [reflexivity|contradiction].
Qed.

Lemma normal_sort_eqb_prop_r {s} :
  normal_sort_eqb Σ s sProp = true -> s = sProp.
Proof using Type.
  rw normal_sort_eqb_spec. intro e. destruct s; cbn in e; [reflexivity|contradiction].
Qed.
End Sorts.

(** The property proved by induction. Weak head normal forms do not step
    and steps do not leave weak head normal forms (the two orientations are
    both needed, one for each side of the inversions); reductions to a weak
    head normal form are unique; and the normal forms and sorts of the
    remaining judgments are unique, up to joinability for the types the
    neutral and spine judgments infer. *)
Definition det_prop {cf : checker_flags} (Σ : global_env_ext) (j : normalization_judgment) : Type :=
  match j with
  | nj_step Γ t u => whnf Σ Γ t -> False
  | nj_whne Γ t | nj_whnf Γ t => forall v, whred1 Σ Γ t v -> False
  | nj_red Γ t u => forall v,
      (forall w, whred1 Σ Γ u w -> False) -> whred Σ Γ t v -> whnf Σ Γ v -> u = v
  | nj_red_type Γ A A' s => forall A'' s',
      normal_derivation Σ (nj_red_type Γ A A'' s') -> A' = A''
  | nj_red_term Γ t t' A s => forall t'' s',
      normal_derivation Σ (nj_red_term Γ t t'' A s') -> t' = t''
  | nj_type Γ A nA s => forall nA' s',
      normal_derivation Σ (nj_type Γ A nA' s') ->
      normal_form_eqb Σ nA nA' = true × normal_sort_eqb Σ s s' = true
  | nj_type_whnf Γ A nA s => forall nA' s',
      normal_derivation Σ (nj_type_whnf Γ A nA' s') ->
      normal_form_eqb Σ nA nA' = true × normal_sort_eqb Σ s s' = true
  | nj_normal Γ t n A nA s =>
      (forall n' nA' s', normal_derivation Σ (nj_normal Γ t n' A nA' s') ->
        normal_form_eqb Σ n n' = true × normal_form_eqb Σ nA nA' = true
        × normal_sort_eqb Σ s s' = true)
      × (forall nA' s', normal_derivation Σ (nj_type Γ A nA' s') ->
        normal_form_eqb Σ nA nA' = true × normal_sort_eqb Σ s s' = true)
  | nj_normal_whnf Γ t n A nA s =>
      (forall n' nA' s', normal_derivation Σ (nj_normal_whnf Γ t n' A nA' s') ->
        normal_form_eqb Σ n n' = true × normal_form_eqb Σ nA nA' = true
        × normal_sort_eqb Σ s s' = true)
      × (forall nA' s', normal_derivation Σ (nj_type_whnf Γ A nA' s') ->
        normal_form_eqb Σ nA nA' = true × normal_sort_eqb Σ s s' = true)
  | nj_neutral Γ t n A s => forall n' A' s',
      normal_derivation Σ (nj_neutral Γ t n' A' s') ->
      normal_form_eqb Σ n n' = true × whred_joinable Σ Γ A A'
  | nj_spine Γ T args ns T' => forall ns' T'',
      normal_derivation Σ (nj_spine Γ T args ns' T'') ->
      normal_form_eqb Σ ns ns' = true × whred_joinable Σ Γ T' T''
  | nj_context Γ Δ n => forall n',
      normal_derivation Σ (nj_context Γ Δ n') -> normal_form_eqb Σ n n' = true
  | nj_branches Γ ci mdecl idecl p k ctors brs n => forall n',
      normal_derivation Σ (nj_branches Γ ci mdecl idecl p k ctors brs n') ->
      normal_form_eqb Σ n n' = true
  | nj_mfix Γ Ξ defs n => forall n',
      normal_derivation Σ (nj_mfix Γ Ξ defs n') -> normal_form_eqb Σ n n' = true
  end.

Section Det.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma declared_inductive_uniq {i mdecl idecl mdecl' idecl'} :
  declared_inductive Σ i mdecl idecl -> declared_inductive Σ i mdecl' idecl' ->
  (mdecl = mdecl') × (idecl = idecl').
Proof using wfΣ.
  intros h h'.
  unshelve epose proof (g := declared_inductive_to_gen h); eauto.
  unshelve epose proof (g' := declared_inductive_to_gen h'); eauto.
  destruct (declared_inductive_inj g' g) as [e1 e2]. now split.
Qed.

Lemma declared_constructor_uniq {c mdecl idecl cdecl mdecl' idecl' cdecl'} :
  declared_constructor Σ c mdecl idecl cdecl ->
  declared_constructor Σ c mdecl' idecl' cdecl' ->
  (mdecl = mdecl') × (idecl = idecl') × (cdecl = cdecl').
Proof using wfΣ.
  intros h h'.
  unshelve epose proof (g := declared_constructor_to_gen h); eauto.
  unshelve epose proof (g' := declared_constructor_to_gen h'); eauto.
  destruct (declared_constructor_inj g' g) as [e1 [e2 e3]]. now repeat split.
Qed.

Lemma declared_projection_uniq {p mdecl idecl cdecl pdecl mdecl' idecl' cdecl' pdecl'} :
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  declared_projection Σ p mdecl' idecl' cdecl' pdecl' ->
  (mdecl = mdecl') × (idecl = idecl') × (cdecl = cdecl') × (pdecl = pdecl').
Proof using wfΣ.
  intros h h'.
  unshelve epose proof (g := declared_projection_to_gen h); eauto.
  unshelve epose proof (g' := declared_projection_to_gen h'); eauto.
  destruct (declared_projection_inj g' g) as [e1 [e2 [e3 e4]]]. now repeat split.
Qed.

Local Ltac solve_case_relevance :=
  match goal with
  | d : irrelevant_case_data _ _ _ _ _ _ |- _ =>
    pose proof (ic_relevance d); congruence
  end.

(** Two terms with different heads are not equal. *)
Local Ltac bad_head :=
  exfalso;
  match goal with
  | H : _ = mkApps _ _ |- _ =>
      let eh := fresh "eh" in pose proof (f_equal head H) as eh;
      rw ?head_tapp ?head_mkApps in eh; cbn in eh; discriminate eh
  | H : mkApps _ _ = _ |- _ =>
      let eh := fresh "eh" in pose proof (f_equal head H) as eh;
      rw ?head_tapp ?head_mkApps in eh; cbn in eh; discriminate eh
  end.

(** A weak head normal former is not neutral. *)
Local Ltac whne_absurd :=
  exfalso;
  match goal with w : normal_derivation _ (nj_whne _ _) |- _ =>
    let e := fresh "e" in pose proof (deep_whne_not_whnf_former w) as e;
    rw ?head_mkApps in e; cbn in e; discriminate e
  end.

Local Ltac neutral_absurd :=
  exfalso;
  match goal with hn : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
    let w := fresh "w" in pose proof (normal_derivation_neutral_whne hn) as w;
    cbn in w;
    let e := fresh "e" in pose proof (deep_whne_not_whnf_former w) as e;
    rw ?head_mkApps in e; cbn in e; discriminate e
  end.

(** Literal sorts retain their sort and its successor in a supplied
    derivation. This is structural inversion, not normalization existence. *)
Lemma deep_type_sort_inv {Γ s n S} :
  deep_type Σ Γ (tSort s) n S -> (n = nfSort s) × (normal_sort_eqb Σ S (Sort.super s) = true).
Proof using wfΣ.
  intro h. unfold deep_type in h. inversion h; subst.
  match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
  match goal with r : normal_derivation _ (nj_red _ (tSort s) ?t) |- _ =>
    pose proof (whred_tSort r) as ee; subst t end.
  match goal with H : normal_derivation _ (nj_type_whnf _ _ _ _) |- _ => inversion H; subst end.
  all: try solve [exfalso; solve_discr].
  - split; [reflexivity|assumption].
  - exfalso.
    match goal with H : normal_derivation _ (nj_neutral _ (tSort _) _ _ _) |- _ =>
      pose proof (deep_whne_not_whnf_former (normal_derivation_neutral_whne H)) as ee;
      discriminate ee end.
Qed.

(** An application equal to a fixpoint spine is that spine extended by its
    argument; an application equal to a spine is a spine. *)
Local Ltac fix_app_eq H :=
  match type of H with
  | tApp (mkApps (tFix ?mfix ?idx) ?args) ?a = mkApps _ _ =>
      change (tApp (mkApps (tFix mfix idx) args) a)
        with (mkApps (mkApps (tFix mfix idx) args) [a]) in H;
      rw -mkApps_app in H;
      let eh := fresh "eh" in let ea := fresh "ea" in
      destruct (mkApps_eq_inj H eq_refl eq_refl) as [eh ea]; noconf eh;
      match type of ea with _ = ?x => subst x end
  end.

Local Ltac app_eq H :=
  match type of H with
  | tApp _ _ = mkApps _ ?args =>
      destruct args using rev_ind; [discriminate H|];
      rw mkApps_app in H; cbn in H; noconf H
  | mkApps _ ?args = tApp _ _ =>
      destruct args using rev_ind; [discriminate H|];
      rw mkApps_app in H; cbn in H; noconf H
  end.

Theorem normal_derivation_det j (h : normal_derivation Σ j) : det_prop Σ j.
Proof.
  induction h; cbn [det_prop] in *.
  (* Steps do not leave weak head normal forms. *)
  - (* dn_beta *)
    intro hw. unfold whnf in hw. depelim hw; try bad_head.
    unfold whne in hw. depelim hw; try bad_head. whne_absurd.
  - (* dn_zeta *)
    intro hw. unfold whnf in hw. depelim hw; try bad_head.
    unfold whne in hw. depelim hw; try bad_head.
  - (* dn_rel *)
    intro hw. unfold whnf in hw. depelim hw; try bad_head.
    unfold whne in hw. depelim hw; try bad_head. congruence.
  - (* dn_delta *)
    intro hw. unfold whnf in hw. depelim hw; try bad_head.
    unfold whne in hw. depelim hw; try bad_head.
    unshelve eapply declared_constant_to_gen in d, d0; tea.
    pose proof (declared_constant_inj _ _ d d0). subst decl0. congruence.
  - (* dn_iota *)
    intro hw. unfold whnf in hw. depelim hw; try bad_head.
    unfold whne in hw. depelim hw; try bad_head; try solve_case_relevance.
    + exact (deep_whne_tConstruct_False hw).
    + match goal with h : nth_error [] _ = Some _ |- _ => rw nth_error_nil in h; discriminate h end.
  - (* dn_iota_irrel: the test is consistent because normal forms are unique *)
    intro hw. unfold whnf in hw. depelim hw; try bad_head.
    unfold whne in hw. depelim hw; try bad_head; try solve_case_relevance.
    + pose proof (irrelevant_case_context_unique d d0) as ec.
      pose proof (irrelevant_case_right_unique d d0) as er.
      assert (ei : ic_indices d = ic_indices d0) by (rw -(ic_pindices d) -(ic_pindices d0); reflexivity).
      pose proof (irrelevant_case_left_unique d d0 ei) as el.
      rw -ec -el in hw1. rw -ec -er in hw2.
      destruct (IHh1 _ _ hw1) as [el' _]. destruct (IHh2 _ _ hw2) as [er' _].
      pose proof (normal_form_eqb_trans _ _ _ _ (normal_form_eqb_sym _ _ _ el') (normal_form_eqb_trans _ _ _ _ e er')) as e'.
      congruence.
    + pose proof (ic_one_branch d) as ebr. discriminate ebr.
  - (* dn_cofix_case *)
    intro hw. unfold whnf in hw. depelim hw; try bad_head.
    unfold whne in hw. depelim hw; try bad_head; try solve_case_relevance.
    + exact (deep_whne_tCoFix_False hw).
    + congruence.
  - (* dn_cofix_proj *)
    intro hw. unfold whnf in hw. depelim hw; try bad_head.
    unfold whne in hw. depelim hw; try bad_head.
    exact (deep_whne_tCoFix_False hw).
  - (* dn_proj *)
    intro hw. unfold whnf in hw. depelim hw; try bad_head.
    unfold whne in hw. depelim hw; try bad_head.
    exact (deep_whne_tConstruct_False hw).
  - (* dn_fix *)
    intro hw. unfold whnf in hw. depelim hw; try bad_head.
    unfold whne in hw. depelim hw.
    + unfold isFixApp in e3. rw head_mkApps in e3. cbn in e3. discriminate e3.
    + fix_app_eq H. congruence.
    + fix_app_eq H. rw e in e3. noconf e3.
      rw nth_error_app_ge in e4; [lia|]. rw e0 Nat.sub_diag in e4. discriminate e4.
    + fix_app_eq H. rw e in e3. noconf e3.
      rw nth_error_app_ge in e4; [lia|]. rw e0 Nat.sub_diag in e4. noconf e4.
      pose proof (deep_whne_not_isConstruct_app hw) as hn. congruence.
    + fix_app_eq H. congruence.
  - (* dn_fix_arg *)
    intro hw. unfold whnf in hw. depelim hw; try bad_head.
    unfold whne in hw. depelim hw.
    + unfold isFixApp in e2. rw head_mkApps in e2. cbn in e2. discriminate e2.
    + fix_app_eq H. congruence.
    + fix_app_eq H. rw e in e2. noconf e2.
      rw nth_error_app_ge in e3; [lia|]. rw e0 Nat.sub_diag in e3. discriminate e3.
    + fix_app_eq H. rw e in e2. noconf e2.
      rw nth_error_app_ge in e3; [lia|]. rw e0 Nat.sub_diag in e3. noconf e3.
      exact (IHh (dn_whnf_ne _ _ _ hw)).
    + fix_app_eq H. congruence.
  - (* dn_app: the head is weak head normal, by the rule that made the
       application so *)
    intro hw. unfold whnf in hw. depelim hw.
    2:{ app_eq H. exact (IHh (dn_whnf_ind _ _ _ _ _)). }
    2:{ app_eq H. exact (IHh (dn_whnf_construct _ _ _ _ _ _)). }
    2:{ app_eq H. exact (IHh (dn_whnf_cofix _ _ _ _ _)). }
    unfold whne in hw. depelim hw.
    + exact (IHh (dn_whnf_ne _ _ _ hw)).
    + app_eq H. exact (IHh (dn_whnf_ne _ _ _ (dn_whne_fix_undef _ _ _ _ _ e))).
    + app_eq H.
      assert (en : nth_error args narg = None).
      { apply nth_error_None. apply nth_error_None in e0. rw length_app in e0. cbn in e0. lia. }
      exact (IHh (dn_whnf_ne _ _ _ (dn_whne_fix_short _ _ _ _ _ _ _ e en))).
    + app_eq H.
      destruct (nth_error args narg) as [a1|] eqn:ea1.
      * pose proof (nth_error_Some_length ea1) as hl.
        rw nth_error_app_lt in e0; [exact hl|]. rw ea1 in e0. noconf e0.
        exact (IHh (dn_whnf_ne _ _ _ (dn_whne_fix_stuck _ _ _ _ _ _ _ _ e ea1 hw))).
      * exact (IHh (dn_whnf_ne _ _ _ (dn_whne_fix_short _ _ _ _ _ _ _ e ea1))).
    + app_eq H.
      destruct (nth_error args narg) as [a1|] eqn:ea1.
      * exact (IHh (dn_whnf_ne _ _ _ (dn_whne_fix_irrel _ _ _ _ _ _ _ _ e ea1 e1))).
      * exact (IHh (dn_whnf_ne _ _ _ (dn_whne_fix_short _ _ _ _ _ _ _ e ea1))).
  - (* dn_case *)
    intro hw. unfold whnf in hw. depelim hw; try bad_head.
    unfold whne in hw. depelim hw; try bad_head; try solve_case_relevance.
    + exact (IHh (dn_whnf_ne _ _ _ hw)).
    + congruence.
  - (* dn_proj_c *)
    intro hw. unfold whnf in hw. depelim hw; try bad_head.
    unfold whne in hw. depelim hw; try bad_head.
    exact (IHh (dn_whnf_ne _ _ _ hw)).
  (* Reductions to a weak head normal form are unique. *)
  - (* dn_red_refl *)
    intros v hns r hv. unfold whred in r. depelim r; [reflexivity|].
    exfalso. exact (hns _ r1).
  - (* dn_red_step *)
    intros w hns r hw. unfold whred in r. depelim r.
    + exfalso. exact (IHh1 hw).
    + pose proof (deep_whred1_det h1 r1) as e. subst.
      exact (IHh2 _ hns r2 hw).
  (* Weak head normal forms do not step. *)
  - (* dn_whne_rel *)
    intros v step. unfold whred1 in step. depelim step. congruence.
  - (* dn_whne_const *)
    intros v step. unfold whred1 in step. depelim step.
    unshelve eapply declared_constant_to_gen in d, d0; tea.
    pose proof (declared_constant_inj _ _ d d0). subst decl0. congruence.
  - (* dn_whne_app *)
    intros v step. unfold whred1 in step. depelim step.
    + now eapply deep_whne_tLambda_False.
    + unfold isFixApp in e. rw head_mkApps in e. discriminate e.
    + unfold isFixApp in e. rw head_mkApps in e. discriminate e.
    + now eapply IHh.
  - (* dn_whne_fix_undef *)
    intros v step. now eapply deep_whred1_tFix_undef.
  - (* dn_whne_fix_short *)
    intros v step. eapply deep_whred1_tFix_short; [exact e| |exact step]. now apply nth_error_None.
  - (* dn_whne_fix_stuck *)
    intros v step. eapply deep_whred1_tFix_stuck; [exact e| | |exact e0|exact step].
    + intros hr w r. exact (IHh w r).
    + intros hr hc. pose proof (deep_whne_not_isConstruct_app h) as hn. congruence.
  - (* dn_whne_fix_irrel *)
    intros v step. eapply deep_whred1_tFix_irrel; eassumption.
  - (* dn_whne_case *)
    intros v step. unfold whred1 in step. depelim step.
    + now eapply deep_whne_tConstruct_False.
    + solve_case_relevance.
    + now eapply deep_whne_tCoFix_False.
    + now eapply IHh.
  - (* dn_whne_case_irrel: the test is consistent *)
    intros v step. unfold whred1 in step. depelim step.
    + solve_case_relevance.
    + pose proof (irrelevant_case_context_unique d d0) as ec.
      pose proof (irrelevant_case_right_unique d d0) as er.
      assert (ei : ic_indices d = ic_indices d0) by (rw -(ic_pindices d) -(ic_pindices d0); reflexivity).
      pose proof (irrelevant_case_left_unique d d0 ei) as el.
      rw -ec -el in step1. rw -ec -er in step2.
      destruct (IHh1 _ _ step1) as [el' _]. destruct (IHh2 _ _ step2) as [er' _].
      pose proof (normal_form_eqb_trans _ _ _ _ el' (normal_form_eqb_trans _ _ _ _ e0 (normal_form_eqb_sym _ _ _ er'))) as e'.
      congruence.
    + solve_case_relevance.
    + solve_case_relevance.
  - (* dn_whne_case_empty *)
    intros v step. unfold whred1 in step. depelim step.
    + match goal with h : nth_error [] _ = Some _ |- _ =>
        rw nth_error_nil in h; discriminate h end.
    + pose proof (ic_one_branch d0) as ebr. discriminate ebr.
    + congruence.
    + congruence.
  - (* dn_whne_proj *)
    intros v step. unfold whred1 in step. depelim step.
    + now eapply deep_whne_tCoFix_False.
    + now eapply deep_whne_tConstruct_False.
    + now eapply IHh.
  - (* dn_whnf_ne *) intros v step. now eapply IHh.
  - intros v step. exact (deep_whred1_tSort step).
  - intros v step. exact (deep_whred1_tProd step).
  - intros v step. exact (deep_whred1_tLambda step).
  - intros v step. exact (deep_whred1_tInd step).
  - intros v step. exact (deep_whred1_tConstruct step).
  - intros v step. exact (deep_whred1_tCoFix step).
  (* Typed reductions. *)
  - (* dn_red_type *)
    intros A'' s' h'. depelim h'. exact (IHh1 _ IHh2 h'1 h'2).
  - (* dn_red_term *)
    intros t'' s' h'. depelim h'. exact (IHh1 _ IHh2 h'1 h'2).
  (* Types. *)
  - (* dn_type_red *)
    intros nA' s' h'. depelim h'.
    pose proof (IHh1 _ _ h'1) as e. subst A'0. exact (IHh2 _ _ h'2).
  - (* dn_type_sort *)
    intros nA' s' h'. depelim h'; try bad_head; try neutral_absurd.
    split; [apply normal_form_eqb_refl|].
    exact (normal_sort_eqb_trans _ _ _ _ e (normal_sort_eqb_sym _ _ _ e0)).
  - (* dn_type_prod *)
    intros nA' s' h'. depelim h'; try bad_head; try neutral_absurd.
    destruct (IHh1 _ _ h'1) as [eA sA]. destruct (IHh2 _ _ h'2) as [eB sB].
    split.
    + cbn. rw eqb_refl eA eB. reflexivity.
    + eapply normal_sort_eqb_trans; [exact e|].
      eapply normal_sort_eqb_trans; [|exact (normal_sort_eqb_sym _ _ _ e0)].
      exact (normal_sort_eqb_sort_of_product sA sB).
  - (* dn_type_ind *)
    intros nA' s' h'. depelim h'; try bad_head; try whne_absurd.
    destruct (mkApps_eq_inj H eq_refl eq_refl) as [eh ea]. noconf eh. subst args0.
    destruct (declared_inductive_uniq d d0) as [em ei]. subst mdecl0 idecl0.
    destruct (IHh _ _ h') as [ens ej].
    pose proof (whred_joinable_tSort ej) as es. subst s0.
    split.
    + cbn. rw eqb_refl (normal_form_eqb_refl Σ (normal_instance u)) ens. reflexivity.
    + exact (normal_sort_eqb_trans _ _ _ _ e (normal_sort_eqb_sym _ _ _ e0)).
  - (* dn_type_neutral: the inferred sort is unique *)
    intros nA' s'0 h'. depelim h'; try whne_absurd.
    destruct (IHh2 _ _ _ h'2) as [en ej].
    pose proof (whred_joinable_tSort ej) as es. subst s'1.
    split; [exact en|].
    exact (normal_sort_eqb_trans _ _ _ _ e (normal_sort_eqb_sym _ _ _ e0)).
  (* Terms. *)
  - (* dn_normal_irrel *)
    split.
    + intros n' nA' s' h'. depelim h'.
      * destruct (IHh _ _ h') as [en es]. split; [|split]; [cbn; exact en|exact en|exact es].
      * exfalso.
        destruct (IHh _ _ (deep_normal_boundary _ _ _ _ _ _ _ (dn_normal_red _ _ _ _ _ _ _ _ _ h'1 h'2 h'3 e))) as [_ es].
        pose proof (normal_sort_eqb_prop_l es) as es'. subst s'. discriminate e.
    + intros nA' s' h'. exact (IHh _ _ h').
  - (* dn_normal_red *)
    split.
    + intros n' nA' s' h'. depelim h'.
      * (* the other side is a proof: its type is a proposition *)
        exfalso. depelim h'.
        pose proof (IHh1 _ _ h'1) as eA. subst A'0.
        destruct (IHh3.2 _ _ h'2) as [_ es].
        pose proof (normal_sort_eqb_prop_r es) as es'. subst s. discriminate e.
      * pose proof (IHh1 _ _ h'1) as eA. subst A'0.
        pose proof (IHh2 _ _ h'2) as et. subst t'0.
        exact (IHh3.1 _ _ _ h'3).
    + intros nA' s' h'. depelim h'.
      pose proof (IHh1 _ _ h'1) as eA. subst A'0.
      exact (IHh3.2 _ _ h'2).
  - (* dn_normal_sort *)
    split.
    + intros n' nA' s' h'. depelim h'; try bad_head; try neutral_absurd.
      destruct (IHh _ _ h') as [_ es].
      split; [|split]; [apply normal_form_eqb_refl|apply normal_form_eqb_refl|exact es].
    + intros nA' s' h'. exact (IHh _ _ h').
  - (* dn_normal_prod *)
    split.
    + intros n' nA' s' h'. depelim h'; try bad_head; try neutral_absurd.
      destruct (IHh1 _ _ h'1) as [_ es].
      destruct (IHh2 _ _ h'2) as [eA _]. destruct (IHh3 _ _ h'3) as [eB _].
      split; [|split]; [cbn; rw eqb_refl eA eB; reflexivity|apply normal_form_eqb_refl|exact es].
    + intros nA' s' h'. exact (IHh1 _ _ h').
  - (* dn_normal_fun *)
    split.
    + intros n' nA' s' h'. depelim h'; try bad_head; try contradiction.
      destruct (IHh1 _ _ h'1) as [eA sA]. destruct (IHh2 _ _ h'2) as [eB sB].
      destruct (IHh3.1 _ _ _ h'3) as [ef _].
      split; [|split].
      * cbn. rw eqb_refl eA eB ef. reflexivity.
      * cbn. rw eqb_refl eA eB. reflexivity.
      * eapply normal_sort_eqb_trans; [exact e|].
        eapply normal_sort_eqb_trans; [|exact (normal_sort_eqb_sym _ _ _ e0)].
        exact (normal_sort_eqb_sort_of_product sA sB).
    + intros nA' s' h'. depelim h'; try bad_head; try whne_absurd.
      destruct (IHh1 _ _ h'1) as [eA sA]. destruct (IHh2 _ _ h'2) as [eB sB].
      split.
      * cbn. rw eqb_refl eA eB. reflexivity.
      * eapply normal_sort_eqb_trans; [exact e|].
        eapply normal_sort_eqb_trans; [|exact (normal_sort_eqb_sym _ _ _ e0)].
        exact (normal_sort_eqb_sort_of_product sA sB).
  - (* dn_normal_ind *)
    split.
    + intros n' nA' s' h'. depelim h'; try bad_head; try neutral_absurd.
      destruct (mkApps_eq_inj H eq_refl eq_refl) as [eh ea]. noconf eh. subst args0.
      destruct (declared_inductive_uniq d d0) as [em ei]. subst mdecl0 idecl0.
      destruct (IHh1 _ _ h'1) as [_ es]. destruct (IHh2 _ _ h'2) as [ens ej].
      split; [|split].
      * cbn. rw eqb_refl (normal_form_eqb_refl Σ (normal_instance u)) ens. reflexivity.
      * apply normal_form_eqb_refl.
      * exact es.
    + intros nA' s' h'. exact (IHh1 _ _ h').
  - (* dn_normal_construct *)
    split.
    + intros n' nA' s' h'. depelim h'; try bad_head; try neutral_absurd.
      * destruct (mkApps_eq_inj H eq_refl eq_refl) as [eh ea]. noconf eh. subst args0.
        destruct (mkApps_eq_inj H0 eq_refl eq_refl) as [eh' ea']. noconf eh'. subst params0.
        destruct (declared_constructor_uniq d d0) as [em [ei ec]]. subst mdecl0 idecl0 cdecl0.
        destruct (IHh1 _ _ h'1) as [eI es]. destruct (IHh2 _ _ h'2) as [ens _].
        split; [|split].
        -- cbn. rw !eqb_refl (normal_form_eqb_refl Σ (normal_instance u)) ens. reflexivity.
        -- exact eI.
        -- exact es.
      * (* a constructor at a record type: the rule excludes records *)
        exfalso. destruct (mkApps_eq_inj H eq_refl eq_refl) as [eh ea]. noconf eh. subst args0.
        destruct d0 as [dc [hp _]]. destruct dc as [di0 _]. destruct d as [di _].
        destruct (declared_inductive_uniq di di0) as [em ei]. subst mdecl0 idecl0.
        cbn in hp. rw e in hp. rw nth_error_nil in hp. discriminate hp.
    + intros nA' s' h'. exact (IHh1 _ _ h').
  - (* dn_normal_record *)
    split.
    + intros n' nA' s' h'. depelim h'; try bad_head.
      * (* a constructor application at a record type *)
        exfalso. destruct (mkApps_eq_inj H eq_refl eq_refl) as [eh ea]. noconf eh. subst params.
        destruct d as [dc [hp _]]. destruct dc as [di _]. destruct d0 as [di0 _].
        destruct (declared_inductive_uniq di di0) as [em ei]. subst mdecl0 idecl0.
        cbn in hp. rw e in hp. rw nth_error_nil in hp. discriminate hp.
      * destruct (mkApps_eq_inj H eq_refl eq_refl) as [eh ea]. noconf eh. subst args0.
        destruct d as [dc _]. destruct d0 as [dc0 _]. rw -H0 in dc0.
        destruct (declared_constructor_uniq dc dc0) as [em [ei ec]]. subst mdecl0 idecl0 cdecl0.
        rw -H0 in h'1, h'2.
        destruct (IHh1 _ _ h'1) as [eI es]. destruct (IHh2 _ _ h'2) as [ens _].
        split; [|split].
        -- cbn. rw -H0 !eqb_refl (normal_form_eqb_refl Σ (normal_instance u)) ens. reflexivity.
        -- exact eI.
        -- exact es.
      * (* a cofixpoint application at a record type *)
        exfalso. destruct (mkApps_eq_inj H eq_refl eq_refl) as [eh ea]. noconf eh. subst params.
        destruct d as [dc [hp _]]. destruct dc as [di _].
        destruct (declared_inductive_uniq di d0) as [em ei]. subst mdecl0 idecl0.
        cbn in hp. rw e0 in hp. rw nth_error_nil in hp. discriminate hp.
      * (* the neutral rule excludes record types *)
        exfalso. destruct d as [dc [hp _]]. destruct dc as [di _].
        pose proof (e _ _ _ _ _ eq_refl di) as ep. cbn in hp. rw ep in hp.
        rw nth_error_nil in hp. discriminate hp.
    + intros nA' s' h'. exact (IHh1 _ _ h').
  - (* dn_normal_cofix *)
    split.
    + intros n' nA' s' h'. depelim h'; try bad_head; try neutral_absurd.
      * exfalso. destruct (mkApps_eq_inj H eq_refl eq_refl) as [eh ea]. noconf eh. subst args0.
        destruct d0 as [dc [hp _]]. destruct dc as [di0 _].
        destruct (declared_inductive_uniq d di0) as [em ei]. subst mdecl0 idecl0.
        cbn in hp. rw e0 in hp. rw nth_error_nil in hp. discriminate hp.
      * destruct (mkApps_eq_inj H eq_refl eq_refl) as [eh ea]. noconf eh. subst args0.
        destruct (mkApps_eq_inj H0 eq_refl eq_refl) as [eh' ea']. noconf eh'. subst params0.
        rw e in e2. noconf e2.
        destruct (IHh1 _ _ h'1) as [eI es]. pose proof (IHh2 _ h'2) as ends.
        destruct (IHh3 _ _ h'3) as [ens _].
        split; [|split].
        -- cbn. rw eqb_refl ends ens. reflexivity.
        -- exact eI.
        -- exact es.
    + intros nA' s' h'. exact (IHh1 _ _ h').
  - (* dn_normal_neutral *)
    pose proof (normal_derivation_neutral_whne h2) as w. cbn in w.
    pose proof (deep_whne_not_whnf_former w) as ew.
    split.
    + intros n' nA'0 s'0 h'. depelim h'.
      1-2: exfalso; cbn in ew; discriminate ew.
      1: exfalso; exact y.
      1-2: exfalso; rw head_mkApps in ew; cbn in ew; discriminate ew.
      1:{ exfalso. destruct d as [dc [hp _]]. destruct dc as [di _].
          pose proof (e _ _ _ _ _ eq_refl di) as ep. cbn in hp. rw ep in hp.
          rw nth_error_nil in hp. discriminate hp. }
      1: exfalso; rw head_mkApps in ew; cbn in ew; discriminate ew.
      destruct (IHh1 _ _ h'1) as [eA es]. destruct (IHh2 _ _ _ h'2) as [en _].
      split; [|split]; [exact en|exact eA|exact es].
    + intros nA'0 s'0 h'. exact (IHh1 _ _ h').
  (* Spines. *)
  - (* dn_spine_nil *)
    intros ns' T'' h'. pose proof (spine_nil_form h') as en. subst ns'.
    split; [reflexivity|]. exists T''. split; [exact (spine_nil_red h')|apply dn_red_refl].
  - (* dn_spine_cons *)
    intros ns' T'' h'. depelim h'.
    + destruct (IHh1.1 _ _ _ h'1) as [en [eA _]]. destruct (IHh2 _ _ h'2) as [eB _].
      destruct (IHh3 _ _ h'3) as [ens ej].
      split; [|exact ej]. cbn. rw eqb_refl eA eB en ens. reflexivity.
    + exfalso. exact (deep_whred1_tProd h'1).
  - (* dn_spine_let *)
    intros ns' T'' h'. depelim h'.
    + pose proof (spine_nil_form h) as en. subst ns. split; [reflexivity|].
      exists T'. split; [apply dn_red_refl|].
      eapply dn_red_step; [apply dn_zeta|exact (spine_nil_red h)].
    + exact (IHh _ _ h').
    + unfold whred1 in h'1. depelim h'1. exact (IHh _ _ h'2).
  - (* dn_spine_step *)
    intros ns' T'' h'. depelim h'.
    + pose proof (spine_nil_form h2) as en. subst ns. split; [reflexivity|].
      exists T'. split; [apply dn_red_refl|].
      eapply dn_red_step; [exact h1|exact (spine_nil_red h2)].
    + exfalso. exact (deep_whred1_tProd h1).
    + unfold whred1 in h1. depelim h1. exact (IHh2 _ _ h').
    + pose proof (deep_whred1_det h1 h'1) as e. subst U0. exact (IHh2 _ _ h'2).
  (* Neutrals: the other derivation may end with any number of reductions
     of the inferred type, so it is inverted by an inner induction. *)
  - (* dn_neutral_rel *)
    intros n' A' s' h'. remember (nj_neutral Γ (tRel i) n' A' s') as j' eqn:ej'.
    revert n' A' s' ej'. induction h'; intros m2 B2 sB2 ej'; noconf ej'; try bad_head.
    + rw e in e0. noconf e0. split; [apply normal_form_eqb_refl|apply whred_joinable_refl].
    + destruct (IHh'1 _ _ _ eq_refl) as [en ej]. split; [exact en|].
      depelim h'2. exact (whred_joinable_red_r h'2_1 ej).
  - (* dn_neutral_const *)
    intros n' A' s' h'. remember (nj_neutral Γ (tConst c u) n' A' s') as j' eqn:ej'.
    revert n' A' s' ej'. induction h'; intros m2 B2 sB2 ej'; noconf ej'; try bad_head.
    + unshelve eapply declared_constant_to_gen in d, d0; tea.
      pose proof (declared_constant_inj _ _ d d0). subst decl0.
      split; [apply normal_form_eqb_refl|apply whred_joinable_refl].
    + destruct (IHh'1 _ _ _ eq_refl) as [en ej]. split; [exact en|].
      depelim h'2. exact (whred_joinable_red_r h'2_1 ej).
  - (* dn_neutral_app: the inferred product types agree on the nose *)
    intros n' A' s' h'. remember (nj_neutral Γ (tApp f a) n' A' s') as j' eqn:ej'.
    revert n' A' s' ej'. induction h'; intros m2 B2 sB2 ej'; noconf ej'.
    + destruct (IHh2 _ _ _ h'2) as [enf ej].
      pose proof (whred_joinable_tProd ej) as ep. noconf ep.
      destruct (IHh3 _ _ h'3) as [eA _]. destruct (IHh4 _ _ h'4) as [eB _].
      destruct (IHh5.1 _ _ _ h'5) as [ea _].
      split; [|apply whred_joinable_refl].
      cbn. rw enf eA eB ea. reflexivity.
    + app_eq H. unfold isFixApp in e. rw head_mkApps in e. discriminate e.
    + destruct (IHh'1 _ _ _ eq_refl) as [en ej]. split; [exact en|].
      depelim h'2. exact (whred_joinable_red_r h'2_1 ej).
  - (* dn_neutral_proj *)
    intros n' A' s' h'. remember (nj_neutral Γ (tProj p c) n' A' s') as j' eqn:ej'.
    revert n' A' s' ej'. induction h'; intros m2 B2 sB2 ej'; noconf ej'; try bad_head.
    + destruct (IHh4 _ _ _ h'4) as [enc ej].
      pose proof (whred_joinable_ind ej) as ei.
      destruct (mkApps_eq_inj ei eq_refl eq_refl) as [eh ea]. noconf eh. subst args0.
      destruct (declared_projection_uniq d d0) as [em [ei' [ec ep]]]. subst mdecl0 idecl0 cdecl0 pdecl0.
      destruct (IHh2 _ _ h'2) as [er _].
      split; [|apply whred_joinable_refl].
      cbn. rw eqb_refl er enc. reflexivity.
    + destruct (IHh'1 _ _ _ eq_refl) as [en ej]. split; [exact en|].
      depelim h'2. exact (whred_joinable_red_r h'2_1 ej).
  - (* dn_neutral_case *)
    intros n' A' s' h'. remember (nj_neutral Γ (tCase ci p c brs) n' A' s') as j' eqn:ej'.
    revert n' A' s' ej'. induction h'; intros m2 B2 sB2 ej'; noconf ej'; try bad_head; try solve_case_relevance.
    + destruct (declared_inductive_uniq d d0) as [em ei]. subst mdecl0 idecl0.
      destruct (IHh2 _ _ h'2) as [enp _]. pose proof (IHh3 _ h'3) as ectx.
      destruct (IHh4 _ _ h'4) as [eret _]. pose proof (IHh5 _ h'5) as ebs.
      destruct (IHh7 _ _ _ h'7) as [enc _].
      split; [|apply whred_joinable_refl].
      cbn. rw !eqb_refl (normal_form_eqb_refl Σ (normal_instance (puinst p))) enp ectx eret ebs enc. reflexivity.
    + congruence.
    + destruct (IHh'1 _ _ _ eq_refl) as [en ej]. split; [exact en|].
      depelim h'2. exact (whred_joinable_red_r h'2_1 ej).
  - (* dn_neutral_case_irrel: the two data agree on everything but the sort *)
    intros n' A' s' h'. remember (nj_neutral Γ (tCase ci p c brs) n' A' s') as j' eqn:ej'.
    revert n' A' s' ej'. induction h'; intros m2 B2 sB2 ej'; noconf ej'; try bad_head; try solve_case_relevance.
    + destruct (irrelevant_case_shape_unique d d0) as [[[em ei] ec] eb].
      pose proof (irrelevant_case_context_unique d d0) as ectx.
      pose proof (irrelevant_case_right_unique d d0) as er.
      assert (eidx : ic_indices d = ic_indices d0) by (rw -(ic_pindices d) -(ic_pindices d0); reflexivity).
      pose proof (irrelevant_case_left_unique d d0 eidx) as el.
      rw -ectx -el in h'1. rw -ectx -er in h'2.
      rw -ei in h'3. rw -em -ei in h'4, h'5, h'6. rw -ec -eb in h'6. rw -eidx in h'7.
      destruct (IHh1 _ _ h'1) as [enl _]. destruct (IHh2 _ _ h'2) as [enr _].
      destruct (IHh3 _ _ h'3) as [enp _]. pose proof (IHh4 _ h'4) as ectx'.
      destruct (IHh5 _ _ h'5) as [eret _]. pose proof (IHh6 _ h'6) as ebs.
      destruct (IHh7.1 _ _ _ h'7) as [enc _].
      split.
      * cbn. rw !eqb_refl (normal_form_eqb_refl Σ (normal_instance (puinst p))) enp ectx' eret ebs enc enl enr. reflexivity.
      * rw -em -ei -eidx. apply whred_joinable_refl.
    + exfalso. pose proof (ic_one_branch d) as ebr. discriminate ebr.
    + destruct (IHh'1 _ _ _ eq_refl) as [en ej]. split; [exact en|].
      depelim h'2. exact (whred_joinable_red_r h'2_1 ej).
  - (* dn_neutral_case_empty *)
    intros n' A' s' h'. remember (nj_neutral Γ (tCase ci p c []) n' A' s') as j' eqn:ej'.
    revert n' A' s' ej'. induction h'; intros m2 B2 sB2 ej'; noconf ej'; try bad_head; try congruence.
    + exfalso. pose proof (ic_one_branch d0) as ebr. discriminate ebr.
    + destruct (declared_inductive_uniq d d0) as [em ei]. subst mdecl0 idecl0.
      destruct (IHh1 _ _ h'1) as [enp _]. pose proof (IHh2 _ h'2) as ectx.
      destruct (IHh3 _ _ h'3) as [eret _]. destruct (IHh4.1 _ _ _ h'4) as [enc _].
      split; [|apply whred_joinable_refl].
      cbn. rw !eqb_refl (normal_form_eqb_refl Σ (normal_instance (puinst p))) enp ectx eret enc. reflexivity.
    + destruct (IHh'1 _ _ _ eq_refl) as [en ej]. split; [exact en|].
      depelim h'2. exact (whred_joinable_red_r h'2_1 ej).
  - (* dn_neutral_fix *)
    intros n' A' s' h'. remember (nj_neutral Γ (mkApps (tFix mfix idx) args) n' A' s') as j' eqn:ej'.
    revert n' A' s' ej'. induction h'; intros m2 B2 sB2 ej'; noconf ej'; try bad_head.
    + app_eq H. unfold isFixApp in e0. rw head_mkApps in e0. discriminate e0.
    + destruct (mkApps_eq_inj H eq_refl eq_refl) as [eh ea]. noconf eh. subst args0.
      rw e in e0. noconf e0.
      pose proof (IHh2 _ h'2) as ends. destruct (IHh3 _ _ h'3) as [ens ej].
      split; [|exact ej]. cbn. rw eqb_refl ends ens. reflexivity.
    + destruct (IHh'1 _ _ _ eq_refl) as [en ej]. split; [exact en|].
      depelim h'2. exact (whred_joinable_red_r h'2_1 ej).
  - (* dn_neutral_red *)
    intros n' A'' s' h'. destruct (IHh1 _ _ _ h') as [en ej]. split; [exact en|].
    depelim h2. exact (whred_joinable_red_l h2_1 ej).
  (* Contexts, branches and mutual blocks. *)
  - intros n' h'. depelim h'. reflexivity.
  - intros n' h'. depelim h'.
    pose proof (IHh1 _ h'1) as eΔ. destruct (IHh2 _ _ h'2) as [eA _].
    cbn. rw eqb_refl eA eΔ. reflexivity.
  - intros n' h'. depelim h'.
    pose proof (IHh1 _ h'1) as eΔ. destruct (IHh2 _ _ h'2) as [eA _].
    destruct (IHh3.1 _ _ _ h'3) as [eb _].
    cbn. rw eqb_refl eA eb eΔ. reflexivity.
  - intros n' h'. depelim h'. reflexivity.
  - intros n' h'. depelim h'.
    pose proof (IHh1 _ h'1) as ectx. destruct (IHh2 _ _ h'2) as [ety _].
    destruct (IHh3.1 _ _ _ h'3) as [eb _]. pose proof (IHh4 _ h'4) as ebs.
    cbn. rw ectx ety eb ebs. reflexivity.
  - intros n' h'. depelim h'. reflexivity.
  - intros n' h'. depelim h'.
    destruct (IHh1 _ _ h'1) as [ety _]. destruct (IHh2.1 _ _ _ h'2) as [eb _].
    pose proof (IHh3 _ h'3) as eds.
    cbn. rw !eqb_refl ety eb eds. reflexivity.
Qed.

(** ** Corollaries *)

Theorem deep_type_unique {Γ A n n' s s'} :
  deep_type Σ Γ A n s -> deep_type Σ Γ A n' s' ->
  normal_form_eqb Σ n n' = true × normal_sort_eqb Σ s s' = true.
Proof using wfΣ. intros h h'. exact (normal_derivation_det _ h _ _ h'). Qed.

Theorem deep_type_whnf_unique {Γ A n n' s s'} :
  deep_type_whnf Σ Γ A n s -> deep_type_whnf Σ Γ A n' s' ->
  normal_form_eqb Σ n n' = true × normal_sort_eqb Σ s s' = true.
Proof using wfΣ. intros h h'. exact (normal_derivation_det _ h _ _ h'). Qed.

Theorem deep_normal_unique {Γ t n n' A nA nA' s s'} :
  deep_normal Σ Γ t n A nA s -> deep_normal Σ Γ t n' A nA' s' ->
  normal_form_eqb Σ n n' = true × normal_form_eqb Σ nA nA' = true
  × normal_sort_eqb Σ s s' = true.
Proof using wfΣ. intros h h'. exact ((normal_derivation_det _ h).1 _ _ _ h'). Qed.

Theorem deep_normal_whnf_unique {Γ t n n' A nA nA' s s'} :
  deep_normal_whnf Σ Γ t n A nA s -> deep_normal_whnf Σ Γ t n' A nA' s' ->
  normal_form_eqb Σ n n' = true × normal_form_eqb Σ nA nA' = true
  × normal_sort_eqb Σ s s' = true.
Proof using wfΣ. intros h h'. exact ((normal_derivation_det _ h).1 _ _ _ h'). Qed.

Theorem deep_neutral_unique {Γ t n n' A A' s s'} :
  normal_derivation Σ (nj_neutral Γ t n A s) ->
  normal_derivation Σ (nj_neutral Γ t n' A' s') ->
  normal_form_eqb Σ n n' = true × whred_joinable Σ Γ A A'.
Proof using wfΣ. intros h h'. exact (normal_derivation_det _ h _ _ _ h'). Qed.

Theorem deep_spine_unique {Γ T args ns ns' T' T''} :
  normal_derivation Σ (nj_spine Γ T args ns T') ->
  normal_derivation Σ (nj_spine Γ T args ns' T'') ->
  normal_form_eqb Σ ns ns' = true × whred_joinable Σ Γ T' T''.
Proof using wfΣ. intros h h'. exact (normal_derivation_det _ h _ _ h'). Qed.

(** The test of an irrelevant match is consistent across derivations. This
    was previously derived from constructor injectivity; it is now a
    consequence of uniqueness of normal forms alone. *)
Theorem irrelevant_case_test_consistent : IrrelevantCaseTestConsistent Σ.
Proof using wfΣ.
  intros Γ ci p c brs d d' nl nr nl' nr' hl hr hl' hr'.
  pose proof (irrelevant_case_context_unique d d') as ec.
  pose proof (irrelevant_case_right_unique d d') as er.
  assert (ei : ic_indices d = ic_indices d')
    by (rw -(ic_pindices d) -(ic_pindices d'); reflexivity).
  pose proof (irrelevant_case_left_unique d d' ei) as el.
  rw -ec -el in hl'. rw -ec -er in hr'.
  destruct (deep_type_unique hl hl') as [el' _].
  destruct (deep_type_unique hr hr') as [er' _].
  apply normal_form_eqb_compat; assumption.
Qed.

(** Weak head normal forms do not step, and reducts in weak head normal
    form are unique, without any hypothesis. *)
Theorem deep_whnf_nostep_det {Γ t v} : whnf Σ Γ t -> whred1 Σ Γ t v -> False.
Proof using wfΣ. intros h. exact (normal_derivation_det _ h v). Qed.

Theorem deep_whne_nostep_det {Γ t v} : whne Σ Γ t -> whred1 Σ Γ t v -> False.
Proof using wfΣ. intros h. exact (normal_derivation_det _ h v). Qed.

Theorem deep_whnf_unique_det {Γ t u v} :
  whred Σ Γ t u -> whnf Σ Γ u -> whred Σ Γ t v -> whnf Σ Γ v -> u = v.
Proof using wfΣ.
  intros r hu r' hv.
  exact (normal_derivation_det _ r v (normal_derivation_det _ hu) r' hv).
Qed.

Theorem deep_red_type_unique {Γ A A' A'' s s'} :
  normal_derivation Σ (nj_red_type Γ A A' s) ->
  normal_derivation Σ (nj_red_type Γ A A'' s') -> A' = A''.
Proof using wfΣ. intros h h'. exact (normal_derivation_det _ h _ _ h'). Qed.

Theorem deep_red_term_unique {Γ t t' t'' A s s'} :
  normal_derivation Σ (nj_red_term Γ t t' A s) ->
  normal_derivation Σ (nj_red_term Γ t t'' A s') -> t' = t''.
Proof using wfΣ. intros h h'. exact (normal_derivation_det _ h _ _ h'). Qed.
End Det.
