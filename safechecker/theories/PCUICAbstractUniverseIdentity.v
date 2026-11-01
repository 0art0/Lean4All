(* Distributed under the terms of the MIT license. *)
(** Abstract declaration instances preserve well-formed universes. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping PCUICWfUniverses PCUICUnivSubst
  PCUICWeakeningEnv PCUICUnivSubstitutionConv.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
Import Universe.NES.

Section Identity.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}.

Definition declaration_instance (Σ : global_env_ext) :=
  Instance.of_level_instance (abstract_instance Σ.2).

Lemma abstract_level_identity Σ l :
  wf_ext_wk Σ -> LevelSet.In l (global_ext_levels Σ) ->
  subst_instance_level (declaration_instance Σ) l = Universe.of_level l.
Proof.
  intros [w onu] present.
  destruct l; simpl; auto.
  eapply in_var_global_ext in present; auto.
  destruct (udecl_prop_in_var_poly onu present) as [[names constraints] eq].
  unfold declaration_instance. rw eq in present |- *. simpl in *.
  rw mapi_unfold in present |- *.
  apply LevelSet_In_fold_right_add in present.
  rw /AUContext.repr /= in present.
  rw ?mapi_unfold in present.
  eapply In_unfold_inj in present; try congruence.
  eapply (nth_error_unfold Level.lvar) in present.
  rw nth_error_map present //=.
Qed.

Lemma abstract_level_expr_identity Σ (l : LevelExpr.t) :
  wf_ext_wk Σ -> LevelSet.In l.1 (global_ext_levels Σ) ->
  subst_instance_level_expr (declaration_instance Σ) l = Universe.make l.
Proof.
  intros w present. destruct l as [l n].
  rw /subst_instance_level_expr abstract_level_identity //.
  rw /Universe.plus /Universe.of_level. cbn.
  apply Universe.equal_exprsets => x. cbn.
  rw LevelExprSet.add_spec LevelExprSet.singleton_spec.
  split.
  - intros [->|bad].
    + cbn. rw /LevelExpr.add /LevelExpr.make /= Nat.add_0_r. reflexivity.
    + now apply LevelExprSet.empty_spec in bad.
  - intros ->. left. rw /LevelExpr.add /LevelExpr.make /= Nat.add_0_r. reflexivity.
Qed.

Lemma abstract_universe_identity Σ u :
  wf_ext_wk Σ -> LevelSet.Subset (Universe.levels u) (global_ext_levels Σ) ->
  u@[declaration_instance Σ] = u.
Proof.
  intros w present. apply equal_exprsets => l.
  rw In_subst_instance. split.
  - intros [x [inside output]].
    rw abstract_level_expr_identity in output => //.
    + apply present, Universe.levels_spec. exists x.2; now destruct x.
    + apply LevelExprSet.singleton_spec in output. now subst.
  - intros inside. exists l. split => //.
    rw abstract_level_expr_identity //.
    + apply present, Universe.levels_spec. exists l.2; now destruct l.
    + now apply LevelExprSet.singleton_spec.
Qed.

Lemma abstract_sort_identity Σ s :
  wf_ext_wk Σ -> wf_sort Σ s -> s@[declaration_instance Σ] = s.
Proof.
  intros w valid. destruct s; cbn [subst_instance subst_instance_sort]; auto. f_equal.
  apply abstract_universe_identity => //.
  move=> l /Universe.levels_spec [n inside].
  exact (valid (l, n) inside).
Qed.

Lemma abstract_instance_identity Σ u :
  wf_ext_wk Σ -> wf_instance Σ u -> u@[declaration_instance Σ] = u.
Proof.
  intros w valid. induction valid; [reflexivity|].
  change (x@[declaration_instance Σ] :: l@[declaration_instance Σ] = x :: l).
  rw IHvalid. f_equal.
  apply abstract_universe_identity => //.
  move=> k /Universe.levels_spec [n inside]. exact (H (k, n) inside).
Qed.

Lemma abstract_term_identity Σ t :
  wf_ext_wk Σ -> wf_universes Σ t -> t@[declaration_instance Σ] = t.
Proof.
  intros w.
  assert (hs : forall s, on_sortb (wf_universeb Σ) s ->
    s@[declaration_instance Σ] = s).
  { intros s valid. apply abstract_sort_identity => //.
    change (is_true (wf_sortb Σ s)) in valid. now move/wf_sort_reflect: valid. }
  assert (hu : forall u, wf_universeb Σ u ->
    u@[declaration_instance Σ] = u).
  { move=> u /wf_universeP valid. apply abstract_universe_identity => //.
    move=> l /Universe.levels_spec [n inside]. exact (valid (l, n) inside). }
  assert (hi : forall u, forallb (wf_universeb Σ) u ->
    u@[declaration_instance Σ] = u).
  { intros u valid. apply abstract_instance_identity => //.
    rw wf_universeb_instance_forall in valid. now apply/wf_instanceP. }
  unfold wf_universes, subst_instance; cbn.
  induction t using term_forall_list_ind; simpl; auto; intros valid;
    autorewrite with map;
    try f_equal; eauto; unfold test_branch, test_def in *;
    try solve [f_equal; eauto; repeat (rtoProp; solve_all); eauto].
  all: try solve [solve_all; rw /map_def_su /=; destruct x; cbn in *;
    rtoProp; f_equal; eauto].
  all: try solve [change (u@[declaration_instance Σ] = u); apply hi; rtoProp; assumption].
  destruct p. cbn in *. unfold map_predicate; cbn.
  rtoProp. f_equal; eauto; try solve [apply hi; assumption];
    try solve [solve_all].
Qed.

Lemma abstract_context_identity Σ Γ :
  wf_ext_wk Σ -> wf_ctx_universes Σ Γ -> Γ@[declaration_instance Σ] = Γ.
Proof.
  intros w. induction Γ as [|[na [b|] ty s] Γ ih]; intros valid;
    try reflexivity.
  all: cbn [wf_ctx_universes] in valid; move/andP: valid => [head tail].
  all: rw subst_instance_context_cons (ih tail); f_equal.
  all: unfold wf_decl_universes, on_decl_universes in head;
    cbn in head; rtoProp;
    unfold subst_instance, subst_instance_decl, map_decl_su; cbn; f_equal;
    try solve [apply abstract_term_identity; assumption];
    try solve [f_equal; apply abstract_term_identity; assumption].
  all: apply abstract_sort_identity => //;
    match goal with h : is_true (on_sortb _ _) |- _ =>
      change (is_true (wf_sortb Σ s)) in h; now move/wf_sort_reflect: h end.
Qed.
Lemma abstract_typed_context_identity Σ Γ :
  wf_ext_wk Σ -> wf_local Σ Γ -> Γ@[declaration_instance Σ] = Γ.
Proof.
  intros w typed. apply abstract_context_identity => //.
  exact (env_prop_wf_local wf_types Σ w.1 Γ typed).
Qed.

Lemma abstract_constraint_identity Σ c :
  wf_ext_wk Σ -> declared_univ_cstr_levels (global_ext_levels Σ) c ->
  subst_instance_univ_cstr (declaration_instance Σ) c = c.
Proof.
  intros w. destruct c as [[left relation] right]. cbn.
  intros [hl hr]. unfold subst_instance_univ_cstr; cbn.
  rw (abstract_universe_identity Σ left w hl)
    (abstract_universe_identity Σ right w hr). reflexivity.
Qed.

Lemma abstract_constraints_identity Σ constraints :
  wf_ext_wk Σ ->
  UnivConstraintSet.For_all (declared_univ_cstr_levels (global_ext_levels Σ)) constraints ->
  UnivConstraintSet.Equal (subst_instance_cstrs (declaration_instance Σ) constraints)
    constraints.
Proof.
  intros w valid c. rw In_subst_instance_cstrs. split.
  - intros [original [-> inside]].
    rw (abstract_constraint_identity Σ original w (valid original inside)). exact inside.
  - intros inside. exists c. split => //.
    symmetry. exact (abstract_constraint_identity Σ c w (valid c inside)).
Qed.

Lemma abstract_instance_consistent Σ :
  wf_ext_wk Σ -> consistent_instance_ext Σ Σ.2 (declaration_instance Σ).
Proof.
  intros w. unfold consistent_instance_ext, consistent_instance.
  destruct Σ as [environment [|[names constraints]]]; [reflexivity|].
  split; [|split].
  - apply declared_instance_univs_equiv. exact (wf_abstract_instance environment _).
  - unfold declaration_instance, Instance.of_level_instance, abstract_instance.
    cbn. rw length_map mapi_length. reflexivity.
  - pose proof (same := abstract_constraints_identity
      (environment, Polymorphic_ctx (names, constraints)) constraints w w.2).
    unfold valid_constraints, valid_constraints0.
    intros valuation satisfies_original. rw same.
    exact (CS_For_all_union _ _ _ satisfies_original).
Qed.
End Identity.
