(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction.

#[global]
Instance subst_level_instance_list A `{UnivLevelSubst A} : UnivLevelSubst (list A) :=
  fun u => List.map (subst_level_instance u).

#[global]
Instance subst_instance_list A `{UnivSubst A} : UnivSubst (list A) :=
  fun u => List.map (subst_instance u).

Lemma subst_level_instance_length (u1 : LevelInstance.t) u2 :
  #|subst_level_instance u2 u1| = #|u1|.
Proof.
  unfold subst_level_instance.
  now rw length_map.
Qed.

Lemma subst_instance_instance_length (u1 : Instance.t) u2 :
  #|subst_instance u2 u1| = #|u1|.
Proof.
  unfold subst_instance.
  now rw length_map.
Qed.
#[global]
Hint Rewrite subst_level_instance_length subst_instance_instance_length : len.

Lemma subst_level_instance_nil {A} {ua : UnivSubst A} u (xs : list A) :
  subst_level_instance u [] = [].
Proof. reflexivity. Qed.

Lemma subst_level_instance_cons {A} {ua : UnivLevelSubst A} u x (xs : list A) :
  subst_level_instance u (x :: xs) = subst_level_instance u x :: subst_level_instance u xs.
Proof. reflexivity. Qed.

Lemma subst_instance_nil {A} {ua : UnivSubst A} u (xs : list A) :
  subst_instance u [] = [].
Proof. reflexivity. Qed.

Lemma subst_instance_cons {A} {ua : UnivSubst A} u x (xs : list A) :
  subst_instance u (x :: xs) = subst_instance u x :: subst_instance u xs.
Proof. reflexivity. Qed.

(** A universe substitution commutes with the union of two universes, hence
    with [Sort.sup] and with the sort of a product.  These are needed here, in
    the syntax layer, because an annotated binder node records the sort of its
    codomain and [it_mkProd_or_LetIn] therefore threads a sort. *)
Lemma subst_instance_universe_sup i (u u' : Universe.t) :
  subst_instance i (Universe.sup u u') =
  Universe.sup (subst_instance i u) (subst_instance i u').
Proof.
  apply Universe.equal_exprsets => l.
  rw Universe.fold_union_spec.
  cbn. rw LevelExprSet.union_spec.
  rw !Universe.fold_union_spec.
  setoid_rewrite Universe.map_spec.
  setoid_rewrite LevelExprSet.union_spec.
  firstorder.
Qed.

Lemma sup_subst_instance_univ0 ui u1 u2 :
  subst_instance ui (Universe.sup u1 u2)
  = Universe.sup (subst_instance ui u1) (subst_instance ui u2).
Proof.
  apply subst_instance_universe_sup.
Qed.

Lemma sup_subst_instance_univ u s1 s2 :
  subst_instance_sort u (Sort.sup s1 s2)
  = Sort.sup (subst_instance_sort u s1) (subst_instance_sort u s2).
Proof.
  destruct s1, s2; cbnr. f_equal.
  apply sup_subst_instance_univ0.
Qed.

Lemma product_subst_instance u s1 s2
 : subst_instance_sort u (Sort.sort_of_product s1 s2)
   = Sort.sort_of_product (subst_instance_sort u s1) (subst_instance_sort u s2).
Proof.
  destruct s2; cbn; try reflexivity.
  destruct s1; cbn; try reflexivity.
  f_equal.
  apply sup_subst_instance_univ0.
Qed.

Lemma subst_instance_lift u c n k :
  subst_instance u (lift n k c) = lift n k (subst_instance u c).
Proof.
  unfold subst_instance; cbn.
  induction c in k |- * using term_forall_list_ind; simpl; auto;
    autorewrite with map;
    try solve [f_equal; eauto; solve_all; eauto].
  (* A universe substitution reaches an annotation's two sorts and its three
     terms, and a lift reaches the three terms at two depths; the two commute
     field by field. *)
  - f_equal; auto.
    unfold map_predicate, map_predicate_k, map_annot_su, map_annot_k; cbn.
    destruct X as (Xpar & Xind & Xctx & Xret).
    f_equal; solve_all.
    1-2: (destruct X as [hd [hc ha]]; f_equal; auto).
    solve_all.
  - f_equal; auto.
    unfold map_annot_su, map_annot_k; cbn.
    solve_all. destruct X as [hd [hc ha]]. f_equal; auto.
Qed.

Lemma subst_instance_mkApps u f a :
  subst_instance u (mkApps f a) =
  mkApps (subst_instance u f) (map (subst_instance u) a).
Proof.
  induction a in f |- *; auto.
  simpl map. simpl. now rw IHa.
Qed.

(** Peeling one declaration off the two context builders.  Both are folds, so
    both equations hold by computation; the lambda one has to destruct the pair
    the fold carries, since [prod] has no definitional eta. *)
Lemma it_mkProd_or_LetIn_cons d Γ s t :
  it_mkProd_or_LetIn (d :: Γ) s t =
  it_mkProd_or_LetIn Γ (sort_of_prod_or_LetIn d s) (mkProd_or_LetIn d s t).
Proof. reflexivity. Qed.

Lemma it_mkLambda_or_LetIn_cons d Γ T s t :
  it_mkLambda_or_LetIn (d :: Γ) T s t =
  it_mkLambda_or_LetIn Γ (type_of_lambda_or_LetIn d (T, s)).1
    (type_of_lambda_or_LetIn d (T, s)).2 (mkLambda_or_LetIn d T s t).
Proof.
  unfold it_mkLambda_or_LetIn. cbn.
  now destruct (type_of_lambda_or_LetIn d (T, s)).
Qed.

Lemma subst_instance_context_cons u d (Γ : context) :
  subst_instance u (d :: Γ) = subst_instance u d :: subst_instance u Γ.
Proof. reflexivity. Qed.

(** [it_mkProd_or_LetIn] threads the sort of the type it builds, and the sort a
    [vass] contributes is a product of two sorts, which is where
    [product_subst_instance] is used. *)
Lemma subst_instance_it_mkProd_or_LetIn u ctx s t :
  subst_instance u (it_mkProd_or_LetIn ctx s t) =
  it_mkProd_or_LetIn (subst_instance u ctx) (subst_instance u s) (subst_instance u t).
Proof.
  induction ctx as [|d ctx ih] in s, t |- *; auto.
  rw it_mkProd_or_LetIn_cons subst_instance_context_cons it_mkProd_or_LetIn_cons ih.
  f_equal.
  - destruct d as [na [b|] ty ds]; cbn; auto.
    apply product_subst_instance.
  - destruct d as [na [b|] ty ds]; reflexivity.
Qed.

Lemma subst_instance_subst u c (s : list term) k :
  subst_instance u (subst s k c) = subst (subst_instance u s) k (subst_instance u c).
Proof.
  unfold subst_instance, subst_instance_list; cbn.
  induction c in k |- * using term_forall_list_ind; simpl; auto;
    autorewrite with map;
    try solve [f_equal; eauto; solve_all; eauto].
  - elim (Nat.leb k n); auto.
    rw nth_error_map.
    destruct (nth_error s (n - k)). simpl.
    now rw [subst_instance_constr _ _]subst_instance_lift.
    reflexivity.
  - f_equal; auto.
    unfold map_predicate, map_predicate_k, map_annot_su, map_annot_k; cbn.
    destruct X as (Xpar & Xind & Xctx & Xret).
    f_equal; solve_all.
    1-2: (destruct X as [hd [hc ha]]; f_equal; auto).
    solve_all.
  - f_equal; auto.
    unfold map_annot_su, map_annot_k; cbn.
    solve_all. destruct X as [hd [hc ha]]. f_equal; auto.
Qed.

(** [it_mkLambda_or_LetIn] threads the TYPE of the term it abstracts over as
    well as that type's sort, and a let declaration substitutes its body into
    that type, which is why this one comes after [subst_instance_subst]. *)
Lemma subst_instance_it_mkLambda_or_LetIn u ctx T s t :
  subst_instance u (it_mkLambda_or_LetIn ctx T s t) =
  it_mkLambda_or_LetIn (subst_instance u ctx) (subst_instance u T)
    (subst_instance u s) (subst_instance u t).
Proof.
  induction ctx as [|d ctx ih] in T, s, t |- *; auto.
  rw it_mkLambda_or_LetIn_cons subst_instance_context_cons
     it_mkLambda_or_LetIn_cons ih.
  f_equal.
  - destruct d as [na [b|] ty ds]; cbn; auto.
    now rw subst_instance_subst.
  - destruct d as [na [b|] ty ds]; cbn; auto.
    apply product_subst_instance.
  - destruct d as [na [b|] ty ds]; reflexivity.
Qed.

Lemma map_subst_instance_to_extended_list_k u ctx k :
  map (subst_instance u) (to_extended_list_k ctx k)
  = to_extended_list_k ctx k.
Proof.
  pose proof (to_extended_list_k_spec ctx k).
  solve_all. now destruct H as [n [-> _]].
Qed.

Lemma closedu_subst_instance u t
  : closedu 0 t -> subst_instance u t = t.
Proof.
  unfold subst_instance; cbn.
  induction t in |- * using term_forall_list_ind; simpl; auto; intros H';
    autorewrite with map;
    try f_equal; eauto with substu; unfold test_predicate_ku, test_branch, test_def in *;
      try solve [f_equal; eauto; repeat (rtoProp; solve_all); eauto with substu].
  (* An annotation is a record, so leaving it alone is proved field by field,
     the two sorts included. *)
  - destruct X as (Xpar & Xind & Xctx & Xret).
    rtoProp. destruct p; unfold map_predicate; cbn in *.
    f_equal; eauto with substu.
    all: solve_all; unfold map_annot_su, test_annot_ku in *; cbn in *; rtoProp.
    all: destruct a as [hd [hc ha]]; destruct x; cbn in *; f_equal; eauto with substu.
  - rtoProp. solve_all. unfold map_annot_su, test_annot_ku in *; cbn in *; rtoProp.
    destruct a as [hd [hc ha]]; destruct x; cbn in *; f_equal; eauto with substu.
Qed.

Lemma subst_instance_closedu (u : Instance.t) (Hcl : closedu_instance 0 u) t :
  closedu #|u| t -> closedu 0 (subst_instance u t).
Proof.
  induction t in |- * using term_forall_list_ind; simpl; auto; intros H';
    autorewrite with map;
    try f_equal; auto with substu;
      unfold test_def, test_predicate_ku, test_branch in *; simpl;
      try solve [f_equal; eauto; repeat (rtoProp; solve_all); intuition auto with substu].
  - rw [#|subst_instance_instance _ _|]subst_instance_instance_length. solve_all.
    eauto with substu.
    1: eauto with substu.
    all: unfold test_annot_ku, map_annot_su in *; cbn in *; rtoProp.
    all: destruct a0 as [hd [hc ha]]; repeat split; intuition auto with substu.
  - rtoProp. repeat split; eauto with substu.
    solve_all. unfold test_annot_ku, map_annot_su in *; cbn in *; rtoProp.
    destruct a as [hd [hc ha]]; repeat split; intuition auto with substu.
Qed.

Lemma rev_subst_instance {u Γ} :
  List.rev (subst_instance u Γ) = subst_instance u (List.rev Γ).
Proof.
  unfold subst_instance, subst_instance_context, map_context_su.
  now rw map_rev.
Qed.

Lemma subst_instance_extended_subst u Γ n :
  map (subst_instance u) (extended_subst Γ n) =
  extended_subst (subst_instance u Γ) n.
Proof.
  induction Γ as [|[?[]?] ?] in n |- *; simpl; auto.
  - autorewrite with len.
    f_equal; auto.
    rw subst_instance_subst -IHΓ.
    rewrite <-subst_instance_lift; simpl.
    f_equal.
  - f_equal; auto.
Qed.
