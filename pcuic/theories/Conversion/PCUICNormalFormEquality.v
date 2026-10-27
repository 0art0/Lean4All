(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import Universes.
From MetaRocq.PCUIC Require Import PCUICNormalForms.
From Stdlib Require Import RelationClasses ssreflect ssrbool.
Set Default Goal Selector "!".

(** Equality of comparison syntax is an equivalence modulo the environment's
    universe constraints. These are properties of the finite comparator;
    they assume nothing about normalization or declarative conversion. *)
Local Lemma reflected_eqb_sym {A} {R : ReflectEq A} (x y : A) :
  eqb x y = true -> eqb y x = true.
Proof. intro h. apply eqb_eq in h. subst. apply eqb_refl. Qed.
Local Lemma reflected_eqb_trans {A} {R : ReflectEq A} (x y z : A) :
  eqb x y = true -> eqb y z = true -> eqb x z = true.
Proof. intros h h'. apply eqb_eq in h, h'. subst. apply eqb_refl. Qed.

Lemma normal_universe_eqb_sym phi u v :
  normal_universe_eqb phi u v = true -> normal_universe_eqb phi v u = true.
Proof. rw !normal_universe_eqb_spec. now symmetry. Qed.
Lemma normal_sort_eqb_sym phi s t :
  normal_sort_eqb phi s t = true -> normal_sort_eqb phi t s = true.
Proof. rw !normal_sort_eqb_spec. now symmetry. Qed.
Lemma normal_universe_eqb_trans phi u v w :
  normal_universe_eqb phi u v = true -> normal_universe_eqb phi v w = true ->
  normal_universe_eqb phi u w = true.
Proof. rw !normal_universe_eqb_spec. intros h h'. now transitivity v. Qed.
Lemma normal_sort_eqb_trans phi s t u :
  normal_sort_eqb phi s t = true -> normal_sort_eqb phi t u = true ->
  normal_sort_eqb phi s u = true.
Proof. rw !normal_sort_eqb_spec. intros h h'. now transitivity t. Qed.

Lemma normal_sort_eqb_product phi s1 s1' s2 s2' :
  normal_sort_eqb phi s1 s1' = true ->
  normal_sort_eqb phi s2 s2' = true ->
  normal_sort_eqb phi (Sort.sort_of_product s1 s2)
    (Sort.sort_of_product s1' s2') = true.
Proof.
  rw !normal_sort_eqb_spec. intros e1 e2.
  destruct s2, s2'; cbn in e2; try contradiction.
  - reflexivity.
  - reflexivity.
  - cbn. change (eq_sort phi (Sort.sup s1 (Sort.sType t))
      (Sort.sup s1' (Sort.sType t0))).
    apply proper_sort_sup_eq_sort; assumption.
Qed.

Lemma prim_string_eqb_sym x y : prim_string_eqb x y = true -> prim_string_eqb y x = true.
Proof. rw !prim_string_eqb_spec. auto. Qed.

Lemma prim_string_eqb_trans x y z :
  prim_string_eqb x y = true -> prim_string_eqb y z = true -> prim_string_eqb x z = true.
Proof. rw !prim_string_eqb_spec. congruence. Qed.

Lemma normal_form_eqb_sym phi x y :
  normal_form_eqb phi x y = true -> normal_form_eqb phi y x = true.
Proof.
  induction x in y |- *; destruct y; cbn [normal_form_eqb]; intro h; try discriminate;
    repeat match goal with h : (_ && _) = true |- _ =>
      apply andb_true_iff in h; destruct h end;
    repeat first
      [ solve [eauto 2 using eq_refl, reflected_eqb_sym, normal_universe_eqb_sym, normal_sort_eqb_sym, prim_string_eqb_sym with nocore]
      | apply andb_true_iff; split ].
Qed.

Lemma normal_form_eqb_trans phi x y z :
  normal_form_eqb phi x y = true -> normal_form_eqb phi y z = true ->
  normal_form_eqb phi x z = true.
Proof.
  induction x in y, z |- *; destruct y; cbn [normal_form_eqb]; intro h; try discriminate;
    destruct z; cbn [normal_form_eqb]; intro h'; try discriminate;
    repeat match goal with h : (_ && _) = true |- _ =>
      apply andb_true_iff in h; destruct h end;
    repeat first
      [ solve [eauto 3 using eq_refl, reflected_eqb_trans, normal_universe_eqb_trans, normal_sort_eqb_trans, prim_string_eqb_trans with nocore]
      | apply andb_true_iff; split ].
Qed.

#[global] Instance normal_form_eq_equivalence phi : Equivalence (normal_form_eq phi).
Proof.
  split; unfold normal_form_eq.
  - exact (normal_form_eqb_refl phi).
  - exact (normal_form_eqb_sym phi).
  - exact (normal_form_eqb_trans phi).
Qed.

(** Replacing either operand by an equivalent form preserves both outcomes,
    including a negative test. Syntactic equality of universe expressions is
    deliberately not required. *)
Lemma normal_form_eqb_compat phi a a' b b' :
  normal_form_eqb phi a a' = true -> normal_form_eqb phi b b' = true ->
  normal_form_eqb phi a b = normal_form_eqb phi a' b'.
Proof.
  intros ha hb.
  destruct (normal_form_eqb phi a b) eqn:e, (normal_form_eqb phi a' b') eqn:e';
    try reflexivity.
  - assert (normal_form_eqb phi a' b' = true).
    { eapply normal_form_eqb_trans; [now apply normal_form_eqb_sym|].
      eapply normal_form_eqb_trans; eassumption. }
    congruence.
  - assert (normal_form_eqb phi a b = true).
    { eapply normal_form_eqb_trans; [exact ha|].
      eapply normal_form_eqb_trans; [exact e'|now apply normal_form_eqb_sym]. }
    congruence.
Qed.
