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

Lemma nfeq_core_r phi x y :
  normal_form_eqb phi x y = true -> nf_el_core x = true -> nf_el_core y = true.
Proof.
  intros h hx. destruct x; try discriminate hx; destruct y; cbn in h |- *;
    first [reflexivity|discriminate h].
Qed.

Lemma nfeq_is_branch phi x y :
  normal_form_eqb phi x y = true -> nf_is_branch x = nf_is_branch y.
Proof.
  intro h. destruct x; destruct y; cbn in h |- *; first [reflexivity|discriminate h].
Qed.

Lemma nfeq_is_cons phi x y :
  normal_form_eqb phi x y = true -> nf_is_cons x = nf_is_cons y.
Proof.
  intro h. destruct x; destruct y; cbn in h |- *; first [reflexivity|discriminate h].
Qed.

Local Ltac split_ihs :=
  repeat match goal with IH : forall y, (_ -> _) × _ × _ × _ × _ |- _ =>
    let a := fresh "IHe" in let b := fresh "IHl" in let c := fresh "IHb" in
    let d := fresh "IHbs" in let e := fresh "IHls" in
    pose proof (fun y => fst (IH y)) as a; pose proof (fun y => fst (snd (IH y))) as b;
    pose proof (fun y => fst (snd (snd (IH y)))) as c;
    pose proof (fun y => fst (snd (snd (snd (IH y))))) as d;
    pose proof (fun y => snd (snd (snd (snd (IH y))))) as e;
    clear IH end.

Local Ltac sym_pieces :=
  repeat match goal with h : (_ && _) = true |- _ =>
    apply andb_true_iff in h; destruct h end;
  repeat first
    [ solve [eauto 2 using eq_refl, reflected_eqb_sym, normal_universe_eqb_sym, normal_sort_eqb_sym, prim_string_eqb_sym with nocore]
    | apply andb_true_iff; split ].

(** The comparator together with the walks it uses for types compared up to
    lifts, which nest inside branch lists and test lists. *)
Lemma normal_form_eqb_sym_all phi x : forall y,
  (normal_form_eqb phi x y = true -> normal_form_eqb phi y x = true) ×
  (forall sx sy, normal_type_el_eqb phi sx x sy y = true ->
     normal_type_el_eqb phi sy y sx x = true) ×
  (forall sx sy, branch_el_gen (normal_form_eqb phi) phi sx x sy y = true ->
     branch_el_gen (normal_form_eqb phi) phi sy y sx x = true) ×
  (forall sx sy, branches_el_gen (normal_form_eqb phi) phi sx x sy y = true ->
     branches_el_gen (normal_form_eqb phi) phi sy y sx x = true) ×
  (forall sx sy, list_el_gen (normal_form_eqb phi) phi sx x sy y = true ->
     list_el_gen (normal_form_eqb phi) phi sy y sx x = true).
Proof.
  induction x; intro y0; split_ihs.
  all: match goal with |- ((normal_form_eqb _ ?x _ = true -> _) × _) =>
    assert (c1 : forall y, normal_form_eqb phi x y = true -> normal_form_eqb phi y x = true) end.
  all: try (intro y; destruct y; cbn [normal_form_eqb]; intro h; try discriminate; sym_pieces; fail).
  all: split; [exact (c1 y0)|].
  all: split; [induction y0; intros sx sy h;
    (first
    [ rw el_gen_up_r in h; cbn [el_gen];
      match goal with IH : forall sx sy, el_gen _ _ sx _ sy _ = true -> _ |- _ => exact (IH _ _ h) end
    | cbn [el_gen] in h; rw el_gen_up_r;
      match goal with IHl : forall y sx sy, el_gen _ _ sx _ sy y = true -> _ |- _ => exact (IHl _ _ _ h) end
    | cbn [el_gen] in h |- *; cbn [normal_form_eqb] in h;
      (first [ discriminate h | apply andb_true_iff in h; destruct h as [_ h]; discriminate h ])
    | cbn [el_gen] in h |- *; sym_pieces ])|].
  all: split; [intros sx sy h;
    (first
    [ erewrite branch_el_gen_other_l in h by reflexivity;
      erewrite branch_el_gen_other_r by reflexivity; exact (c1 _ h)
    | destruct y0; cbn [branch_el_gen] in h |- *; (first [exact (c1 _ h) | sym_pieces]) ])|].
  all: split; intros sx sy h;
    [ first
      [ erewrite branches_el_gen_other_l in h by reflexivity;
        erewrite branches_el_gen_other_r by reflexivity; exact (c1 _ h)
      | destruct y0; (first
        [ rewrite !branches_el_gen_cons in h |- *; sym_pieces
        | cbn [branches_el_gen] in h |- *; exact (c1 _ h) ]) ]
    | first
      [ erewrite list_el_gen_other_l in h by reflexivity;
        erewrite list_el_gen_other_r by reflexivity; exact (c1 _ h)
      | destruct y0; cbn [list_el_gen] in h |- *; (first [exact (c1 _ h) | sym_pieces]) ] ].
Qed.

Lemma normal_form_eqb_sym phi x y :
  normal_form_eqb phi x y = true -> normal_form_eqb phi y x = true.
Proof. exact (fst (normal_form_eqb_sym_all phi x y)). Qed.

Lemma normal_type_el_eqb_sym phi sx x sy y :
  normal_type_el_eqb phi sx x sy y = true -> normal_type_el_eqb phi sy y sx x = true.
Proof. exact (fst (snd (normal_form_eqb_sym_all phi x y)) sx sy). Qed.

Lemma branches_el_gen_sym phi sx x sy y :
  branches_el_gen (normal_form_eqb phi) phi sx x sy y = true ->
  branches_el_gen (normal_form_eqb phi) phi sy y sx x = true.
Proof. exact (fst (snd (snd (snd (normal_form_eqb_sym_all phi x y)))) sx sy). Qed.

Lemma list_el_gen_sym phi sx x sy y :
  list_el_gen (normal_form_eqb phi) phi sx x sy y = true ->
  list_el_gen (normal_form_eqb phi) phi sy y sx x = true.
Proof. exact (snd (snd (snd (snd (normal_form_eqb_sym_all phi x y)))) sx sy). Qed.

Local Ltac split_ihs2 :=
  repeat match goal with IH : forall y z, (_ -> _ -> _) × _ × _ × _ × _ |- _ =>
    let a := fresh "IHe" in let b := fresh "IHl" in let c := fresh "IHb" in
    let d := fresh "IHbs" in let e := fresh "IHls" in
    pose proof (fun y z => fst (IH y z)) as a; pose proof (fun y z => fst (snd (IH y z))) as b;
    pose proof (fun y z => fst (snd (snd (IH y z)))) as c;
    pose proof (fun y z => fst (snd (snd (snd (IH y z))))) as d;
    pose proof (fun y z => snd (snd (snd (snd (IH y z))))) as e;
    clear IH end.

Local Ltac trans_pieces :=
  repeat match goal with h : (_ && _) = true |- _ =>
    apply andb_true_iff in h; destruct h end;
  repeat first
    [ solve [eauto 3 using eq_refl, reflected_eqb_trans, normal_universe_eqb_trans, normal_sort_eqb_trans, prim_string_eqb_trans with nocore]
    | apply andb_true_iff; split ].

Local Ltac discr_eqb h := cbn [normal_form_eqb] in h; discriminate h.

Lemma normal_form_eqb_trans_all phi x : forall y z,
  (normal_form_eqb phi x y = true -> normal_form_eqb phi y z = true ->
   normal_form_eqb phi x z = true) ×
  (forall sx sy sz, normal_type_el_eqb phi sx x sy y = true ->
   normal_type_el_eqb phi sy y sz z = true ->
   normal_type_el_eqb phi sx x sz z = true) ×
  (forall sx sy sz, branch_el_gen (normal_form_eqb phi) phi sx x sy y = true ->
   branch_el_gen (normal_form_eqb phi) phi sy y sz z = true ->
   branch_el_gen (normal_form_eqb phi) phi sx x sz z = true) ×
  (forall sx sy sz, branches_el_gen (normal_form_eqb phi) phi sx x sy y = true ->
   branches_el_gen (normal_form_eqb phi) phi sy y sz z = true ->
   branches_el_gen (normal_form_eqb phi) phi sx x sz z = true) ×
  (forall sx sy sz, list_el_gen (normal_form_eqb phi) phi sx x sy y = true ->
   list_el_gen (normal_form_eqb phi) phi sy y sz z = true ->
   list_el_gen (normal_form_eqb phi) phi sx x sz z = true).
Proof.
  induction x; intros y0 z0; split_ihs2.
  all: match goal with |- ((normal_form_eqb _ ?x _ = true -> _) × _) =>
    assert (c1 : forall y z, normal_form_eqb phi x y = true -> normal_form_eqb phi y z = true ->
      normal_form_eqb phi x z = true) end.
  all: try (intros y z; destruct y; cbn [normal_form_eqb]; intro h; try discriminate;
    destruct z; cbn [normal_form_eqb]; intro h'; try discriminate;
    trans_pieces; fail).
  all: split; [exact (c1 y0 z0)|].
  all: split; [intros sx sy sz h h';
    (first
    [ cbn [el_gen] in h |- *;
      match goal with IHl : forall y z sx sy sz, el_gen _ _ sx _ sy y = true -> _ |- _ =>
        exact (IHl _ _ _ _ _ h h') end
    | destruct (el_gen_prod_inv _ _ _ _ _ _ _ _ _ _ h) as (sa' & sb' & a' & b' & ey & e1 & e2 & e3 & e4);
      rw el_gen_strip_l ey in h';
      destruct (el_gen_prod_inv _ _ _ _ _ _ _ _ _ _ h') as (sa'' & sb'' & a'' & b'' & ez & f1 & f2 & f3 & f4);
      eapply el_gen_prod_intro;
      [ exact ez | exact (reflected_eqb_trans _ _ _ e1 f1)
      | exact (reflected_eqb_trans _ _ _ e2 f2)
      | match goal with IHl : forall y z sx sy sz, el_gen _ _ sx _ sy y = true -> _ |- _ =>
          exact (IHl _ _ _ _ _ e3 f3) end
      | match goal with IHl : forall y z sx sy sz, el_gen _ _ sx _ sy y = true -> _ |- _ =>
          exact (IHl _ _ _ _ _ e4 f4) end ]
    | destruct (el_gen_indV_inv _ _ _ _ _ _ _ _ _ h) as (s1 & m1 & a1 & ey & e1 & e2);
      rw el_gen_strip_l ey in h';
      destruct (el_gen_indV_inv _ _ _ _ _ _ _ _ _ h') as (s2 & m2 & a2 & ez & f1 & f2);
      eapply el_gen_indV_intro; [ exact ez | eauto | eauto ]
    | match goal with |- el_gen _ _ _ ?x _ _ = true =>
        pose proof (el_gen_generic (normal_form_eqb phi) phi sx x sy y0 eq_refl) as gy;
        pose proof (el_gen_generic (normal_form_eqb phi) phi sx x sz z0 eq_refl) as gz end;
      rewrite gy in h; rewrite gz;
      apply andb_true_iff in h; destruct h as [hs h];
      pose proof (nfeq_core_r _ _ _ h eq_refl) as core;
      rewrite (el_gen_strip_l _ _ sy y0 sz z0) (el_gen_generic _ _ _ _ _ z0 core) in h';
      apply andb_true_iff in h'; destruct h' as [hs' h'];
      apply andb_true_iff; split;
      [ exact (normal_sort_eqb_trans _ _ _ _ hs hs') | exact (c1 _ _ h h') ] ])|].
  all: split; [intros sx sy sz h h';
    (first
    [ erewrite branch_el_gen_other_l in h by reflexivity;
      pose proof (nfeq_is_branch _ _ _ h) as kind;
      erewrite branch_el_gen_other_l in h' by (rewrite <- kind; reflexivity);
      erewrite branch_el_gen_other_l by reflexivity; exact (c1 _ _ h h')
    | destruct y0; try discr_eqb h; destruct z0; try discr_eqb h';
      cbn [branch_el_gen] in h, h' |- *; trans_pieces ])|].
  all: split; intros sx sy sz h h';
    [ first
      [ erewrite branches_el_gen_other_l in h by reflexivity;
        pose proof (nfeq_is_cons _ _ _ h) as kind;
        erewrite branches_el_gen_other_l in h' by (rewrite <- kind; reflexivity);
        erewrite branches_el_gen_other_l by reflexivity; exact (c1 _ _ h h')
      | destruct y0; try discr_eqb h; destruct z0; try discr_eqb h';
        rewrite !branches_el_gen_cons in h, h' |- *; trans_pieces ]
    | first
      [ erewrite list_el_gen_other_l in h by reflexivity;
        pose proof (nfeq_is_cons _ _ _ h) as kind;
        erewrite list_el_gen_other_l in h' by (rewrite <- kind; reflexivity);
        erewrite list_el_gen_other_l by reflexivity; exact (c1 _ _ h h')
      | destruct y0; try discr_eqb h; destruct z0; try discr_eqb h';
        cbn [list_el_gen] in h, h' |- *; trans_pieces ] ].
Qed.

Lemma normal_form_eqb_trans phi x y z :
  normal_form_eqb phi x y = true -> normal_form_eqb phi y z = true ->
  normal_form_eqb phi x z = true.
Proof. exact (fst (normal_form_eqb_trans_all phi x y z)). Qed.

Lemma normal_type_el_eqb_trans phi sx x sy y sz z :
  normal_type_el_eqb phi sx x sy y = true -> normal_type_el_eqb phi sy y sz z = true ->
  normal_type_el_eqb phi sx x sz z = true.
Proof. exact (fst (snd (normal_form_eqb_trans_all phi x y z)) sx sy sz). Qed.

Lemma branches_el_gen_trans phi sx x sy y sz z :
  branches_el_gen (normal_form_eqb phi) phi sx x sy y = true ->
  branches_el_gen (normal_form_eqb phi) phi sy y sz z = true ->
  branches_el_gen (normal_form_eqb phi) phi sx x sz z = true.
Proof. exact (fst (snd (snd (snd (normal_form_eqb_trans_all phi x y z)))) sx sy sz). Qed.

Lemma list_el_gen_trans phi sx x sy y sz z :
  list_el_gen (normal_form_eqb phi) phi sx x sy y = true ->
  list_el_gen (normal_form_eqb phi) phi sy y sz z = true ->
  list_el_gen (normal_form_eqb phi) phi sx x sz z = true.
Proof. exact (snd (snd (snd (snd (normal_form_eqb_trans_all phi x y z)))) sx sy sz). Qed.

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
