(* Distributed under the terms of the MIT license. *)
(** The AVL key is a closed inductive. Its ordering is the lexicographic
    ordering on the identifier and then the module path: the mirror of the
    kernel-name ordering, with the same equality. Declarations of one
    translated development share their module path, so the identifier
    usually decides a comparison alone. Packing the key leaves the AVL
    operations unchanged. *)
From Stdlib Require Import ZArith Int FMapAVL FMapFacts OrderedTypeAlt.
From MetaRocq.Utils Require Import MRCompare.
From MetaRocq.Common Require Import Kernames.

Inductive declaration_key : Set := decl_key (key : kername).

Module DeclarationKeyComp.
  Definition t := declaration_key.
  Definition eq := @Logic.eq t.
  Lemma eq_equiv : RelationClasses.Equivalence eq.
  Proof. apply _. Qed.

  Definition compare (x y : t) :=
    match x, y with
    | decl_key (mp, id), decl_key (mp', id') =>
        match IdentOT.compare id id' with
        | Eq => ModPathComp.compare mp mp'
        | c => c
        end
    end.

  Lemma compare_eq x y : compare x y = Eq -> x = y.
  Proof.
    destruct x as [[mp id]], y as [[mp' id']]. cbn.
    destruct (IdentOT.compare id id') eqn:ident; try discriminate.
    intro path. apply IdentOT.compare_eq in ident.
    apply ModPathComp.compare_eq in path. now subst.
  Qed.

  Lemma compare_sym x y : compare y x = CompOpp (compare x y).
  Proof.
    destruct x as [[mp id]], y as [[mp' id']]. cbn.
    rewrite (IdentOT.compare_sym id' id), (ModPathComp.compare_sym mp mp').
    now destruct (IdentOT.compare id id'), (ModPathComp.compare mp mp').
  Qed.

  Lemma compare_trans c x y z :
    compare x y = c -> compare y z = c -> compare x z = c.
  Proof.
    destruct x as [[mp id]], y as [[mp' id']], z as [[mp'' id'']]. cbn.
    apply (compare_cont_trans IdentOT.compare).
    - intros c' a b d. apply IdentOT.compare_trans.
    - intros a b same. now apply IdentOT.compare_eq in same.
    - intro c'. apply ModPathComp.compare_trans.
  Qed.
End DeclarationKeyComp.

Module DeclarationKey := OrderedType_from_Alt DeclarationKeyComp.
(** AVL heights.  [FMapAVL.Make] stores [Z.add (Z.max hl hr) 1] in every
    node; extracted, that is a fresh binary integer of several blocks per
    node.  [shared_succ] returns the same values, but as closed literals for
    the heights an index can actually reach, which the extracted code
    allocates once.  The arithmetic is exactly [Z]'s. *)
Definition shared_succ (n : Z) : Z :=
  match n with
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 5
  | 5 => 6
  | 6 => 7
  | 7 => 8
  | 8 => 9
  | 9 => 10
  | 10 => 11
  | 11 => 12
  | 12 => 13
  | 13 => 14
  | 14 => 15
  | 15 => 16
  | 16 => 17
  | 17 => 18
  | 18 => 19
  | 19 => 20
  | 20 => 21
  | 21 => 22
  | 22 => 23
  | 23 => 24
  | 24 => 25
  | 25 => 26
  | 26 => 27
  | 27 => 28
  | 28 => 29
  | 29 => 30
  | 30 => 31
  | 31 => 32
  | 32 => 33
  | 33 => 34
  | 34 => 35
  | 35 => 36
  | 36 => 37
  | 37 => 38
  | 38 => 39
  | 39 => 40
  | 40 => 41
  | 41 => 42
  | 42 => 43
  | 43 => 44
  | 44 => 45
  | 45 => 46
  | 46 => 47
  | 47 => 48
  | 48 => 49
  | 49 => 50
  | 50 => 51
  | 51 => 52
  | 52 => 53
  | 53 => 54
  | 54 => 55
  | 55 => 56
  | 56 => 57
  | 57 => 58
  | 58 => 59
  | 59 => 60
  | 60 => 61
  | 61 => 62
  | 62 => 63
  | 63 => 64
  | _ => Z.add n 1
  end%Z.

Lemma shared_succ_spec n : shared_succ n = Z.add n 1.
Proof.
  unfold shared_succ.
  repeat match goal with
         | |- context [match ?x with _ => _ end] => destruct x
         end; reflexivity.
Qed.

Module SharedZ_as_Int <: Int.
  #[local] Open Scope Z_scope.
  Definition t := Z.
  Definition _0 := 0.
  Definition _1 := 1.
  Definition _2 := 2.
  Definition _3 := 3.
  Definition add (n m : Z) : Z :=
    match m with
    | Zpos xH => shared_succ n
    | _ => Z.add n m
    end.
  Definition opp := Z.opp.
  Definition sub := Z.sub.
  Definition mul := Z.mul.
  Definition max := Z.max.
  Definition eqb := Z.eqb.
  Definition ltb := Z.ltb.
  Definition leb := Z.leb.
  Definition eq_dec := Z.eq_dec.
  Definition gt_le_dec := Z_as_Int.gt_le_dec.
  Definition ge_lt_dec := Z_as_Int.ge_lt_dec.
  Definition i2z : t -> Z := fun n => n.
  Lemma i2z_eq n p : i2z n = i2z p -> n = p. Proof. trivial. Qed.
  Lemma i2z_0 : i2z _0 = 0.  Proof. reflexivity. Qed.
  Lemma i2z_1 : i2z _1 = 1.  Proof. reflexivity. Qed.
  Lemma i2z_2 : i2z _2 = 2.  Proof. reflexivity. Qed.
  Lemma i2z_3 : i2z _3 = 3.  Proof. reflexivity. Qed.
  Lemma i2z_add n p : i2z (add n p) = i2z n + i2z p.
  Proof.
    unfold add, i2z. destruct p as [|[]|]; try reflexivity. apply shared_succ_spec.
  Qed.
  Lemma i2z_opp n : i2z (opp n) = - i2z n.
  Proof. reflexivity. Qed.
  Lemma i2z_sub n p : i2z (sub n p) = i2z n - i2z p.
  Proof. reflexivity. Qed.
  Lemma i2z_mul n p : i2z (mul n p) = i2z n * i2z p.
  Proof. reflexivity. Qed.
  Lemma i2z_max n p : i2z (max n p) = Z.max (i2z n) (i2z p).
  Proof. reflexivity. Qed.
  Lemma i2z_eqb n p : eqb n p = Z.eqb (i2z n) (i2z p).
  Proof. reflexivity. Qed.
  Lemma i2z_leb n p : leb n p = Z.leb (i2z n) (i2z p).
  Proof. reflexivity. Qed.
  Lemma i2z_ltb n p : ltb n p = Z.ltb (i2z n) (i2z p).
  Proof. reflexivity. Qed.
End SharedZ_as_Int.

Module Map := FMapAVL.IntMake SharedZ_as_Int DeclarationKey.
