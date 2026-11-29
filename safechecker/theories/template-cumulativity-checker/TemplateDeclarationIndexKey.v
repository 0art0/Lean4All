(* Distributed under the terms of the MIT license. *)
(** The AVL key is a closed inductive. Its ordering is exactly the kernel-name
    ordering, and packing the key leaves the AVL operations unchanged. *)
From Stdlib Require Import FMapAVL FMapFacts OrderedTypeAlt.
From MetaRocq.Common Require Import Kernames.

Inductive declaration_key : Set := decl_key (key : kername).

Module DeclarationKeyComp.
  Definition t := declaration_key.
  Definition eq := @Logic.eq t.
  Lemma eq_equiv : RelationClasses.Equivalence eq.
  Proof. apply _. Qed.

  Definition compare (x y : t) :=
    match x, y with
    | decl_key x, decl_key y => Kername.compare x y
    end.

  Lemma compare_sym x y : compare y x = CompOpp (compare x y).
  Proof. destruct x, y. apply Kername.compare_sym. Qed.

  Lemma compare_trans c x y z :
    compare x y = c -> compare y z = c -> compare x z = c.
  Proof. destruct x, y, z. apply Kername.compare_trans. Qed.
End DeclarationKeyComp.

Module DeclarationKey := OrderedType_from_Alt DeclarationKeyComp.
Module Map := FMapAVL.Make DeclarationKey.
