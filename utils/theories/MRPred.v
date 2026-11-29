From Stdlib Require Import List Bool Arith ssreflect ssrbool Morphisms Lia.
From MetaRocq.Utils Require Import MRPrelude MRReflect MRList MRRelations MRProd MROption.
From Equations Require Import Equations.

Definition predA {A} (p q : pred A) : pred A := (fun i => p i ==> q i).

(*
Definition orP (p q : nat -> bool) (n : nat) : bool :=
  p n || q n.

Definition conjP (p q : nat -> bool) (n : nat) : bool :=
  p n && q n.

Definition implP (p q : nat -> bool) (n : nat) : bool :=
  p n ==> q n. *)

#[global] Instance orP_Proper {A} :
  Proper (`≐1` ==> `≐1` ==> `≐1`) (fun (p q : pred A) x => p x || q x).
Proof.
  intros f g Hfg f' g' Hfg' i; cbn.
  now rw Hfg Hfg'.
Qed.

#[global] Instance andP_Proper A :
  Proper (`≐1` ==> `≐1` ==> `≐1`) (fun (p q : pred A) x => p x && q x).
Proof.
  intros f g Hfg f' g' Hfg' i; cbn.
  now rw Hfg Hfg'.
Qed.

#[global] Instance implP_Proper {A} : Proper (`≐1` ==> `≐1` ==> `≐1`) (@predA A).
Proof.
  intros f g Hfg f' g' Hfg' i; rw /predA /=.
  now rw Hfg Hfg'.
Qed.

Lemma orPL (p q : nat -> bool) : predA p (fun x => p x || q x) ≐1 xpredT.
Proof.
  intros i. rw /predA /=.
  rw (ssrbool.implybE (p i)).
  destruct (p i) => //.
Qed.

Lemma orPR (p q : nat -> bool) i : q i -> (p i || q i).
Proof.
  intros hi. apply /orP. now right.
Qed.
