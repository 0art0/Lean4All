(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import Bool.
From MetaRocq.Utils Require Import MRPrelude.
From Stdlib Require Import ssreflect.
From Equations Require Import Equations.

(** * Notion of reflection for Type-based properties *)

Local Unset Allow StrictProp.

Inductive reflectT (A : Type) : bool -> Type :=
| ReflectT : A -> reflectT A true
| ReflectF : (A -> False) -> reflectT A false.

Lemma reflectT_reflect (A : Prop) b : reflectT (Box A) b -> reflect A b.
Proof.
  intros [p | not_p]; constructor.
  - exact (unbox p).
  - intros p. exact (not_p (box p)).
Qed.

Lemma reflect_reflectT (A : Prop) b : reflect A b -> reflectT (Box A) b.
Proof.
  intros [p | not_p]; constructor.
  - exact (box p).
  - intros p. exact (not_p (unbox p)).
Qed.

Lemma equiv_reflectT P (b : bool) : (P -> b) -> (b -> P) -> reflectT P b.
Proof.
  intros. destruct b; constructor; auto.
  intros p; specialize (H p). discriminate.
Qed.

Lemma elimT {T} {b} : reflectT T b -> b -> T.
Proof. intros [] => //. Qed.
Coercion elimT : reflectT >-> Funclass.

Lemma introT {T} {b} : reflectT T b -> T -> b.
Proof. intros [] => //. Qed.

Lemma reflectT_and {P Q p q} :
  reflectT P p -> reflectT Q q -> reflectT (P * Q) (p && q).
Proof.
  intros [hp | hp] [hq | hq]; constructor.
  - exact (hp, hq).
  - intros [_ h]. exact (hq h).
  - intros [h _]. exact (hp h).
  - intros [h _]. exact (hp h).
Qed.

Hint View for move/ introT|2.

Lemma reflectT_change_left P Q p :
  CRelationClasses.iffT P Q -> reflectT P p -> reflectT Q p.
Proof.
  intros [] []; constructor; auto.
Qed.

Lemma reflectT_subrelation {A} {R} {r : A -> A -> bool} :
  (forall x y, reflectT (R x y) (r x y)) ->
  CRelationClasses.subrelation R (fun x y => Box (r x y)).
Proof.
  intros hr x y h. exact (box (introT (hr x y) h)).
Qed.

Lemma reflectT_subrelation' {A} {R} {r : A -> A -> bool} :
  (forall x y, reflectT (R x y) (r x y)) ->
  CRelationClasses.subrelation (fun x y => Box (r x y)) R.
Proof.
  intros hr x y h. exact (elimT (hr x y) (unbox h)).
Qed.

Lemma reflectT_pred {A} {p : A -> bool} : forall x, reflectT (Box (p x)) (p x).
Proof.
  intros x. apply equiv_reflectT; [apply unbox | apply box].
Qed.

Lemma reflectT_pred2 {A B} {p : A -> B -> bool} : forall x y, reflectT (Box (p x y)) (p x y).
Proof.
  intros x. exact (@reflectT_pred B (p x)).
Qed.

Inductive reflect_opt (PN PS : Prop) : option bool -> Prop :=
  | ReflectNone : PN -> reflect_opt PN PS None
  | ReflectSomeT : PS -> reflect_opt PN PS (Some true)
  | ReflectSomeF : ~ PS -> reflect_opt PN PS (Some false).
