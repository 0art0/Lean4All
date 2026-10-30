(** Compatibility with Equations' propositional no-confusion derivation.

    The discrimination relation remains in Prop. Equalities between proofs
    are stated on [Box] so their carrier is explicitly in Type. Derivation
    and dependent elimination use these registrations instead of the
    installed class, without modifying the Equations installation.

    Class and tactic interface adapted from Equations (Matthieu Sozeau and
    contributors), distributed under LGPL version 2.1. *)
From Equations Require Import Equations CoreTactics.
From MetaRocq.Utils Require Export MRSquash.

Class NoConfusionPackage (A : Type) := {
  NoConfusion : A -> A -> Prop;
  noConfusion : forall {a b}, NoConfusion a b -> a = b;
  noConfusion_inv : forall {a b}, a = b -> NoConfusion a b;
  noConfusion_sect : forall {a b} (e : NoConfusion a b), box (noConfusion_inv (noConfusion e)) = box e;
  noConfusion_retr : forall {a b} (e : a = b), box (noConfusion (noConfusion_inv e)) = box e;
}.
Definition apply_noConfusion {A} {noconf : NoConfusionPackage A}
    (p q : A) {B : p = q -> Type}
    (X : forall H : NoConfusion p q, B (noConfusion H)) (H : p = q) : B H :=
  @eq_rect (Box (p = q)) (box (noConfusion (noConfusion_inv H)))
    (fun b => B (unbox b)) (X (noConfusion_inv H)) (box H) (noConfusion_retr H).
(** Transport of a boxed reflexivity proof, without equality on a Prop carrier. *)
Lemma box_eq_transport {A : Type} {a b : A} (e : a = b) :
  eq_rect a (fun b => Box (a = b)) (box eq_refl) b e = box e.
Proof. destruct e; reflexivity. Defined.

Register NoConfusionPackage as equations.noconfusion.class.
Register apply_noConfusion as equations.depelim.apply_noConfusion.
(** Keep dependent-elimination motives in Type even when the obligation is
    propositional. Unboxing only occurs after the elimination is complete. *)
Ltac box_noconf_goal :=
  match goal with |- ?P => refine (unbox (_ : Box P)) end.

Ltac finish_boxed_noconf :=
  solve [repeat constructor | simpl_equations; repeat constructor].

Ltac solve_boxed_noconf_eq a b :=
  box_noconf_goal;
  destruct_sigma a; destruct_sigma b;
  destruct a; depelim b; simpl in * |-;
  on_last_hyp ltac:(fun id =>
    hnf in id; destruct_tele_eq id || depelim id);
  finish_boxed_noconf.

Ltac solve_boxed_noconf := simpl; intros;
  match goal with
  | [ H : @eq _ _ _ |- @eq (Box _) _ _ ] =>
    box_noconf_goal;
    on_last_hyp ltac:(fun id => destruct id);
    on_last_hyp ltac:(fun id => destruct_sigma id; depelim id);
    simpl; finish_boxed_noconf
  | [ H : @eq _ _ _ |- _ ] =>
    box_noconf_goal;
    on_last_hyp ltac:(fun id => destruct id);
    on_last_hyp ltac:(fun id => destruct_sigma id; destruct id);
    finish_boxed_noconf
  | [ e : ?R ?a ?b |- @eq (Box _) _ _ ] => solve_boxed_noconf_eq a b
  | [ |- @eq _ ?a ?b ] => solve_boxed_noconf_eq a b
  end.

Ltac Equations.Init.solve_noconf ::= solve_boxed_noconf.
Ltac Equations.Init.solve_noconf_hom ::= solve_boxed_noconf.

(** [noconf] also accepts propositional goals without using them as
    Type-valued motives. Restore the proposition after simplification. *)
Ltac boxed_noconf_core H :=
  block_goal; revert_until H; block_goal;
  on_last_hyp ltac:(fun H' => revert H');
  Equations.Prop.DepElim.simplify_dep_elim;
  intros_until_block; intros_until_block.

Ltac Equations.Prop.DepElim.noconf H ::=
  lazymatch goal with |- ?G => let s := type of G in
    lazymatch s with
    | Prop => box_noconf_goal; boxed_noconf_core H;
      try match goal with |- Box _ => apply box end
    | _ => boxed_noconf_core H
    end
  end.

Derive NoConfusion for unit bool nat option sum Datatypes.prod list sigT sig.
