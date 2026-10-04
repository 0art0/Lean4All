(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Template Require Import Ast.
From Stdlib Require Import ssreflect ssrbool.

Definition decompose_app (t : term) :=
  match t with
  | tApp f l => (f, l)
  | _ => (t, [])
  end.

Lemma decompose_app_mkApps f l :
  ~~ isApp f -> decompose_app (mkApps f l) = (f, l).
Proof.
  intros Hf. rw /decompose_app.
  destruct l. simpl. destruct f; try discriminate; auto.
  remember (mkApps f (t :: l)) eqn:Heq. simpl in Heq.
  destruct f; simpl in *; subst; auto.
Qed.

Lemma atom_decompose_app t : ~~ isApp t -> decompose_app t = (t, []).
Proof. destruct t; simpl; congruence. Qed.

Lemma mkApps_mkApp u a v : mkApps (mkApp u a) v = mkApps u (a :: v).
Proof.
  induction v. simpl.
  destruct u; simpl; try reflexivity.
  intros. simpl.
  destruct u; simpl; try reflexivity.
  now rw -app_assoc.
Qed.

Lemma mkApps_app f args args' :
  mkApps (mkApps f args) args' = mkApps f (args ++ args').
Proof.
  destruct args, args'; cbn; try reflexivity.
  all: destruct f; cbn; try reflexivity.
  all: now rw ?app_nil_r -?app_assoc.
Qed.

Lemma mkApps_nil f : mkApps f [] = f.
Proof. reflexivity. Qed.
