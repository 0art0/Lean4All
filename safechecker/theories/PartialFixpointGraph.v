(* Distributed under the terms of the MIT license. *)
(** Compositional call-graph proofs for intermediate computations whose
    result type need not be one of the recursive request's response types. *)
From Partial Require Import Util Partial PFix.
From Equations Require Import Equations.
Set Default Goal Selector "!".

Section Graph.
Context {A : Type} {B : A -> Type} (f : forall a, orec A B (B a)).

Inductive orec_returns {C : Type} : orec A B C -> C -> Prop :=
| returns_ret x : orec_returns (o_ret x) x
| returns_guard (P : hProp) (k : P -> orec A B C) (result : C) (h : P) :
    orec_returns (k h) result -> orec_returns (o_grd P k) result
| returns_call (a : A) (k : B a -> orec A B C) (value : B a) (result : C) :
    graph f a value -> orec_returns (k value) result ->
    orec_returns (o_rec a k) result.

Derive Signature for orec_returns.

Lemma orec_graph_returns a (tree : orec A B (B a)) result :
 orec_graph f tree result -> orec_returns tree result.
Proof.
 intro execution. induction execution.
 - constructor.
 - econstructor. exact IHexecution.
 - econstructor; eassumption.
Qed.

Lemma orec_returns_graph a (tree : orec A B (B a)) result :
 orec_returns tree result -> orec_graph f tree result.
Proof.
 intro execution. induction execution.
 - exact (@ret_graph A B f a x).
 - eapply (@grd_graph A B f a); eassumption.
 - eapply (@rec_graph A B f a); eassumption.
Qed.

Lemma orec_returns_ret_inv {C} (x y : C) :
 orec_returns (o_ret x) y -> x = y.
Proof. intro execution. depelim execution. reflexivity. Qed.

Lemma orec_returns_call_inv {C} a (k : B a -> orec A B C) result :
 orec_returns (o_rec a k) result ->
 exists value, graph f a value /\ orec_returns (k value) result.
Proof. intro execution. depelim execution. eexists; split; eassumption. Qed.

Lemma orec_returns_bind {C D} (tree : orec A B C) (k : C -> orec A B D) x y :
 orec_returns tree x -> orec_returns (k x) y ->
 orec_returns (orec_bind tree k) y.
Proof.
 intros first. induction first; cbn; intro rest.
 - exact rest.
 - econstructor. apply IHfirst. exact rest.
 - econstructor; [exact H|]. apply IHfirst. exact rest.
Qed.

Lemma orec_returns_bind_inv {C D} (tree : orec A B C) (k : C -> orec A B D) y :
 orec_returns (orec_bind tree k) y ->
 exists x, orec_returns tree x /\ orec_returns (k x) y.
Proof.
 induction tree as [x | P next ih | a next ih]; cbn; intro execution.
 - exists x. split; [constructor|exact execution].
 - depelim execution.
   destruct (ih h execution) as [x [first last]].
   exists x. split; [econstructor; exact first|exact last].
 - depelim execution.
   destruct (ih value execution) as [x [first last]].
   exists x. split; [econstructor; eassumption|exact last].
Qed.

Lemma orec_returns_functional {C} (tree : orec A B C) x y :
 orec_returns tree x -> orec_returns tree y -> x = y.
Proof.
 intro first. induction first in y |- *; intro second; depelim second.
 - reflexivity.
 - assert (h = h0) as same by apply isprop. subst h0.
   apply IHfirst. exact second.
 - assert (value = value0) as same by (eapply graph_functional; eassumption).
   subst value0. apply IHfirst. exact second.
Qed.
End Graph.

Arguments returns_ret {A B f C} x.
Arguments returns_guard {A B f C} P k result h _.
Arguments returns_call {A B f C} a k value result _ _.
