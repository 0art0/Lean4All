(* Distributed under the terms of the MIT license. *)
From Partial Require Util Partial PFix.
From Stdlib Require Init.Wf.
From Equations Require Equations.
From MetaRocq.Utils Require MRNoConfusion.

Local Unset Allow StrictProp.

(** * PartialFixpoint *)
(** * Executable accessibility for partial fixed points

    The library's [pfix] uses [wf_partial], whose accessibility proof starts
    with the opaque lemma [partial_lt_acc]. Extraction erases this proof, but
    Rocq reduction gets stuck on it even for a nonrecursive body.

    Wrap the same well-founded relation with [Acc_intro_generator], as the
    kernel's loop checker does. A depth of 1000 supplies a transparent prefix
    of 2^1000 - 1 accessibility constructors without inspecting the underlying
    proof. This is a reduction optimization, not a bound on the algorithm:
    extraction erases the wrapper, and the full well-founded proof remains
    available after the prefix. In-kernel reduction beyond the prefix can
    still encounter the underlying opaque proof.

    The body and graph are those of [Partial.PFix]; only the accessibility
    argument to [Fix] changes. *)
Import Util Partial PFix.
Import Init.Wf.

Definition computational_wf {A B} (f : forall x : A, orec A B (B x)) :
    well_founded (fun x y : { x | domain f x } => partial_lt f (proj1_sig x) (proj1_sig y)) :=
  Acc_intro_generator 1000 (wf_partial f).

Definition computational_image {A B} (f : forall x : A, orec A B (B x))
    (a : A) (h : domain f a) : oimage f (f a) :=
  @Fix ({ x | domain f x }) _ (computational_wf f)
    (fun x => oimage f (f (proj1_sig x)))
    (fun x recurse =>
      orec_inst f (f (proj1_sig x)) (proj2_sig x) (proj2_sig x)
        (fun _ edge => edge)
        (fun y hy edge => recurse (exist _ y hy) edge))
    (exist _ a h).

Definition computational_pfix {A B} (f : forall x : A, orec A B (B x))
    (a : A) : partial (B a) :=
  guarded (mkprop (domain f a))
    (fun h => proj1_sig (computational_image f a h)).

Lemma computational_pfix_graph {A B} (f : forall x : A, orec A B (B x)) a
    (h : defined (computational_pfix f a)) :
  graph f a (value (computational_pfix f a) h).
Proof. exact (proj2_sig (computational_image f a h)). Qed.

(** A graph execution and an observed value of the executable adapter
    describe the same computation. Consumers need not unfold its domain. *)
Lemma computational_pfix_graph_iff {A B} (f : forall x : A, orec A B (B x)) a result :
  graph f a result <-> computational_pfix f a ↦ result.
Proof.
  split.
  - intro execution. split; [exists result; exact execution|].
    intro h. eapply graph_functional; [apply computational_pfix_graph|exact execution].
  - intros [h computed]. rewrite <- (computed h). apply computational_pfix_graph.
Qed.

(** The executable adapter satisfies the library fixed point's graph. *)
Lemma computational_pfix_equiv {A B} (f : forall x : A, orec A B (B x)) a :
  computational_pfix f a ≈ pfix f a.
Proof.
  split.
  - reflexivity.
  - intros h h'. apply (graph_functional f a).
    + exact (computational_pfix_graph f a h).
    + exact (pfix_graph _ _ f a h').
Qed.

(** * PartialFixpointGraph *)
(** Compositional call-graph proofs for intermediate computations whose
    result type need not be one of the recursive request's response types. *)
Import Util Partial PFix.
Import Equations.
Import MRNoConfusion.

Derive NoConfusion NoConfusionHom for orec.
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
Proof.
 intro execution.
 refine (match execution in orec_returns tree y return
           match tree with o_ret x => x = y | _ => True end
         with returns_ret _ => eq_refl | _ => I end).
Qed.

Lemma orec_returns_guard_inv {C} (P : hProp) (k : P -> orec A B C) result :
 orec_returns (o_grd P k) result -> ProofPair P (fun h => orec_returns (k h) result).
Proof.
 intro execution.
 refine (match execution in orec_returns tree result return
           match tree with
           | o_grd P k => ProofPair P (fun h => orec_returns (k h) result)
           | _ => True
           end
         with returns_guard _ _ _ p hp => proof_pair p hp | _ => I end).
Qed.

Lemma orec_returns_call_inv {C} a (k : B a -> orec A B C) result :
 orec_returns (o_rec a k) result ->
 exists value, graph f a value /\ orec_returns (k value) result.
Proof.
 intro execution.
 refine (match execution in orec_returns tree result return
           match tree with
           | o_rec a k => exists v, graph f a v /\ orec_returns (k v) result
           | _ => True
           end
         with returns_call _ _ v _ hv hr => ex_intro _ v (conj hv hr) | _ => I end).
Qed.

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
 - destruct (orec_returns_guard_inv P _ _ execution) as [h execution'].
   destruct (ih h execution') as [x [first last]].
   exists x. split; [econstructor; exact first|exact last].
 - destruct (orec_returns_call_inv a _ _ execution) as [value [sub execution']].
   destruct (ih value execution') as [x [first last]].
   exists x. split; [econstructor; eassumption|exact last].
Qed.

End Graph.

Arguments returns_ret {A B f C} x.
Arguments returns_guard {A B f C} P k result h _.
Arguments returns_call {A B f C} a k value result _ _.
