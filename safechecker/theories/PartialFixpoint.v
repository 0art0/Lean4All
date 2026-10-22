(* Distributed under the terms of the MIT license. *)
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
From Partial Require Import Util Partial PFix.
From Stdlib Require Import Init.Wf.

Definition computational_wf {A B} (f : forall x : A, orec A B (B x)) :
    well_founded (fun x y : Init.sigma (fun x => domain f x) => partial_lt f (Init.pr1 x) (Init.pr1 y)) :=
  Acc_intro_generator 1000 (wf_partial f).

Definition computational_image {A B} (f : forall x : A, orec A B (B x))
    (a : A) (h : domain f a) : oimage f (f a) :=
  @Fix (Init.sigma (fun x => domain f x)) _ (computational_wf f)
    (fun x => oimage f (f (Init.pr1 x)))
    (fun x recurse =>
      orec_inst f (f (Init.pr1 x)) (Init.pr2 x) (Init.pr2 x)
        (fun _ edge => edge)
        (fun y hy edge => recurse (Init.sigmaI _ y hy) edge))
    (Init.sigmaI _ a h).

Definition computational_pfix {A B} (f : forall x : A, orec A B (B x))
    (a : A) : partial (B a) :=
  guarded (mkprop (domain f a) (domain_prop f a))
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
