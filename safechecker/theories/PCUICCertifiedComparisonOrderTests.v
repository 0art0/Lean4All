(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.SafeChecker Require Import PCUICCertifiedComparisonOrder.
Local Open Scope type_scope.

Section ExecutableOrder.
Context {cf : checker_flags} {Σ : global_env_ext}.

(** Follow a retained premise at each call. This checks kernel computation
    through the accessibility wrapper, rather than only its well-typedness. *)
Definition retained_left_depth : @certified_comparison cf Σ unit -> nat.
Proof.
  refine (@certified_comparison_rec cf Σ unit (fun _ => nat) _).
  intros [[left right] []] recurse.
  destruct (comparison_certificate_children left) as [|child rest] eqn:selected.
  - exact 0.
  - refine (S (recurse ((child, right), tt) _)).
    left. apply (comparison_certificate_child_smaller child left).
    unfold comparison_certificate_child. rewrite selected. now left.
Defined.

Definition order_test_binder : aname :=
  {| binder_name := nAnon; binder_relevance := Relevant |}.

Definition order_test_context :=
  [vass order_test_binder Sort.type1 (tSort Sort.type0)].

Context (p : projection).

Fixpoint nested_projection_certificate (n : nat) :
    { t : term & CC.whne Σ order_test_context t }.
Proof.
  destruct n as [|n].
  - exists (tRel 0).
    exact (CC.dn_whne_rel Σ order_test_context 0 eq_refl).
  - destruct (nested_projection_certificate n) as [t cert].
    exists (tProj p [] [] Sort.type0 t).
    exact (CC.dn_whne_proj Σ order_test_context p [] [] Sort.type0 t cert).
Defined.

Definition projection_comparison_task (n : nat) :
    @certified_comparison cf Σ unit :=
  let '(existT t cert) := nested_projection_certificate n in
  let packed := pack_comparison_certificate cert in ((packed, packed), tt).

Example retained_comparison_rec_computes_twelve_calls :
  retained_left_depth (projection_comparison_task 12) = 12.
Proof. reflexivity. Qed.

End ExecutableOrder.
