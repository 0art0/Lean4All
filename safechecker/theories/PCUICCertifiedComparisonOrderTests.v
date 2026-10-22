(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.SafeChecker Require Import PCUICCertifiedComparisonOrder.
From Stdlib Require Import Lia.
Local Open Scope type_scope.

Section ExecutableOrder.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}.

(** Follow a retained premise at each call. This checks kernel computation
    through the accessibility wrapper, rather than only its well-typedness. *)
Definition retained_left_depth : @certified_comparison cf gc Σ unit -> nat.
Proof.
  refine (@certified_comparison_rec cf gc Σ unit (fun _ => nat) _).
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
    @certified_comparison cf gc Σ unit :=
  let '(existT t cert) := nested_projection_certificate n in
  let packed := pack_comparison_certificate cert in ((packed, packed), tt).

Example retained_comparison_rec_computes_twelve_calls :
  retained_left_depth (projection_comparison_task 12) = 12.
Proof. reflexivity. Qed.

(** Traversal may replace one request with several children, as a singleton
    guard does. The same accessibility prefix computes across those splits. *)
Definition retained_forest_nodes : list (@comparison_certificate cf gc Σ) -> nat.
Proof.
  refine (@Init.Wf.Fix _ comparison_forest_lt
    (Acc_intro_generator 1000 comparison_forest_well_founded) (fun _ => nat) _).
  intros forest recurse. destruct forest as [|certificate rest].
  - exact 0.
  - refine (S (recurse (comparison_certificate_children certificate ++ rest) _)).
    unfold comparison_forest_lt. cbn [comparison_forest_size].
    rewrite comparison_forest_size_app.
    pose proof (comparison_certificate_children_size certificate). lia.
Defined.

Definition branching_certificate_forest : list (@comparison_certificate cf gc Σ) :=
  [pack_comparison_certificate
    (CC.dn_red_step Σ [] _ (tRel 0) (tRel 0)
      (CC.dn_beta Σ [] order_test_binder Sort.type0 Sort.type0
        (tSort Sort.type0) (tSort Sort.type0)
        order_test_binder Sort.type0 Sort.type0 (tSort Sort.type0) (tSort Sort.type0)
        (tRel 0) (tRel 0))
      (CC.dn_red_refl Σ [] (tRel 0)))].

Example retained_forest_rec_computes_both_children :
  retained_forest_nodes branching_certificate_forest = 3.
Proof. reflexivity. Qed.

End ExecutableOrder.
