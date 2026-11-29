(* Distributed under the terms of the MIT license. *)
(** Abort an optional comparison before a forbidden recursive request.
    Successful requests retain their original responses. An abort leaves the
    entire speculative computation, rather than supplying a fabricated response
    to its continuation. Every original finite execution has a guarded prefix,
    so this optimization requires no additional termination assumption. *)
From MetaRocq.Utils Require Import PartialFixpoint.
From Partial Require Import Util Partial PFix.
From Equations.Prop Require Import DepElim.
Set Default Goal Selector "!".

Module RequestGuard.
Section Guard.
Context {Q : Type} {R : Q -> Type}
  (body : forall q, orec Q R (R q)) (allowed : Q -> bool).
Definition response q := option (R q).

Fixpoint lift {X} (tree : orec Q R X) : orec Q response (option X) :=
  match tree with
  | o_ret x => o_ret (Some x)
  | o_grd P k => o_grd P (fun h => lift (k h))
  | o_rec q k => o_rec q (fun answer =>
      match answer with Some value => lift (k value) | None => o_ret None end)
  end.

Definition step q : orec Q response (response q) :=
  if allowed q then lift (body q) else o_ret None.
Definition run q := computational_pfix step q.

Lemma lift_progress a (tree : orec Q R (R a)) value :
  orec_graph body tree value ->
  exists answer, orec_graph step (lift tree) answer /\
    (answer = None \/ answer = Some value).
Proof.
  intro execution.
  induction execution.
  - exists (Some x). split; [constructor|now right].
  - destruct IHexecution as [answer [computed correct]].
    exists answer. split; [econstructor; exact computed|exact correct].
  - destruct (allowed x) eqn:permitted.
    + destruct IHexecution1 as [first [called first_correct]].
      assert (call : graph step x first).
      { unfold graph, step. rewrite permitted. exact called. }
      destruct first_correct as [-> | ->].
      * exists None. split; [|now left]. cbn [lift].
        eapply (@rec_graph Q response step a x _ None None); [exact call|constructor].
      * destruct IHexecution2 as [answer [computed correct]].
        exists answer. split; [|exact correct]. cbn [lift].
        eapply (@rec_graph Q response step a x _ (Some v) answer); [exact call|exact computed].
    + exists None. split; [|now left]. cbn [lift].
      eapply (@rec_graph Q response step a x _ None None); [|constructor].
      unfold step. rewrite permitted. constructor.
Qed.

Lemma lift_replay a (guarded : orec Q response (response a)) result :
  orec_graph step guarded result ->
  forall (original : orec Q R (R a)) value,
    guarded = lift original -> result = Some value ->
    orec_graph body original value.
Proof.
  intro execution. induction execution.
  all: intros original value same_tree same_value;
    destruct original as [old | P' k' | q' k']; cbn [lift] in same_tree;
    try discriminate.
  - injection same_tree as ->. injection same_value as ->. constructor.
  - depelim same_tree. econstructor. eapply IHexecution; [reflexivity|exact same_value].
  - depelim same_tree. destruct v as [v |].
    + assert (called : graph body x v).
      { destruct (allowed x) eqn:permitted.
        - eapply IHexecution1; [|reflexivity]. unfold step. rewrite permitted. reflexivity.
        - unfold step in execution1. rewrite permitted in execution1.
          depelim execution1. }
      eapply (@rec_graph Q R body a x _ v value); [exact called|].
      eapply IHexecution2; [reflexivity|exact same_value].
    + cbn in execution2. depelim execution2. discriminate.
Qed.

Theorem run_replays q value :
  run q ↦ Some value -> computational_pfix body q ↦ value.
Proof.
  intro computed. apply computational_pfix_graph_iff in computed.
  apply computational_pfix_graph_iff.
  unfold graph, step in computed.
  destruct (allowed q) eqn:permitted.
  - eapply lift_replay; [exact computed|reflexivity|reflexivity].
  - depelim computed.
Qed.

Theorem run_progress q value :
  computational_pfix body q ↦ value ->
  exists answer, run q ↦ answer /\ (answer = None \/ answer = Some value).
Proof.
  intro computed. apply computational_pfix_graph_iff in computed.
  destruct (allowed q) eqn:permitted.
  - destruct (lift_progress q (body q) value computed) as [answer [prefix correct]].
    exists answer. split; [|exact correct].
    apply computational_pfix_graph_iff. unfold graph, step.
    rewrite permitted. exact prefix.
  - exists None. split; [|now left].
    apply computational_pfix_graph_iff. unfold graph, step.
    rewrite permitted. constructor.
Qed.

Theorem run_success q value answer :
  computational_pfix body q ↦ value -> run q ↦ Some answer -> answer = value.
Proof.
  intros original succeeded.
  destruct (run_progress q value original) as [result [[ready computed] correct]].
  destruct succeeded as [_ accepted].
  pose proof (eq_trans (eq_sym (computed ready)) (accepted ready)) as same.
  destruct correct as [-> | ->]; [discriminate|now injection same].
Qed.
End Guard.
End RequestGuard.
