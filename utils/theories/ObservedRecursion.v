(* Distributed under the terms of the MIT license. *)
(** Observe recursive requests without changing their answers or branches.
    Observations are discovery data, not certificates for a shortcut. *)
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import PartialFixpoint.

Section Observation.
Context {A : Type} {B : A -> Type} {E : Type}.
Context (reference : forall a, orec A B (B a)) (inspect : A -> option E).

Definition first_observation (left right : option E) :=
 match left with Some x => Some x | None => right end.
Definition observed_response a := (B a * option E)%type.

Fixpoint observed_operation {C} (operation : orec A B C) :
 orec A observed_response (C * option E) :=
 match operation with
 | o_ret result => o_ret (result,None)
 | o_grd guard next => o_grd guard (fun witness => observed_operation (next witness))
 | o_rec request next => o_rec request (fun response =>
     orec_bind (observed_operation (next (fst response))) (fun remaining =>
       o_ret ((fst remaining),first_observation (snd response) (snd remaining))))
 end.

Definition observed_body a : orec A observed_response (observed_response a) :=
 orec_bind (observed_operation (reference a)) (fun result =>
  o_ret ((fst result),first_observation (inspect a) (snd result))).
Definition observed_run a := computational_pfix observed_body a.

Definition observation_post a (result : observed_response a) :=
 graph reference a (fst result).
Fixpoint observation_wp {C} (operation : orec A observed_response C)
 (Q : C -> Prop) : Prop :=
 match operation with
 | o_ret result => Q result
 | o_grd guard next => forall witness, observation_wp (next witness) Q
 | o_rec request next => True /\ forall response,
     observation_post request response -> observation_wp (next response) Q
 end.

Lemma observation_wp_mono C (operation : orec A observed_response C) P Q :
 observation_wp operation P -> (forall result, P result -> Q result) ->
 observation_wp operation Q.
Proof.
 induction operation as [result|guard next ih|request next ih]; cbn.
 - auto.
 - intros checked implies witness. eapply ih;[apply checked|exact implies].
 - intros [ready checked] implies. split;[exact ready|].
   intros response called. eapply ih;[exact (checked response called)|exact implies].
Qed.

Lemma observation_wp_bind C D (operation : orec A observed_response C)
 (next : C -> orec A observed_response D) Q :
 observation_wp operation (fun result => observation_wp (next result) Q) ->
 observation_wp (orec_bind operation next) Q.
Proof.
 induction operation as [result|guard continuation ih|request continuation ih]; cbn.
 - auto.
 - intros checked witness. apply ih,checked.
 - intros [ready checked]. split;[exact ready|]. intros response called.
   apply ih,checked,called.
Qed.

Lemma observed_operation_reconstruct C (operation : orec A B C) :
 observation_wp (observed_operation operation)
   (fun result => orec_returns reference operation (fst result)).
Proof.
 induction operation as [result|guard next ih|request next ih]; cbn.
 - constructor.
 - intros witness. eapply observation_wp_mono;[exact (ih witness)|].
   intros [result found] continuation. cbn in *. econstructor;exact continuation.
 - split;[exact I|]. intros [response found] called.
   apply observation_wp_bind.
   eapply observation_wp_mono;[apply ih|].
   intros [result remaining] continuation. cbn in *.
   econstructor;[exact called|exact continuation].
Qed.

Lemma observation_wp_step a (operation : orec A observed_response (observed_response a)) :
 observation_wp operation (observation_post a) ->
 @orec_ind_step A observed_response a (fun _ => True) observation_post operation.
Proof.
 induction operation as [result|guard next ih|request next ih]; cbn.
 - auto.
 - intros checked witness. apply ih,checked.
 - intros [ready checked]. split;[exact ready|].
   intros response called. apply ih,checked,called.
Qed.

Theorem observed_graph_sound a result found :
 graph observed_body a (result,found) -> graph reference a result.
Proof.
 intros execution. eapply (@funind_graph A observed_response observed_body (fun _ => True) observation_post a (result,found));
 [|exact I|exact execution].
 intros request ready. apply observation_wp_step.
 unfold observed_body. apply observation_wp_bind.
 eapply observation_wp_mono;[apply observed_operation_reconstruct|].
 intros [answer seen] reconstructed. cbn in *.
 apply orec_returns_graph. exact reconstructed.
Qed.

Lemma observed_body_returns a result found :
 orec_returns observed_body (observed_operation (reference a)) (result,found) ->
 graph observed_body a (result,first_observation (inspect a) found).
Proof.
 intros execution. apply orec_returns_graph. unfold observed_body.
 eapply orec_returns_bind;[exact execution|]. constructor.
Qed.

Lemma observed_operation_complete a (operation : orec A B (B a)) result :
 orec_graph reference operation result ->
 exists found, orec_returns observed_body (observed_operation operation) (result,found).
Proof.
 intros execution. induction execution.
 - exists None. constructor.
 - destruct IHexecution as [found traced]. exists found. econstructor;exact traced.
 - destruct IHexecution1 as [called callee], IHexecution2 as [remaining continuation].
   exists (first_observation (first_observation (inspect x) called) remaining).
   cbn. econstructor.
   + exact (observed_body_returns _ _ _ callee).
   + eapply orec_returns_bind;[exact continuation|]. constructor.
Qed.

Theorem observed_graph_complete a result : graph reference a result ->
 exists found, graph observed_body a (result,found).
Proof.
 intros execution. destruct (observed_operation_complete _ _ _ execution) as [found execution'].
 eexists. exact (observed_body_returns _ _ _ execution').
Qed.

Theorem observed_run_reference a result :
 (exists found, observed_run a ↦ (result,found)) <-> graph reference a result.
Proof.
 unfold observed_run. split.
 - intros [found execution]. apply computational_pfix_graph_iff in execution.
   exact (observed_graph_sound _ _ _ execution).
 - intros execution. destruct (observed_graph_complete _ _ execution) as [found execution'].
   exists found. now apply computational_pfix_graph_iff.
Qed.
End Observation.
