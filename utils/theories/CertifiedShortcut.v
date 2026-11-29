(* Distributed under the terms of the MIT license. *)
(** A shortcut may answer a recursive request only with an answer already in
    the reference graph. This changes the execution strategy, not the graph's
    mathematical meaning. The proposal computation never calls this runner. *)
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import PartialFixpoint.

Section Shortcut.
Context {A : Type} {B : A -> Type}.
Context (reference : forall a, orec A B (B a)).
Context (proposal : forall a, partial (option (B a))).
Context (selected : A -> bool).

Definition shortcut_body a : orec A B (B a) :=
 if selected a then o_grd (defined (proposal a)) (fun witness =>
  match value (proposal a) witness with
  | Some result => o_ret result
  | None => reference a
  end) else reference a.
Definition shortcut_run a := computational_pfix shortcut_body a.

Definition proposal_sound := forall a result,
 proposal a ↦ Some result -> graph reference a result.
Definition proposal_total := forall a, defined (proposal a).

Lemma shortcut_graph_view (f : forall a, orec A B (B a)) a
 (operation : orec A B (B a)) result : orec_graph f operation result ->
 match operation with
 | o_ret value => value = result
 | o_grd guard next => exists witness, orec_graph f (next witness) result
 | o_rec request next => exists response,
     graph f request response /\ orec_graph f (next response) result
 end.
Proof. intros execution. destruct execution; cbn; eauto. Qed.

Lemma shortcut_unwrap : proposal_sound -> forall a result,
 orec_graph reference (shortcut_body a) result -> graph reference a result.
Proof.
 intros sound a result execution.
 unfold shortcut_body in execution. destruct (selected a) eqn:enabled; [|exact execution].
 apply shortcut_graph_view in execution.
 destruct execution as [witness execution].
 destruct (value (proposal a) witness) as [answer|] eqn:computed.
 - apply shortcut_graph_view in execution. subst result.
   apply sound. split; [exact witness|]. intros other.
   rewrite (isprop (defined (proposal a)) other witness). exact computed.
 - exact execution.
Qed.

Lemma shortcut_graph_sound : proposal_sound -> forall a result,
 graph shortcut_body a result -> graph reference a result.
Proof.
 intros sound a result execution.
 assert (replay : forall a (operation : orec A B (B a)) result,
   orec_graph shortcut_body operation result -> orec_graph reference operation result).
 { intros root operation answer traced. induction traced.
   - constructor.
   - econstructor. exact IHtraced.
   - econstructor; [eapply shortcut_unwrap; eassumption|exact IHtraced2]. }
 apply shortcut_unwrap; [exact sound|]. now apply replay.
Qed.

Lemma shortcut_wrap : proposal_sound -> proposal_total -> forall a result,
 graph reference a result -> orec_graph shortcut_body (reference a) result ->
 graph shortcut_body a result.
Proof.
 intros sound total a result original replay.
 unfold graph,shortcut_body. destruct (selected a) eqn:enabled; [|exact replay].
 eapply grd_graph with (h := total a).
 destruct (value (proposal a) (total a)) as [answer|] eqn:computed.
 - assert (other : graph reference a answer).
   { apply sound. split; [exact (total a)|]. intros witness.
     rewrite (isprop (defined (proposal a)) witness (total a)). exact computed. }
   pose proof (graph_functional reference a _ _ original other) as same.
   subst answer. constructor.
 - exact replay.
Qed.

Lemma shortcut_graph_complete : proposal_sound -> proposal_total -> forall a result,
 graph reference a result -> graph shortcut_body a result.
Proof.
 intros sound total a result execution.
 assert (replay : forall a (operation : orec A B (B a)) result,
   orec_graph reference operation result -> orec_graph shortcut_body operation result).
 { intros root operation answer traced. induction traced.
   - constructor.
   - econstructor. exact IHtraced.
   - econstructor; [eapply shortcut_wrap; eassumption|exact IHtraced2]. }
 apply shortcut_wrap; [exact sound|exact total|exact execution|]. now apply replay.
Qed.

Theorem shortcut_run_reference : proposal_sound -> proposal_total -> forall a result,
 shortcut_run a ↦ result <-> graph reference a result.
Proof.
 intros sound total a result. unfold shortcut_run.
 rewrite <- computational_pfix_graph_iff. split.
 - apply shortcut_graph_sound; exact sound.
 - apply shortcut_graph_complete; assumption.
Qed.
End Shortcut.
