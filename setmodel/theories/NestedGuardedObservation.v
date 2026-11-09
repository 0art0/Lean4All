(* Distributed under the terms of the MIT license. *)
(** Forget administrative indices but preserve source membership constraints.
    Guards depend on the index/value, not on the recursive candidate. This
    permits shared auxiliary fibres for indexed source families without
    identifying their inhabitants. *)
From Stdlib Require Import ssreflect.
From MetaRocq.SetModel Require Import SetLogic NestedFixedPoint NestedObservationMutual.
Set Default Goal Selector "!".
Section Reindex.
Context {I J : Set} (observe : I -> J) (guard : nested_pred I).
Definition guarded_observation_pull (Q : nested_pred J) : nested_pred I :=
 fun i => guard i ∧ Q (observe i).
Definition guarded_observation_all (P : nested_pred I) : nested_pred J :=
 fun j => forall i, observe i ≡ j -> guard i -> P i.
Lemma guarded_observation_counit P :
 nested_le (guarded_observation_pull (guarded_observation_all P)) P.
Proof. intros i [valid all]. exact (all i (eqS_refl _) valid). Qed.
Context (F : nested_pred I -> nested_pred I) (G : nested_pred J -> nested_pred J)
 (Fmono : nested_mono F) (Gmono : nested_mono G)
 (commute : forall Q i, F (guarded_observation_pull Q) i ↔ guard i ∧ G Q (observe i)).
Lemma guarded_observation_lfp_forward :
 nested_le (nested_lfp F) (guarded_observation_pull (nested_lfp G)).
Proof.
 apply nested_lfp_least. intros i step.
 destruct (fstS (commute _ i) step) as [valid out]. split; [exact valid|].
 exact (nested_lfp_closed G Gmono _ out).
Qed.
Lemma guarded_observation_lfp_backward :
 nested_le (guarded_observation_pull (nested_lfp G)) (nested_lfp F).
Proof.
 intros i [valid h] P closed.
 refine ((h (guarded_observation_all P) _) i (eqS_refl _) valid).
 intros j step k same hk. apply closed.
 apply (Fmono _ _ (guarded_observation_counit P)).
 apply (sndS (commute _ k)). split; [exact hk|].
 exact (transpS (G (guarded_observation_all P)) (sym same) step).
Qed.
Theorem guarded_observation_lfp i : nested_lfp F i ↔ guard i ∧ nested_lfp G (observe i).
Proof. split; [exact (guarded_observation_lfp_forward i)|exact (guarded_observation_lfp_backward i)]. Qed.
End Reindex.
(** Derive commutation from a reconstruction map, rather than assume it. *)
Section Retraction.
Context {I J : Set} (observe : I -> J) (restore : J -> I)
 (guard : nested_pred I) (F : nested_pred I -> nested_pred I)
 (Fmono : nested_mono F)
 (guarded : forall P i, F P i -> guard i)
 (restores : forall i, guard i -> restore (observe i) ≡ i).
Definition guarded_retraction_operator (Q : nested_pred J) : nested_pred J :=
 fun j => F (guarded_observation_pull observe guard Q) (restore j).
Lemma guarded_retraction_mono : nested_mono guarded_retraction_operator.
Proof.
 intros P Q incl j step. refine (Fmono _ _ _ _ step).
 intros i [valid h]. split; [exact valid|exact (incl _ h)].
Qed.
Theorem guarded_retraction_lfp i :
 nested_lfp F i ↔ guard i ∧ nested_lfp guarded_retraction_operator (observe i).
Proof.
 apply (guarded_observation_lfp observe guard F guarded_retraction_operator Fmono guarded_retraction_mono).
 intros Q k. split.
 - intro step. have valid := guarded _ _ step. split; [exact valid|].
   exact (transpS (F (guarded_observation_pull observe guard Q)) (sym (restores k valid)) step).
 - intros [valid step]. exact (transpS (F (guarded_observation_pull observe guard Q)) (restores k valid) step).
Qed.
End Retraction.
Section Mutual.
Context {I S O : Set} (observe : S -> O) (guard : nested_pred S)
 (F : nested_pred I -> nested_pred S -> nested_pred I)
 (G : nested_pred I -> nested_pred S -> nested_pred S)
 (H : nested_pred I -> nested_pred O -> nested_pred O)
 (Fmono : forall X X' Y Y', nested_le X X' -> nested_le Y Y' -> nested_le (F X Y) (F X' Y'))
 (Gmono : forall X X' Y Y', nested_le X X' -> nested_le Y Y' -> nested_le (G X Y) (G X' Y'))
 (Hmono : forall X X' Y Y', nested_le X X' -> nested_le Y Y' -> nested_le (H X Y) (H X' Y'))
 (commute : forall X Y s, G X (guarded_observation_pull observe guard Y) s ↔ guard s ∧ H X Y (observe s)).
Definition guarded_observed_main X Y := F X (guarded_observation_pull observe guard Y).
Lemma guarded_observed_main_mono X X' Y Y' : nested_le X X' -> nested_le Y Y' ->
 nested_le (guarded_observed_main X Y) (guarded_observed_main X' Y').
Proof. intros xx yy. apply Fmono; [exact xx|intros s [valid h]; split; [exact valid|exact (yy _ h)]]. Qed.
Lemma guarded_observation_container X s :
 nested_container G X s ↔ guard s ∧ nested_container H X (observe s).
Proof.
 apply guarded_observation_lfp; [intros Y Y' yy; apply Gmono|intros Y Y' yy; apply Hmono|exact (commute X)];
 try exact yy; intros i h; exact h.
Qed.
Lemma guarded_observation_main_operator X i :
 nested_operator F G X i ↔ nested_operator guarded_observed_main H X i.
Proof.
 split; intro h; refine (Fmono _ _ _ _ (fun _ h => h) _ i h); intros s hs.
 - exact (fstS (guarded_observation_container X s) hs).
 - exact (sndS (guarded_observation_container X s) hs).
Qed.
Lemma guarded_observation_main i : nested_main F G i ↔ nested_main guarded_observed_main H i.
Proof.
 apply observation_operator_lfp; [exact (nested_operator_mono F G Fmono Gmono)|
 exact (nested_operator_mono guarded_observed_main H guarded_observed_main_mono Hmono)|
 exact guarded_observation_main_operator].
Qed.
Theorem guarded_observation_source_mutual i : nested_main F G i ↔ mutual_main guarded_observed_main H i.
Proof.
 split; intro h.
 - exact (fstS (nested_mutual_main _ _ guarded_observed_main_mono Hmono i) (fstS (guarded_observation_main i) h)).
 - exact (sndS (guarded_observation_main i) (sndS (nested_mutual_main _ _ guarded_observed_main_mono Hmono i) h)).
Qed.
Theorem guarded_observation_source_container_mutual s :
 specialized_container F G s ↔ guard s ∧ mutual_container guarded_observed_main H (observe s).
Proof.
 split.
 - intro h. destruct (fstS (guarded_observation_container (nested_main F G) s) h) as [valid inside].
   split; [exact valid|]. apply (fstS (nested_mutual_container _ _ guarded_observed_main_mono Hmono (observe s))).
   refine (nested_container_mono H Hmono _ _ _ _ inside).
   intros i hi. exact (fstS (guarded_observation_main i) hi).
 - intros [valid h]. apply (sndS (guarded_observation_container (nested_main F G) s)). split; [exact valid|].
   refine (nested_container_mono H Hmono _ _ _ _
     (sndS (nested_mutual_container _ _ guarded_observed_main_mono Hmono (observe s)) h)).
   intros i hi. exact (sndS (guarded_observation_main i) hi).
Qed.
End Mutual.
