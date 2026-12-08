(* Distributed under the terms of the MIT license. *)
(** Replace source capture indices by their observations before mutualization.
    Observations need not be injective or surjective. The operator equation is
    the obligation to derive from source constructors; this module does not
    assume typing of a generated PCUIC block or context strengthening. *)
From MetaRocq.SetModel Require Import SetLogic NestedFixedPoint.
Set Default Goal Selector "!".

Section Reindex.
Context {I J : Set} (observe : I -> J).
Definition observation_pull (Q : nested_pred J) : nested_pred I := fun i => Q (observe i).
Definition observation_all (P : nested_pred I) : nested_pred J :=
 fun j => forall i, observe i ≡ j -> P i.
Lemma observation_all_counit P : nested_le (observation_pull (observation_all P)) P.
Proof. intros i h. exact (h i (eqS_refl _)). Qed.

Context (F : nested_pred I -> nested_pred I) (G : nested_pred J -> nested_pred J)
 (Fmono : nested_mono F) (Gmono : nested_mono G)
 (commute : forall Q i, F (observation_pull Q) i ↔ G Q (observe i)).

Lemma observation_lfp_forward : nested_le (nested_lfp F) (observation_pull (nested_lfp G)).
Proof.
 apply nested_lfp_least. intros i h.
 apply (nested_lfp_closed G Gmono).
 exact (fstS (commute _ i) h).
Qed.
Lemma observation_lfp_backward : nested_le (observation_pull (nested_lfp G)) (nested_lfp F).
Proof.
 intros i h P closed. refine ((h (observation_all P) _) i (eqS_refl _)).
 intros j step k same.
 assert (at_k : G (observation_all P) (observe k)).
 { exact (transpS (G (observation_all P)) (sym same) step). }
 apply closed. apply (Fmono _ _ (observation_all_counit P)).
 exact (sndS (commute _ k) at_k).
Qed.
Theorem observation_lfp i : nested_lfp F i ↔ nested_lfp G (observe i).
Proof. split; [exact (observation_lfp_forward i)|exact (observation_lfp_backward i)]. Qed.
End Reindex.

Lemma observation_operator_lfp {I : Set}
 (F G : nested_pred I -> nested_pred I)
 (Fmono : nested_mono F) (Gmono : nested_mono G)
 (same : forall P i, F P i ↔ G P i) i : nested_lfp F i ↔ nested_lfp G i.
Proof. exact (observation_lfp (fun i => i) F G Fmono Gmono same i). Qed.

Section Mutual.
Context {I S O : Set} (observe : S -> O)
 (F : nested_pred I -> nested_pred S -> nested_pred I)
 (G : nested_pred I -> nested_pred S -> nested_pred S)
 (H : nested_pred I -> nested_pred O -> nested_pred O)
 (Fmono : forall X X' Y Y', nested_le X X' -> nested_le Y Y' -> nested_le (F X Y) (F X' Y'))
 (Gmono : forall X X' Y Y', nested_le X X' -> nested_le Y Y' -> nested_le (G X Y) (G X' Y'))
 (Hmono : forall X X' Y Y', nested_le X X' -> nested_le Y Y' -> nested_le (H X Y) (H X' Y'))
 (commute : forall X Y s, G X (observation_pull observe Y) s ↔ H X Y (observe s)).
Definition observed_main_step X Y := F X (observation_pull observe Y).
Lemma observed_main_step_mono X X' Y Y' : nested_le X X' -> nested_le Y Y' ->
 nested_le (observed_main_step X Y) (observed_main_step X' Y').
Proof. intros xx yy. apply Fmono; [exact xx|intros s; apply yy]. Qed.
Lemma observation_container X s : nested_container G X s ↔ nested_container H X (observe s).
Proof.
 apply observation_lfp; [intros Y Y' yy; apply Gmono|intros Y Y' yy; apply Hmono|exact (commute X)];
 try exact yy; intros i h; exact h.
Qed.
Lemma observation_main_operator X i :
 nested_operator F G X i ↔ nested_operator observed_main_step H X i.
Proof.
 split; intro h.
 - refine (Fmono _ _ _ _ (fun _ h => h) _ i h).
   intros s hs. exact (fstS (observation_container X s) hs).
 - refine (Fmono _ _ _ _ (fun _ h => h) _ i h).
   intros s hs. exact (sndS (observation_container X s) hs).
Qed.
Lemma observation_main i : nested_main F G i ↔ nested_main observed_main_step H i.
Proof.
 apply observation_operator_lfp; [exact (nested_operator_mono F G Fmono Gmono)|
 exact (nested_operator_mono observed_main_step H observed_main_step_mono Hmono)|
 exact observation_main_operator].
Qed.
Theorem observation_source_mutual i : nested_main F G i ↔ mutual_main observed_main_step H i.
Proof.
 split; intro h.
 - apply (fstS (nested_mutual_main _ _ observed_main_step_mono Hmono i)).
   exact (fstS (observation_main i) h).
 - apply (sndS (observation_main i)).
   exact (sndS (nested_mutual_main _ _ observed_main_step_mono Hmono i) h).
Qed.
Theorem observation_source_container_mutual s :
 specialized_container F G s ↔ mutual_container observed_main_step H (observe s).
Proof.
 split; intro h.
 - apply (fstS (nested_mutual_container _ _ observed_main_step_mono Hmono (observe s))).
   apply (nested_container_mono H Hmono _ _ (fun i hi => fstS (observation_main i) hi)).
   exact (fstS (observation_container (nested_main F G) s) h).
 - apply (sndS (observation_container (nested_main F G) s)).
   apply (nested_container_mono H Hmono _ _ (fun i hi => sndS (observation_main i) hi)).
   exact (sndS (nested_mutual_container _ _ observed_main_step_mono Hmono (observe s)) h).
Qed.
End Mutual.
