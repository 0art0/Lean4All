(* Distributed under the terms of the MIT license. *)
(** Recursive calls change a discarded capture. The observation map is neither
    injective nor surjective; unreachable target indices may contain junk. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.SetModel Require Import SetLogic NestedFixedPoint NestedObservationMutual.
Set Default Goal Selector "!".
Definition observation_test_source (R : nested_pred ((nat * bool) * list nat)) (s : (nat * bool) * list nat) : SProp :=
 s.2 ≡ [] ∨ exS (list nat) (fun rest => s.2 ≡ s.1.1 :: rest ∧ R ((s.1.1,negb s.1.2),rest)).
Definition observation_test_target (R : nested_pred ((nat * bool) * list nat)) (s : (nat * bool) * list nat) : SProp :=
 if s.1.2 then TrueS else
 s.2 ≡ [] ∨ exS (list nat) (fun rest => s.2 ≡ s.1.1 :: rest ∧ R ((s.1.1,false),rest)).
Definition observation_test_map (s : (nat * bool) * list nat) := ((s.1.1,false),s.2).
Lemma observation_test_source_mono : nested_mono observation_test_source.
Proof.
 intros P Q incl s [empty|[rest[same children]]]; [now left|].
 right. exists rest. split; [exact same|exact (incl _ children)].
Qed.
Lemma observation_test_target_mono : nested_mono observation_test_target.
Proof.
 intros P Q incl [[n b] values]. destruct b; [intros h; exact h|].
 intros[empty|[rest[same children]]]; [now left|].
 right. exists rest. split; [exact same|exact (incl _ children)].
Qed.
Lemma observation_test_commutes Q s :
 observation_test_source (observation_pull observation_test_map Q) s ↔
 observation_test_target Q (observation_test_map s).
Proof. split; intro h; exact h. Qed.
Example observation_changing_capture n payload values :
 nested_lfp observation_test_source ((n,payload),values) ↔
 nested_lfp observation_test_target ((n,false),values).
Proof.
 exact (observation_lfp observation_test_map observation_test_source observation_test_target
 observation_test_source_mono observation_test_target_mono observation_test_commutes ((n,payload),values)).
Qed.
Example observation_unreachable_target n values :
 nested_lfp observation_test_target ((n,true),values).
Proof. apply (nested_lfp_closed _ observation_test_target_mono). exact ttS. Qed.
Example observation_payload_does_not_matter n values :
 nested_lfp observation_test_source ((n,true),values) ↔
 nested_lfp observation_test_source ((n,false),values).
Proof.
 split; intro h.
 - exact (sndS (observation_changing_capture n false values)
    (fstS (observation_changing_capture n true values) h)).
 - exact (sndS (observation_changing_capture n true values)
    (fstS (observation_changing_capture n false values) h)).
Qed.
Example observation_recursive_value n payload :
 nested_lfp observation_test_source ((n,payload),[n;n]).
Proof.
 apply (nested_lfp_closed _ observation_test_source_mono). right.
 exists [n]. split; [reflexivity|].
 apply (nested_lfp_closed _ observation_test_source_mono). right.
 exists []. split; [reflexivity|].
 apply (nested_lfp_closed _ observation_test_source_mono). left. reflexivity.
Qed.
