(* Distributed under the terms of the MIT license. *)
(** Observation data are recovered from an actual recursive record. They are
    absent from the outer constructor encoding and cannot be recovered
    without the source constraint. *)
From Stdlib Require Import List ssreflect Lia.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedObservationRecovery.
Import ListNotations.
Module ModelNestedObservationRecoveryTests (Import Z : IZFU).
Include ModelNestedObservationRecovery.ModelNestedObservationRecovery Z.
Import L.
Set Default Goal Selector "!".
Definition record A payload := ⟨tag 0;enc [A;payload]⟩.
Definition assembly (_ : ZFSet) (_ : nat) (_ : ZFSet) (h : nat -> ZFSet -> ZFSet) := [h 0 ∅].
Definition observation (_ : ZFSet) (_ : nat) (values : list ZFSet) := dnth 0 (psnd (hd ∅ values)).
Definition domains (_ : ZFSet) (_ : nat) (_ : nat) (_ : ZFSet) := oneS.
Definition source_constraint := observation_node_constraint (fun _ => 1) assembly observation.
Lemma code_observation A payload : dnth 0 (psnd (record A payload)) ≡ A.
Proof.
 unfold record. refine (trans (fequal (dnth 0) (psnd_pair _ _)) _).
 exact (dnth_enc 0 [A;payload] ltac:(cbn;lia)).
Qed.
Example stored_child_admissible i c A payload : source_constraint i c A (fun _ _ => record A payload).
Proof.
 apply (sndS (observation_node_constraint_fields (fun _ => 1) assembly observation
   (fun _ _ _ _ => eq_refl) i c A (fun _ _ => record A payload))).
 exact (sym (code_observation A payload)).
Qed.
Example outer_encoding_does_not_store_observation i c A B h :
 observation_node assembly i c A h ≡ observation_node assembly i c B h.
Proof. reflexivity. Qed.
Lemma source_constraint_recovers_data_and_children i c c' A B h h' :
 source_constraint i c A h -> source_constraint i c' B h' ->
 observation_node assembly i c A h ≡ observation_node assembly i c' B h' ->
 c ≡ c' ∧ A ≡ B ∧ (forall p d, p < 1 -> d ∈ oneS -> h p d ≡ h' p d).
Proof.
 intros admissible admissible' equal.
 refine (observation_node_inj 1 (fun _ => 1) assembly observation domains
   (fun _ _ _ _ => eq_refl) i c c' A B h h' admissible admissible' _ equal).
 intros k data f f' fields p d hp hd. assert (p = 0) by lia. subst p.
 apply in_oneS in hd.
 exact (transpS (fun z => f 0 z ≡ f' 0 z) (sym hd) (fequal (List.hd ∅) fields)).
Qed.
End ModelNestedObservationRecoveryTests.
