(* Distributed under the terms of the MIT license. *)
(** Observation data may be duplicated from recursive values. Such data need
    not occur as extra fields in the source encoding: a source constraint
    recovers it from the original constructor value. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedConstrainedFibres.
Module ModelNestedObservationRecovery (Import Z : IZFU).
Include ModelNestedConstrainedFibres.ModelNestedConstrainedFibres Z.
Import L.
Set Default Goal Selector "!".
Section Recovery.
Context (P : nat) (fields : nat -> nat)
 (assemble : ZFSet -> nat -> ZFSet -> (nat -> ZFSet -> ZFSet) -> list ZFSet)
 (observe : ZFSet -> nat -> list ZFSet -> ZFSet)
 (Dom : ZFSet -> nat -> nat -> ZFSet -> ZFSet)
 (lengths : forall i c nr h, #|assemble i c nr h| = fields c).
Definition observation_node i c nr h := ⟨tag c;enc (assemble i c nr h)⟩.
Definition observation_node_constraint i c nr h : SProp :=
 nr ≡ observe i c (dec (fields c) (psnd (observation_node i c nr h))).
Lemma observation_node_decode i c nr h :
 dec (fields c) (psnd (observation_node i c nr h)) ≡ assemble i c nr h.
Proof.
 unfold observation_node. refine (trans (fequal (dec (fields c)) (psnd_pair _ _)) _).
 rw -(lengths i c nr h). apply dec_enc.
Qed.
Lemma observation_node_constraint_fields i c nr h :
 observation_node_constraint i c nr h ↔ nr ≡ observe i c (assemble i c nr h).
Proof.
 have same := fequal (observe i c) (observation_node_decode i c nr h).
 split; intro ready; [exact (trans ready same)|exact (trans ready (sym same))].
Qed.
Lemma observation_node_inj i c c' nr nr' h h' :
 observation_node_constraint i c nr h -> observation_node_constraint i c' nr' h' ->
 (forall c nr h h', assemble i c nr h ≡ assemble i c nr h' ->
   forall p d, p < P -> d ∈ Dom i c p nr -> h p d ≡ h' p d) ->
 observation_node i c nr h ≡ observation_node i c' nr' h' ->
 c ≡ c' ∧ nr ≡ nr' ∧ (forall p d, p < P -> d ∈ Dom i c p nr -> h p d ≡ h' p d).
Proof.
 intros stored stored' children equal.
 destruct (pair_inj _ _ _ _ equal) as [ctors values]. destruct (tag_inj _ _ ctors).
 have data : nr ≡ nr' := trans stored (trans (fequal (fun x => observe i c (dec (fields c) (psnd x))) equal) (sym stored')).
 destruct data. split; [reflexivity|]. split; [reflexivity|].
 apply children. apply enc_inj; [now rw !lengths|exact values].
Qed.
End Recovery.
End ModelNestedObservationRecovery.
