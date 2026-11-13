(* Distributed under the terms of the MIT license. *)
(** Heterogeneous callback results and observation order. *)
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import PartialFixpoint ObservedRecursion.

Definition observation_answer (b : bool) : Type := if b then bool else nat.
Definition observation_reference b : orec bool observation_answer (observation_answer b) :=
 match b as b return orec bool observation_answer (observation_answer b) with
 | true => o_rec false (fun number => o_ret (Nat.eqb number 2))
 | false => o_ret 2
 end.
Definition observation_root (b : bool) := if b then Some 11 else Some 7.
Definition observation_child (b : bool) := if b then None else Some 7.

Example observed_root_has_priority :
 observed_run observation_reference observation_root true ↦ (true,Some 11).
Proof.
 apply computational_pfix_graph_iff. unfold graph.
 cbn [observed_body observed_operation observation_reference observation_root
  orec_bind first_observation observation_answer].
 refine (@rec_graph bool (@observed_response bool observation_answer nat) _ true false _ (2,Some 7) _ _ _); constructor.
Qed.
Example observed_callee_is_retained :
 observed_run observation_reference observation_child true ↦ (true,Some 7).
Proof.
 apply computational_pfix_graph_iff. unfold graph.
 cbn [observed_body observed_operation observation_reference observation_child
  orec_bind first_observation observation_answer].
 refine (@rec_graph bool (@observed_response bool observation_answer nat) _ true false _ (2,Some 7) _ _ _); constructor.
Qed.
Example observed_absence_is_retained :
 observed_run observation_reference (fun _ => @None nat) true ↦ (true,None).
Proof.
 apply computational_pfix_graph_iff. unfold graph.
 cbn [observed_body observed_operation observation_reference
  orec_bind first_observation observation_answer].
 refine (@rec_graph bool (@observed_response bool observation_answer nat) _ true false _ (2,None) _ _ _); constructor.
Qed.
Example observation_preserves_reference_answer :
 graph observation_reference true true.
Proof.
 eapply observed_graph_sound.
 apply computational_pfix_graph_iff. exact observed_callee_is_retained.
Qed.
Definition observation_guard_reference request :=
 o_grd hTrue (fun _ => observation_reference request).
Example observations_preserve_guarded_execution :
 observed_run observation_guard_reference observation_child true ↦ (true,Some 7).
Proof.
 apply computational_pfix_graph_iff. unfold graph.
 cbn [observed_body observed_operation observation_guard_reference observation_reference
  observation_child orec_bind first_observation observation_answer].
 refine (@grd_graph bool (@observed_response bool observation_answer nat) _ true hTrue _ _ I _).
 refine (@rec_graph bool (@observed_response bool observation_answer nat) _ true false _
   (2,Some 7) _ _ _);repeat constructor.
Qed.
