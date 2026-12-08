(* Distributed under the terms of the MIT license. *)
(** Required captures and complete nonrecursive-mask obstructions.
    Raw syntax fixtures assert scope/dependency facts, not source typing. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedCapturePruning NestedCapturePruningTests
 NestedCaptureMinimality NestedCaptureNonrecursive.
Set Default Goal Selector "!".
Definition ncm_owner := (MPfile [], "recursive_owner").
Definition ncm_recursive := vass cp_name Sort.type0 cp_recursive_type.
Definition ncm_decision_accepts {A B : Type} (result : A + B) :=
 match result with inl _ => true | inr _ => false end.

Example ncm_transitive_capture_necessary other :
 capture_check cp_context [tRel 0] (fun _ => false) other -> capture_selected other 1.
Proof.
 intro valid. exact (capture_prune_least _ _ _ _ _ cp_retains_transitive_dependencies valid 1 eq_refl).
Qed.
Example ncm_unused_recursive_removed :
 ncm_decision_accepts (capture_prune_nonrecursive_decision ncm_owner
  [ncm_recursive;cp_type] [tRel 1] (fun _ => false) [false;true] eq_refl) = true.
Proof. reflexivity. Qed.
Example ncm_required_recursive_rejected :
 ncm_decision_accepts (capture_prune_nonrecursive_decision ncm_owner
  [ncm_recursive] [tRel 0] (fun _ => false) [true] eq_refl) = false.
Proof. reflexivity. Qed.
Example ncm_required_recursive_impossible other :
 capture_check [ncm_recursive] [tRel 0] (fun _ => false) other ->
 capture_only (capture_block_free ncm_owner) other [ncm_recursive] = false.
Proof.
 eapply (capture_prune_only_obstruction _ _ _ [true]); reflexivity.
Qed.
Example ncm_transitive_recursive_impossible other :
 capture_check [vass cp_name Sort.type0 (tRel 0);ncm_recursive] [tRel 0] (fun _ => false) other ->
 capture_only (capture_block_free ncm_owner) other [vass cp_name Sort.type0 (tRel 0);ncm_recursive] = false.
Proof.
 eapply (capture_prune_only_obstruction _ _ _ [true;true]); reflexivity.
Qed.
Example ncm_protected_recursive_impossible other :
 capture_check [ncm_recursive] [] (fun _ => true) other ->
 capture_only (capture_block_free ncm_owner) other [ncm_recursive] = false.
Proof.
 eapply (capture_prune_only_obstruction _ _ _ [true]); reflexivity.
Qed.
Example ncm_definition_body_checked :
 ncm_decision_accepts (capture_prune_nonrecursive_decision ncm_owner
  [vdef cp_name Sort.type0 cp_recursive_type (tSort Sort.type0)] [tRel 0]
  (fun _ => false) [true] eq_refl) = false.
Proof. reflexivity. Qed.
