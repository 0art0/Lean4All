(* Distributed under the terms of the MIT license. *)
(** Independence and reduction regressions for scoped syntax. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICPositivityReduction PCUICOnFreeVars PCUICSigmaCalculus.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SupportedSpec NestedCapturePruning NestedCapturePruningTests
 NestedCaptureMinimality NestedCaptureMinimalityTests NestedCaptureNonrecursive NestedCaptureIndependence NestedCaptureReduction NestedCaptureZeta.
Set Default Goal Selector "!".
Definition nci_context := [ncm_recursive; cp_type].
Definition nci_container := mkInd (MPfile [], "capture_container") 0.
Definition nci_arguments := [cp_recursive_type; tRel 1].
Definition nci_field := tInd nci_container [] nci_arguments.
Definition nci_beta :=
 tApp cp_name Sort.type0 Sort.type0 (tSort Sort.type0) (tSort Sort.type0)
  (tLambda cp_name Sort.type0 Sort.type0 (tSort Sort.type0) (tSort Sort.type0)
   (tInd nci_container [] [cp_recursive_type; tRel 2])) (tSort Sort.type0).
Lemma nci_assumptions : All (fun d => d.(decl_body) = None) nci_context.
Proof. repeat constructor. Qed.
Example nci_direct_independent :
 rec_args_ok ncm_owner [] (List.rev nci_context ++ [vass cp_name Sort.type0 nci_field]).
Proof. reflexivity. Qed.
Example nci_rejects_recursive_dependency :
 rec_args_ok ncm_owner [] (List.rev nci_context ++
  [vass cp_name Sort.type0 (tInd nci_container [] [cp_recursive_type;tRel 0])]) = false.
Proof. reflexivity. Qed.
Example nci_capture : capture_prune nci_context nci_arguments (fun _ => false) = Some [false;true].
Proof. reflexivity. Qed.
Example nci_nonrecursive :
 All (fun d => capture_block_free ncm_owner d) (capture_context [false;true] nci_context).
Proof.
 exact (capture_rec_args_opening_nonrecursive ncm_owner nci_context cp_name Sort.type0
  nci_container [] nci_arguments [false;true]
  nci_assumptions eq_refl eq_refl nci_direct_independent nci_capture).
Qed.
Lemma nci_beta_reduction Σ : positivity_reduction Σ nci_context nci_beta nci_field.
Proof.
 eapply pos_red_step; [apply pos_beta|]. cbn. apply pos_red_refl.
Qed.
Example nci_reduced_nonrecursive (Σ : global_env_ext) :
 All (fun d => capture_block_free ncm_owner d) (capture_context [false;true] nci_context).
Proof.
 exact (capture_rec_args_reduced_opening_nonrecursive Σ ncm_owner nci_context cp_name Sort.type0
  nci_beta nci_container [] nci_arguments [false;true]
  nci_assumptions eq_refl eq_refl eq_refl
  (nci_beta_reduction Σ) nci_capture).
Qed.
Example nci_beta_support (Σ : global_env_ext) :
 on_free_vars (capture_selected [false;true]) nci_field.
Proof.
 exact (capture_support_reduction Σ _ _ _ (nci_beta_reduction Σ) (capture_selected [false;true]) eq_refl).
Qed.

(** Raw capture feasibility is not invariant under positivity reduction. The
    dead let is a type parameter after a recursive constructor field. *)
Definition nci_dead_parameter :=
 tLetIn cp_name Sort.type0 (tRel 0) cp_recursive_type cp_recursive_type
   (tSort Sort.type0).
Example nci_dead_parameter_capture :
 capture_prune [ncm_recursive] [nci_dead_parameter] (fun _ => false) = Some [true].
Proof. reflexivity. Qed.
Example nci_dead_parameter_obstruction other :
 capture_check [ncm_recursive] [nci_dead_parameter] (fun _ => false) other ->
 capture_only (capture_block_free ncm_owner) other [ncm_recursive] = false.
Proof. eapply (capture_prune_only_obstruction _ _ _ [true]); reflexivity. Qed.
Example nci_dead_parameter_step Σ :
 positivity_step Σ [ncm_recursive] nci_dead_parameter cp_recursive_type.
Proof. apply pos_zeta. Qed.
Example nci_dead_parameter_reduced_capture :
 capture_prune [ncm_recursive] [cp_recursive_type] (fun _ => false) = Some [false].
Proof. reflexivity. Qed.
Example nci_dead_parameter_reduced_nonrecursive :
 All (fun d => capture_block_free ncm_owner d)
   (capture_context [false] [ncm_recursive]).
Proof. constructor. Qed.
Example nci_dead_parameter_restored_up_to_reduction Σ :
 All2 (fun original compiled =>
   (closedn (capture_count [false]) compiled *
    positivity_reduction Σ [ncm_recursive] original
      (rename (capture_up [false]) compiled))%type)
   [nci_dead_parameter] (map (capture_term [false]) [cp_recursive_type]).
Proof.
 apply (capture_prune_reducts_restore Σ [ncm_recursive]
   [nci_dead_parameter] [cp_recursive_type] (fun _ => false) [false]); [|reflexivity].
 constructor; [|constructor]. eapply pos_red_step; [apply pos_zeta|apply pos_red_refl].
Qed.

(** The model-facing pass computes the certificate; no caller supplies a
    reduction or normalization premise for the accepted dead-let example. *)
Definition nci_automatic_capture := capture_type_plan_total [ncm_recursive]
 [nci_dead_parameter] (fun _ => false) eq_refl eq_refl.
Example nci_automatic_capture_drops_recursive_local :
 ctp_mask _ _ _ nci_automatic_capture = [false].
Proof. reflexivity. Qed.
Example nci_automatic_capture_is_nonrecursive :
 All (fun d => capture_block_free ncm_owner d)
   (capture_context (ctp_mask _ _ _ nci_automatic_capture) [ncm_recursive]).
Proof. constructor. Qed.
Definition nci_nested_dead_parameter :=
 tLetIn cp_name Sort.type0 (tRel 0) cp_recursive_type nci_dead_parameter (tSort Sort.type0).
Example nci_nested_lets_drop_recursive_local :
 capture_type_prune [ncm_recursive] [nci_nested_dead_parameter] (fun _ => false) = Some [false].
Proof. reflexivity. Qed.
Example nci_used_local_remains :
 capture_type_prune cp_context
 [tLetIn cp_name (Sort.super Sort.type0) (tRel 1) (tSort Sort.type0)
   (tRel 0) (tSort Sort.type0)] (fun _ => false) = Some [false;true;false].
Proof. reflexivity. Qed.
Example nci_proof_body_unchanged :
 capture_type_zeta (tLetIn cp_name Sort.sSProp (tRel 0) (tRel 1) (tRel 0) (tRel 2)) =
   tLetIn cp_name Sort.sSProp (tRel 0) (tRel 1) (tRel 0) (tRel 2).
Proof. reflexivity. Qed.
Example nci_protected_local_remains :
 capture_type_prune [ncm_recursive] [nci_dead_parameter] (fun _ => true) = Some [true].
Proof. reflexivity. Qed.
