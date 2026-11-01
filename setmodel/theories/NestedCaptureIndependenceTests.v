(* Distributed under the terms of the MIT license. *)
(** Independence and reduction regressions for scoped syntax. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICPositivityReduction PCUICOnFreeVars.
From MetaRocq.SetModel Require Import SupportedSpec NestedCapturePruning NestedCapturePruningTests
 NestedCaptureMinimalityTests NestedCaptureNonrecursive NestedCaptureIndependence NestedCaptureReduction.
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
