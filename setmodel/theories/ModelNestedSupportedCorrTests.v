(* Distributed under the terms of the MIT license. *)
(** Regressions for the copy correspondence: rose/list, Box -> Tree and the
    Box copy of Box -> Rose -> Tree.  The specialization certificates are
    decided by computation and the realization theorems instantiate the
    generic [nested_compiled_block_realization]. *)
From Stdlib Require Import ssreflect Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetTheory SetLogic SupportedNestedSpec NestedMutualSyntax
 NestedMutualSyntaxTests NestedMutualDeclarations NestedMutualDeclarationsTests NestedMutualBoxTests
 NestedRepeatedSpecializationTests NestedSupportedTarget NestedSupportedTargetTests
 ModelNestedBlockRealization ModelNestedSupportedCorr.
Set Default Goal Selector "!".

(** The list container [list (A : Type) := nil | cons (a : A) (l : list A)]. *)
Definition nsc_list_cons := ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant (tRel 0))
 (ncv_argument nm_name Sort.type0 Sort.type0 (nfv_recursive 0 [tRel 1]) (ncv_result [tRel 2])).
Definition nsc_list_view :=
 {| nbv_name := "list"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("nil",ncv_result [tRel 0]);("cons",nsc_list_cons)] |}.
Definition nsc_list_block := nested_declaration_block nm_list.(inductive_mind) Monomorphic_ctx [nmd_parameter] [nsc_list_view] [].
Lemma nsc_list_container : nested_container nsc_list_block nsc_list_block.(ind_npars) = true.
Proof. reflexivity. Qed.
Lemma nsc_box_container : nested_container nmd_parameter_block nmd_parameter_block.(ind_npars) = true.
Proof. reflexivity. Qed.

Module ModelNestedSupportedCorrTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedSupportedCorr.ModelNestedSupportedCorr Z C.

(** Rose: the list copy (body 1 of [nmd_rose]) specializes [list] at [Tree]. *)
Definition nsc_rose_args := [tInd (mkInd nm_target 0) [] []].
Theorem nsc_rose_cert : nested_copy_certb nm_list.(inductive_mind) nsc_list_block (fun _ => true)
 nm_target nmd_rose (nst_copies 1) [1] nsc_rose_args [] = true.
Proof. vm_compute. reflexivity. Qed.
(** Box -> Tree: the Box copy (body 1 of [nmb_block]) specializes [Box] at [TreeM]. *)
Definition nsc_box_args := [nmb_family 0].
Theorem nsc_box_cert : nested_copy_certb nm_target nmd_parameter_block (fun _ => true)
 nmb_target nmb_block (nst_copies 1) [1] nsc_box_args [] = true.
Proof. vm_compute. reflexivity. Qed.
(** Box -> Rose -> Tree: the Box copy (body 2) specializes [Box] at the Rose
    copy (body 1), which is read by its fixed semantics. *)
Definition nsc_three_sel j := Nat.eqb j 2.
Definition nsc_three_args := [nrs_family 1].
Theorem nsc_three_cert : nested_copy_certb nm_target nmd_parameter_block (fun _ => true)
 nrs_target nrs_mutual nsc_three_sel [2] nsc_three_args [] = true.
Proof. vm_compute. reflexivity. Qed.
Theorem nsc_three_shape : block_shape nrs_target nrs_mutual nsc_three_sel.
Proof. apply (nested_compiled_target_block_shape _ _ _ _ _ _ nst_three_mvp). intros b h. apply Nat.eqb_eq in h. subst b. cbn. lia. Qed.


Section Realization.
Context {cf : checker_flags} (Σ : global_env) (wellformed : wf Σ) (modeled : env_model Σ)
 v (valid : satisfies v (global_ext_constraints (Σ,Monomorphic_ctx))).
Let g := genv_of Σ.(declarations).
Let w := subst_instance_valuation [] v.
Lemma nsc_instance md : md.(ind_universes) = Monomorphic_ctx -> consistent_instance_ext (Σ,Monomorphic_ctx) md.(ind_universes) [].
Proof. intros ->. reflexivity. Qed.

(** A family of a parameter-free compiled target as a container parameter. *)
Lemma nsc_target_parameter kt mt j body (declared_t : declared_minductive Σ kt mt) :
 mt.(ind_universes) = Monomorphic_ctx -> nth_error mt.(ind_bodies) j = Some body ->
 ind_informative body -> body.(ind_sort) = Sort.type0 -> mt.(ind_npars) = 0 -> mt.(ind_params) = [] ->
 pars_fit g nmd_parameter_block w (map (interp g w (penv g w mt [])) [tInd (mkInd kt j) [] []]).
Proof.
 intros mono found inform sort npars params.
 have small := block_family_small Σ modeled kt mt declared_t Monomorphic_ctx []
   (nsc_instance mt mono) v valid wellformed [] j body found inform
   ltac:(rw sort; reflexivity) ltac:(split; [rw npars; exact ttS|unfold ptel; rw params; exact ttS]).
 rw sort in small.
 split; [exact ttS|]. split; [|exact ttS]. cbn.
 refine (transpS (fun X => X ∈ _) _ small).
 unfold block_original. cbn.
 exact (sym (abstract_ind_stable _ _ Monomorphic_ctx [] v [] (genv_of_ok _) eq_refl)).
Qed.
(** Box -> Tree: the Box copy denotes [Box] at [TreeM]. *)
Theorem nsc_box_realization
 (declared_c : declared_minductive Σ nm_target nmd_parameter_block)
 (declared_t : declared_minductive Σ nmb_target nmb_block) :
 block_original Σ nmb_target 1 [] v [] ≡
 block_original Σ nm_target 0 [] v (map (interp g w (penv g w nmb_block [])) nsc_box_args).
Proof.
 have found : nth_error nmb_block.(ind_bodies) 0 = Some nmb_tree_body by reflexivity.
 have inform : ind_informative nmb_tree_body by (left; discriminate).
 have pars := nsc_target_parameter nmb_target nmb_block 0 nmb_tree_body declared_t eq_refl found
   inform eq_refl eq_refl eq_refl.
 have hp := nested_copy_parameters_of_args Σ nmd_parameter_block nmb_block [] [] v nsc_box_args []
   (is_assumption_context nmd_parameter_block.(ind_params) eq_refl) eq_refl eq_refl.
 have shc := nested_container_block_shape nm_target nmd_parameter_block (fun _ => true) nsc_box_container.
 have r := nested_compiled_block_realization Σ modeled nm_target nmd_parameter_block (fun _ => true)
   shc declared_c nmb_target nmb_block (nst_copies 1) nst_box_shape declared_t Monomorphic_ctx v valid []
   (nsc_instance nmd_parameter_block eq_refl) [] (nsc_instance nmb_block eq_refl) eq_refl [1] nsc_box_args _ [] eq_refl
   (hp cf) 0 1 nsc_box_cert.
 exact (r eq_refl pars eq_refl ltac:(split; exact ttS) eq_refl).
Qed.
(** Rose/list: the list copy denotes [list] at [Tree]. *)
Theorem nsc_rose_realization
 (declared_c : declared_minductive Σ nm_list.(inductive_mind) nsc_list_block)
 (declared_t : declared_minductive Σ nm_target nmd_rose) :
 block_original Σ nm_target 1 [] v [] ≡
 block_original Σ nm_list.(inductive_mind) 0 [] v (map (interp g w (penv g w nmd_rose [])) nsc_rose_args).
Proof.
 have found : nth_error nmd_rose.(ind_bodies) 0 = Some (nested_declaration_body nm_target [] 1 [] 0 nmd_tree_view) by reflexivity.
 have inform : ind_informative (nested_declaration_body nm_target [] 1 [] 0 nmd_tree_view) by (left; discriminate).
 have pars := nsc_target_parameter nm_target nmd_rose 0 (nested_declaration_body nm_target [] 1 [] 0 nmd_tree_view) declared_t eq_refl found
   inform eq_refl eq_refl eq_refl.
 have hp := nested_copy_parameters_of_args Σ nsc_list_block nmd_rose [] [] v nsc_rose_args []
   (is_assumption_context nsc_list_block.(ind_params) eq_refl) eq_refl eq_refl.
 have shc := nested_container_block_shape nm_list.(inductive_mind) nsc_list_block (fun _ => true) nsc_list_container.
 have r := nested_compiled_block_realization Σ modeled nm_list.(inductive_mind) nsc_list_block (fun _ => true)
   shc declared_c nm_target nmd_rose (nst_copies 1) nst_rose_shape declared_t Monomorphic_ctx v valid []
   (nsc_instance nsc_list_block eq_refl) [] (nsc_instance nmd_rose eq_refl) eq_refl [1] nsc_rose_args _ [] eq_refl
   (hp cf) 0 1 nsc_rose_cert.
 exact (r eq_refl pars eq_refl ltac:(split; exact ttS) eq_refl).
Qed.
(** Box -> Rose -> Tree: the Box copy denotes [Box] at the Rose copy. *)
Theorem nsc_three_box_realization
 (declared_c : declared_minductive Σ nm_target nmd_parameter_block)
 (declared_t : declared_minductive Σ nrs_target nrs_mutual) :
 block_original Σ nrs_target 2 [] v [] ≡
 block_original Σ nm_target 0 [] v (map (interp g w (penv g w nrs_mutual [])) nsc_three_args).
Proof.
 have found : nth_error nrs_mutual.(ind_bodies) 1 = Some (nested_declaration_body nrs_target [] 1 [] 1 nrs_copy_rose_view) by reflexivity.
 have inform : ind_informative (nested_declaration_body nrs_target [] 1 [] 1 nrs_copy_rose_view) by (left; discriminate).
 have pars := nsc_target_parameter nrs_target nrs_mutual 1 (nested_declaration_body nrs_target [] 1 [] 1 nrs_copy_rose_view) declared_t eq_refl found
   inform eq_refl eq_refl eq_refl.
 have hp := nested_copy_parameters_of_args Σ nmd_parameter_block nrs_mutual [] [] v nsc_three_args []
   (is_assumption_context nmd_parameter_block.(ind_params) eq_refl) eq_refl eq_refl.
 have shc := nested_container_block_shape nm_target nmd_parameter_block (fun _ => true) nsc_box_container.
 have r := nested_compiled_block_realization Σ modeled nm_target nmd_parameter_block (fun _ => true)
   shc declared_c nrs_target nrs_mutual nsc_three_sel nsc_three_shape declared_t Monomorphic_ctx v valid []
   (nsc_instance nmd_parameter_block eq_refl) [] (nsc_instance nrs_mutual eq_refl) eq_refl [2] nsc_three_args _ [] eq_refl
   (hp cf) 0 2 nsc_three_cert.
 exact (r eq_refl pars eq_refl ltac:(split; exact ttS) eq_refl).
Qed.
End Realization.
End ModelNestedSupportedCorrTests.
