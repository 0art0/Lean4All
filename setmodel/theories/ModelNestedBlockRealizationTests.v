(** * Regression for the generic block realization (milestone M5)

    The Box container of the Tree/Rose/Box target ([nft_families]),
    realized through [completed_block_realization]: the container is only
    known to pass [SupportedNestedSpec.nested_container], no hand-written
    template is used, and the copy correspondence [blocks_corr] is checked
    by computation plus one instance-stability step. *)
From Stdlib Require Import ssreflect Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint
 NestedFiniteTarget NestedFiniteTargetTests NestedRepeatedSpecializationTests NestedMutualSyntaxTests
 NestedMutualDeclarationsTests NestedMutualDeclarations SupportedNestedSpec ModelNestedBlockRealization.
Module ModelNestedBlockRealizationTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBlockRealization.ModelNestedBlockRealization Z C.
Import L.
Set Default Goal Selector "!".

Lemma box_nested_container : SupportedNestedSpec.nested_container nmd_parameter_block nmd_parameter_block.(ind_npars) = true.
Proof. reflexivity. Qed.

(** Field classification: a function field [nat -> C A] with a closed domain
    is a recursive Π field; [C A] itself is a recursive field; a closed type is
    a fixed field. *)
Example classify_pi_example :
 classify_field nm_target (fun _ => true) [] 1 0
   (tProd nm_name Sort.type0 Sort.type0 (tInd (mkInd nrs_target 0) [] [])
     (tInd (mkInd nm_target 0) [] [tRel 1])) =
 fk_pi nm_name Sort.type0 Sort.type0 (tInd (mkInd nrs_target 0) [] []) 0.
Proof. reflexivity. Qed.
Example classify_rec_example :
 classify_field nm_target (fun _ => true) [] 1 0 (tInd (mkInd nm_target 0) [] [tRel 0]) = fk_rec 0.
Proof. reflexivity. Qed.
Example classify_fixed_example :
 classify_field nm_target (fun _ => true) [] 1 0 (tInd (mkInd nrs_target 0) [] []) = fk_fixed.
Proof. reflexivity. Qed.

Section Completed.
Context {cf : checker_flags} (Σ : global_env) (wellformed : wf Σ) (modeled : env_model Σ)
 (declared : declared_minductive Σ nrs_target (finite_target nrs_target nft_families))
 (box_declared : declared_minductive Σ nm_target nmd_parameter_block)
 v (valid : satisfies v (global_ext_constraints (Σ,Monomorphic_ctx))).
Let completed := finite_completed Σ nrs_target v.

Lemma box_parameters : pars_fit (genv_of Σ.(declarations)) nmd_parameter_block (subst_instance_valuation [] v) [completed 1].
Proof.
 split; [exact ttS|]. split; [|exact ttS].
 exact (finite_completed_family_small Σ wellformed modeled nrs_target nft_families declared 1 _ eq_refl v valid).
Qed.
Lemma box_instance : consistent_instance_ext (Σ,Monomorphic_ctx) nmd_parameter_block.(ind_universes) [].
Proof. reflexivity. Qed.
Lemma box_blocks_corr : blocks_corr Σ nm_target nmd_parameter_block (fun _ => true)
 nrs_target (finite_target nrs_target nft_families) (finite_copy_list [2]) v [] [] [2] [completed 1] [].
Proof.
 intros [|[|b]] j found; cbn in found; try discriminate. inversion found; subst j.
 cbn. split; [|exact ttS]. split; [|exact ttS].
 exact (sym (finite_empty_instance_stable _ _ _ _ (genv_of_ok _))).
Qed.
Theorem completed_box_block_realization :
 completed 2 ≡ block_original Σ nm_target 0 [] v [completed 1].
Proof.
 exact (completed_block_realization Σ modeled nrs_target nft_families declared Monomorphic_ctx v valid
   nm_target nmd_parameter_block box_nested_container box_declared [] box_instance [2] [completed 1]
   eq_refl box_parameters 0 2 box_blocks_corr eq_refl).
Qed.
Theorem completed_box_block_small :
 block_original Σ nm_target 0 [] v [completed 1] ∈ 𝕍 (lvl (subst_instance_valuation [] v) Sort.type0).
Proof.
 destruct (nth_error (ind_bodies nmd_parameter_block) 0) as [body|] eqn:found; [|discriminate].
 have small := completed_block_small Σ wellformed modeled Monomorphic_ctx v valid
   nm_target nmd_parameter_block box_nested_container box_declared [] box_instance [completed 1]
   box_parameters 0 body found.
 injection found as <-. exact small.
Qed.
End Completed.
End ModelNestedBlockRealizationTests.
