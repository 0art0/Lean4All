(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetTheory ModelNestedFiniteTarget NestedFiniteTarget
 NestedFiniteTargetTests NestedFiniteTargetReading NestedRepeatedSpecializationTests
 NestedMutualDeclarationsTests NestedMutualSyntaxTests.
From Stdlib Require Import ssreflect.
Module ModelNestedFiniteTargetTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedFiniteTarget.ModelNestedFiniteTarget Z C.
Set Default Goal Selector "!".
(** All constructor typing/support obligations are discharged by the backend
    after reading actual catalog output, not by the earlier handwritten checks. *)
Theorem catalog_mutual_model {cf : checker_flags} univs retro rest :
 wf (mk_global_env univs rest retro) -> env_model (mk_global_env univs rest retro) ->
 fresh_global nrs_target rest -> on_udecl univs Monomorphic_ctx ->
 wf (mk_global_env univs ((nrs_target,InductiveDecl nrs_mutual)::rest) retro) ×
 env_model (mk_global_env univs ((nrs_target,InductiveDecl nrs_mutual)::rest) retro).
Proof.
 intros wellformed modeled fresh legal. rw -nft_same_metadata.
 eapply read_finite_emissions_model;
 [exact wellformed|exact modeled|exact fresh|exact legal|exact nft_read_actual_output].
Qed.
Theorem catalog_list_model {cf : checker_flags} univs retro rest :
 wf (mk_global_env univs rest retro) -> env_model (mk_global_env univs rest retro) ->
 fresh_global nm_target rest -> on_udecl univs Monomorphic_ctx ->
 wf (mk_global_env univs ((nm_target,InductiveDecl nmd_rose)::rest) retro) ×
 env_model (mk_global_env univs ((nm_target,InductiveDecl nmd_rose)::rest) retro).
Proof.
 intros wellformed modeled fresh legal. rw -nft_list_metadata.
 eapply read_finite_emissions_model;
 [exact wellformed|exact modeled|exact fresh|exact legal|exact nft_read_list_output].
Qed.
End ModelNestedFiniteTargetTests.
