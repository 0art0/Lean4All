(* Distributed under the terms of the MIT license. *)
(** The MVP compiler on GuardTree = leaf | node (GuardBox GuardTree): the
    output is the hand-written mutual block of [NestedMutualBoxTests.v]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SetModel Require Import NestedMutualSyntax NestedMutualSyntaxTests NestedMutualDeclarations
 NestedMutualDeclarationsTests NestedMutualBoxTests ModelNestedUniverseGuardTests
 NestedSupportedTarget NestedMvpCompile.
Definition nmc_env := [(nm_target, InductiveDecl nmd_parameter_block)].
Definition nmc_out := mvp_compile nmc_env nm_source nmb_target guard_tree_block.
Example nmc_types :
 map (fun b => map cstr_type b.(ind_ctors)) nmc_out.(ind_bodies) =
 map (fun b => map cstr_type b.(ind_ctors)) nmb_block.(ind_bodies).
Proof. reflexivity. Qed.
Example nmc_mvp : nested_mvp_targetb nmb_target Monomorphic_ctx
 (mvp_params guard_tree_block) (mvp_originals nmc_env nm_source nmb_target guard_tree_block)
 (mvp_copies nmc_env nm_source nmb_target guard_tree_block) = true.
Proof. reflexivity. Qed.
