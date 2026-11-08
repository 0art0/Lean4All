(* Distributed under the terms of the MIT license. *)
(** The MVP compiler on GuardTree = leaf | node (GuardBox GuardTree): the
    output is the hand-written mutual block of [NestedMutualBoxTests.v]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SetModel Require Import NestedMutualSyntax NestedMutualSyntaxTests NestedMutualDeclarations
 NestedMutualDeclarationsTests NestedMutualBoxTests ModelNestedUniverseGuardTests
 NestedSupportedTarget NestedMvpCompile NestedMvpTarget.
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
(** The source satisfies the MVP restriction, so [nmc_mvp] is also an
    instance of the general [mvp_compile_targetb]. *)
Example nmc_source_ok : mvp_source_okb guard_tree_block = true.
Proof. reflexivity. Qed.
Example nmc_mvp_general : nested_mvp_targetb nmb_target (ind_universes guard_tree_block)
 (mvp_params guard_tree_block) (mvp_originals nmc_env nm_source nmb_target guard_tree_block)
 (mvp_copies nmc_env nm_source nmb_target guard_tree_block) = true.
Proof. exact (mvp_compile_targetb _ _ _ _ nmc_source_ok). Qed.
(** The checked premises of [mvp_compile_valid] hold on GuardTree. *)
Example nmc_fields_ok : mvp_fields_okb nmc_env nm_source nmb_target guard_tree_block = true.
Proof. reflexivity. Qed.
Example nmc_copies_valid : mvp_copies_validb nmc_env nm_source nmb_target guard_tree_block = true.
Proof. reflexivity. Qed.

Example nmc_copy_sorts : mvp_copy_sorts_okb nmc_env nm_source nmb_target guard_tree_block = true.
Proof. reflexivity. Qed.
