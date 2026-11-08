(* Distributed under the terms of the MIT license. *)
(** Tests for the B4 environment check [mvp_env_okb] of [ModelNestedEnv.v]:
    GuardTree over GuardBox passes, Tree over Rose over Box is rejected
    (Rose fails the copy restriction [mvp_copy_okb]); a source with plain
    block-free fields before its occurrence passes. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SetModel Require Import SetTheory NestedMutualSyntax NestedMutualSyntaxTests
  NestedMutualDeclarations NestedMutualDeclarationsTests NestedMutualBoxTests ModelNestedUniverseGuardTests
  NestedSupportedTarget NestedMvpCompile NestedMvpTarget NestedRepeatedSpecializationTests
  NestedMvpCompileTests ModelNestedGenv ModelNestedEnv.

Module ModelNestedEnvTests (Import Z : IZFU) (Import C : ChoiceOp Z).
  Module Import E := ModelNestedEnv.ModelNestedEnv Z C.

  (** GuardTree = leaf | node (GuardBox GuardTree), over the plain GuardBox. *)
  Definition guard_env := (nm_source, InductiveDecl guard_tree_block) :: nmc_env.

  Example guard_tree_nested_ok : mvp_nested_okb nmc_env nm_source guard_tree_block = true.
  Proof. vm_compute. reflexivity. Qed.

  Example guard_env_ok : mvp_env_okb guard_env = true.
  Proof. vm_compute. reflexivity. Qed.

  (** Tree over Rose over Box: rejected. *)
  Definition rose_env := (nm_source, InductiveDecl nrs_tree_block) :: nrs_env.1.(declarations).

  Example rose_env_rejected : mvp_env_okb rose_env = false.
  Proof. vm_compute. reflexivity. Qed.
  (** The failing block is the new Tree block (its copy check rejects Rose). *)
  Example rose_tree_rejected : mvp_nested_okb nrs_env.1.(declarations) nm_source nrs_tree_block = false.
  Proof. vm_compute. reflexivity. Qed.
  (** Block-free fields before the first genuine occurrence are plain fixed
      fields (G13 fix): [node : list nat -> nat -> Box Tree -> Tree] is accepted
      and the compiled block has only the genuine Box key. *)
  Definition plain_env := (nm_source, InductiveDecl nmc_plain_block) :: nmc_mix_env.

  Example plain_tree_nested_ok : mvp_nested_okb nmc_mix_env nm_source nmc_plain_block = true.
  Proof. vm_compute. reflexivity. Qed.

  Example plain_env_ok : mvp_env_okb plain_env = true.
  Proof. vm_compute. reflexivity. Qed.

  Example plain_env_keys :
    map (fun k => k.1.1) (mvp_keys nmc_mix_env nm_source (mvp_target_name nmc_mix_env nm_source) nmc_plain_block) =
    [nm_target].
  Proof. vm_compute. reflexivity. Qed.
  (** [node : list nat -> list Tree -> Tree] (rejected before the fix). *)
  Definition ln_env := (nm_source, InductiveDecl nmc_ln_block) :: nmc_ln_env.
  Example ln_env_ok : mvp_env_okb ln_env = true.
  Proof. vm_compute. reflexivity. Qed.
End ModelNestedEnvTests.
