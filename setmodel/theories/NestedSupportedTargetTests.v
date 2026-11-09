(* Distributed under the terms of the MIT license. *)
(** Regressions for M3 ([NestedSupportedTarget]): rose/list, Box -> Tree and
    Box -> Rose -> Tree compiled targets are MVP-shaped, and the generic
    theorems give support, the copy-selection block shape and [on_inductive]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SupportedSpec NestedMutualSyntax NestedMutualSyntaxTests
 NestedMutualDeclarations NestedMutualDeclarationsTests NestedMutualChecking NestedMutualCheckingTests
 NestedRepeatedSpecializationTests NestedMutualBoxTests NestedRepeatedCheckingTests
 ModelNestedBlockRealization NestedSupportedTarget.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Lemma nst_rose_mvp : nested_mvp_targetb nm_target Monomorphic_ctx [] [nmd_tree_view] [nmd_list_view] = true.
Proof. vm_compute. reflexivity. Qed.
Lemma nst_box_mvp : nested_mvp_targetb nmb_target Monomorphic_ctx [] [nmb_main] [nmb_copy] = true.
Proof. vm_compute. reflexivity. Qed.
Lemma nst_three_mvp : nested_mvp_targetb nrs_target Monomorphic_ctx []
 [nrs_main_view] [nrs_copy_rose_view; nrs_copy_box_view] = true.
Proof. vm_compute. reflexivity. Qed.

(** Copy selections: the copies are the bodies after the originals. *)
Definition nst_copies (originals : nat) (b : nat) : bool := originals <=? b.

Theorem nst_rose_shape : block_shape nm_target nmd_rose (nst_copies 1).
Proof. exact (nested_compiled_target_block_shape _ _ _ _ _ _ nst_rose_mvp (fun b h => proj1 (Nat.leb_le _ _) h)). Qed.
Theorem nst_box_shape : block_shape nmb_target nmb_block (nst_copies 1).
Proof. exact (nested_compiled_target_block_shape _ _ _ _ _ _ nst_box_mvp (fun b h => proj1 (Nat.leb_le _ _) h)). Qed.
Theorem nst_three_shape : block_shape nrs_target nrs_mutual (nst_copies 1).
Proof. exact (nested_compiled_target_block_shape _ _ _ _ _ _ nst_three_mvp (fun b h => proj1 (Nat.leb_le _ _) h)). Qed.

Section Checked.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext).

Theorem nst_rose_supported : supported_decl nm_target nmd_rose /\ plain_decl nm_target nmd_rose.
Proof.
 exact (nested_compiled_target_checked_supported nm_source nm_target Monomorphic_ctx [] _ _ Σ
   ltac:(constructor) (nmc_rose_bodies Σ) nst_rose_mvp).
Qed.
Theorem nst_box_supported : supported_decl nmb_target nmb_block /\ plain_decl nmb_target nmb_block.
Proof.
 exact (nested_compiled_target_checked_supported nm_source nmb_target Monomorphic_ctx [] _ _ Σ
   ltac:(constructor) (nmb_bodies_checked Σ) nst_box_mvp).
Qed.
Theorem nst_three_supported : supported_decl nrs_target nrs_mutual /\ plain_decl nrs_target nrs_mutual.
Proof.
 exact (nested_compiled_target_checked_supported nm_source nrs_target Monomorphic_ctx [] _ _ Σ
   ltac:(constructor) (nrs_bodies_checked Σ) nst_three_mvp).
Qed.
Theorem nst_three_on_inductive : on_inductive (lift_typing typing) Σ nrs_target nrs_mutual.
Proof.
 exact (nested_compiled_target_on_inductive nm_source nrs_target Monomorphic_ctx [] _ _ Σ
   ltac:(constructor) ltac:(constructor; constructor) ltac:(constructor; constructor) (nrs_bodies_checked Σ)).
Qed.
End Checked.
