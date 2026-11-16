(* Distributed under the terms of the MIT license. *)
(** The end-to-end target theorem on GuardTree = leaf | node (GuardBox GuardTree).

    Every checked restriction is discharged by computation; the only
    hypotheses are the well-formedness (and model) of the base environment
    containing GuardBox and the source typing [on_inductive] of GuardTree. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPositivityDefault PCUICGuardSpecification.
From MetaRocq.SetModel Require Import SupportedSpec SupportedNestedSpec NestedMutualSyntax NestedMutualSyntaxTests
  NestedMutualDeclarations NestedMutualDeclarationsTests NestedMutualBoxTests ModelNestedUniverseGuardTests
  NestedMvpCompile NestedMvpCompileTests ModelNestedBlockRealization SetTheory NestedMvpTarget NestedMvpBodyCheck.
From Stdlib Require Import ssreflect ssrbool.
(* E2: the checks of this file are stated at the external inputs that refuse
   every lift ([mvp_orc_none]), i.e. at the gate as it was before E2. *)
#[local] Existing Instance NestedMvpInfer.mvp_orc_none.
#[local] Existing Instance NestedMvpInfer.mvp_up_none_sound.

Lemma nmbc_fresh_source : fresh_global nm_source nmc_env.
Proof. repeat constructor; cbn; discriminate. Qed.

Lemma nmbc_fresh_target : fresh_global nmb_target nmc_env.
Proof. repeat constructor; cbn; discriminate. Qed.

Lemma nmbc_distinct : nm_source <> nmb_target.
Proof. discriminate. Qed.

Lemma nmbc_params : forallb is_assumption guard_tree_block.(ind_params) = true.
Proof. reflexivity. Qed.

Lemma nmbc_deps : mvp_deps_okb nmc_env nm_source nmb_target guard_tree_block = true.
Proof. vm_compute; reflexivity. Qed.

(* Run 47: stated apart (it was an inline [ltac:(vm_compute; reflexivity)]
   argument below): [mvp_indexed_capb] now reads the flag record
   ([mvp_rx]), which has to be resolved before the computation. *)
Lemma nmbc_indexed : mvp_indexed_capb nmc_env nm_source nmb_target guard_tree_block = true.
Proof. vm_compute; reflexivity. Qed.

Section GuardTree.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
  (univs : ContextSet.t) (retro : Retroknowledge.t)
  (wfbase : wf (mk_global_env univs nmc_env retro))
  (hud : on_udecl univs guard_tree_block.(ind_universes))
  (source : on_inductive (lift_typing typing) (mk_global_env univs nmc_env retro, guard_tree_block.(ind_universes))
     nm_source guard_tree_block).

Theorem nmbc_guard_tree_target :
  wf (mk_global_env univs ((nmb_target, InductiveDecl nmc_out) :: nmc_env) retro) ×
  (on_inductive (lift_typing typing) (mk_global_env univs nmc_env retro, guard_tree_block.(ind_universes))
     nmb_target nmc_out ×
   (supported_decl nmb_target nmc_out /\ plain_decl nmb_target nmc_out) ×
   forall sel, iblock_shape nmc_out sel).
Proof.
  exact (mvp_compiled_target_environment univs retro nmc_env nm_source nmb_target guard_tree_block
    wfbase hud nmbc_fresh_source nmbc_fresh_target nmbc_distinct source nmc_source_ok nmc_block_ok
    nmbc_params nmbc_indexed nmc_fields_ok nmc_copies_valid nmc_order_ok nmc_copy_sorts (mvp_copy_okb_capb _ _ _ _ eq_refl nmc_copy_ok nmbc_deps) nmbc_deps (mvp_s2_keys_okb_off _ _ _ _ eq_refl)).
Qed.
End GuardTree.

Module NmbcModel (Import Z : IZFU) (Import C : ChoiceOp Z).
Module Import M := MvpCompiledTargetModel Z C.
Import M.T.

Theorem nmbc_guard_tree_model {cf : checker_flags} univs retro :
  wf (mk_global_env univs nmc_env retro) -> env_model (mk_global_env univs nmc_env retro) ->
  on_udecl univs guard_tree_block.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs nmc_env retro, guard_tree_block.(ind_universes))
    nm_source guard_tree_block ->
  wf (mk_global_env univs ((nmb_target, InductiveDecl nmc_out) :: nmc_env) retro) ×
  env_model (mk_global_env univs ((nmb_target, InductiveDecl nmc_out) :: nmc_env) retro).
Proof.
  intros wfbase model hud source.
  exact (mvp_compiled_target_model univs retro nmc_env nm_source nmb_target guard_tree_block
    wfbase model hud nmbc_fresh_source nmbc_fresh_target nmbc_distinct source nmc_source_ok nmc_block_ok
    nmbc_params nmbc_indexed nmc_fields_ok nmc_copies_valid nmc_order_ok nmc_copy_sorts (mvp_copy_okb_capb _ _ _ _ eq_refl nmc_copy_ok nmbc_deps) nmbc_deps).
Qed.
End NmbcModel.
