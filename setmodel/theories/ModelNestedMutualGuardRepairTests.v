(* Distributed under the terms of the MIT license. *)
(** The same constructor encoding lost by the old guarded interpretation is
    inhabited by the paper's mutual-first realization. The old counterexample
    is retained; this theorem compares two different interpretations. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelNestedMutualBoxTests
 ModelNestedUniverseGuardTests NestedMutualBoxTests NestedMutualSyntaxTests
 NestedMutualDeclarationsTests.
Module ModelNestedMutualGuardRepairTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedMutualBoxTests.ModelNestedMutualBoxTests Z C.
Module Old := ModelNestedUniverseGuardTests.ModelNestedUniverseGuardTests Z C.
Import L.
Set Default Goal Selector "!".
Section Repair.
Context {cf : checker_flags} (Σ : global_env) (wellformed : wf Σ) (modeled : env_model Σ)
 (declared : declared_minductive Σ nmb_target nmb_block) (v : valuation)
 (valid : satisfies v (global_ext_constraints (Σ,Monomorphic_ctx))).
Theorem repaired_ground_node : Old.guard_inhabited_node ∈ completed_tree Σ v.
Proof.
 pose proof (realized_node_wrap_leaf Σ wellformed modeled declared v valid (genv_of [])) as member.
 assert (same : realized_node Σ v ⟨tag 0;enc [realized_leaf Σ v]⟩ ≡ Old.guard_inhabited_node).
 { refine (trans (realized_node_code Σ modeled declared v _) _).
   exact (fequal (fun a => ⟨tag 1;enc [⟨tag 0;enc [a]⟩]⟩) (realized_leaf_code Σ modeled declared v)). }
 exact (transpS (fun x => x ∈ completed_tree Σ v) same member).
Qed.
Theorem repaired_and_old_differ
 (membership_em : forall x A : ZFSet, x ∈ A ∨ (x ∈ A -> FalseS)) :
 Old.guard_inhabited_node ∈ completed_tree Σ v ∧
 (Old.guard_inhabited_node ∈ Old.ind_of
   (Old.genv_of [(nm_target,InductiveDecl nmd_parameter_block)]) nm_source guard_tree_block
   (mkInd nm_source 0) [] v [] -> FalseS).
Proof.
 split; [exact repaired_ground_node|].
 exact (Old.actual_nested_global_loses_inhabited_node membership_em v).
Qed.
End Repair.
End ModelNestedMutualGuardRepairTests.
