(* Distributed under the terms of the MIT license. *)
(** Regression instances of the M5 generic results on the emitted
    Tree/Rose/Box target ([nft_families]): the Rose realization rederived
    from the N-ary decomposition [finite_family_nested_main], and the Box
    realization as an instance of [completed_container_realization]. *)
From Stdlib Require Import ssreflect Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint
 NestedFiniteTarget NestedFiniteTargetTests NestedRepeatedSpecializationTests NestedMutualSyntaxTests
 NestedMutualDeclarationsTests NestedMutualDeclarations
 ModelNestedCompositionalRealizationTests ModelNestedContainerRealization.
Module ModelNestedContainerRealizationTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedContainerRealization.ModelNestedContainerRealization Z C.
Module Old := ModelNestedCompositionalRealizationTests.ModelNestedCompositionalRealizationTests Z C.
Import L.
Set Default Goal Selector "!".

(** The Box container [nmd_parameter_block]: one parameter, one body, one
    constructor whose single field is the parameter. *)
Definition box_templates : list (list (list container_field)) :=
 [[[{| cfd_name := nm_name; cfd_sort := Sort.type0; cfd_ref := cr_param 0 |}]]].
Lemma box_source_shape : container_source_shape nm_target nmd_parameter_block box_templates.
Proof.
 split; [reflexivity|repeat constructor|reflexivity|reflexivity|].
 constructor; [|constructor]. split; [reflexivity|]. constructor; [|constructor]. split; reflexivity.
Qed.
(** In [nft_families], Box is copied as family 2 with its parameter sent to
    the Rose family 1. *)
Lemma box_copy_shape : container_copy_shape nft_families box_templates [1] [2].
Proof. constructor; [|constructor]. eexists. split; reflexivity. Qed.

Section Completed.
Context {cf : checker_flags} (Σ : global_env) (modeled : env_model Σ)
 (declared : declared_minductive Σ nrs_target (finite_target nrs_target nft_families))
 (v : valuation) (valid : satisfies v (global_ext_constraints (Σ,Monomorphic_ctx))).
Let completed := finite_completed Σ nrs_target v.
Definition family_rose := finite_family_main Σ nrs_target nft_families v 1 (Nat.eqb 2).
Definition family_box := finite_family_copy Σ nrs_target nft_families v 1 (Nat.eqb 2).
Lemma family_unary_code P na j k x :
 (exS (list ZFSet) (fun values => finite_field_values P [(na,j)] values ∧ x ≡ ⟨tag k;enc values⟩)) ↔
 Old.tagged_unary k (P j) x.
Proof.
 split.
 - intros [values [[length each] code]]. apply (eqS_nat_elim _ _ _ length). intro size.
   destruct values as [|a [|b rest]]; cbn in size; try discriminate.
   exists a. split; [exact (each 0 na j a eq_refl eq_refl)|exact code].
 - intros [a [member code]]. exists [a]. split; [|exact code]. split; [reflexivity|].
   intros [|q] na' j' a' found value; [|destruct q; discriminate found].
   inversion found; inversion value; subst na' j' a'. exact member.
Qed.
Lemma family_rose_step R B x : family_rose R B x ↔
 (Old.tagged_unary 0 (fun a => a ∈ completed 0) x ∨ Old.tagged_unary 1 (fun b => B (2,b)) x).
Proof.
 split.
 - intros [k step]. destruct k as [|[|k]]; cbn in step; [| |rw nth_error_nil in step; destruct step].
   + left. exact (fstS (family_unary_code _ nm_name 0 0 x) step).
   + right. exact (fstS (family_unary_code _ nm_name 2 1 x) step).
 - intros [leaf|node].
   + exists 0. exact (sndS (family_unary_code _ nm_name 0 0 x) leaf).
   + exists 1. exact (sndS (family_unary_code _ nm_name 2 1 x) node).
Qed.
Lemma family_box_fixed R x : nested_lfp (family_box R) (2,x) ↔ Old.tagged_unary 0 R x.
Proof.
 split.
 - intro member.
   apply (member (fun jb => match jb.1 with 2 => Old.tagged_unary 0 R jb.2 | _ => TrueS end)).
   intros [j b] step. destruct j as [|[|[|j]]]; [exact ttS|exact ttS| |exact ttS].
   destruct step as [k step]. destruct k as [|k]; cbn in step; [|rw nth_error_nil in step; destruct step].
   exact (fstS (family_unary_code _ nm_name 1 0 b) step).
 - intros member P closed. apply closed. exists 0.
   exact (sndS (family_unary_code _ nm_name 1 0 x) member).
Qed.
Lemma family_rose_nested_step R x : nested_operator family_rose family_box R x ↔
 Old.rose_operator (fun a => a ∈ completed 0) R x.
Proof.
 split; intro step.
 - destruct (fstS (family_rose_step _ _ x) step) as [leaf|node]; [left; exact leaf|right].
   exact (Old.tagged_unary_mono 1 _ _ (fun a => fstS (family_box_fixed R a)) x node).
 - apply (sndS (family_rose_step _ _ x)). destruct step as [leaf|node]; [left; exact leaf|right].
   exact (Old.tagged_unary_mono 1 _ _ (fun a => sndS (family_box_fixed R a)) x node).
Qed.
(** [completed_rose_realization], rederived from the N-ary decomposition
    with the single copy family 2. *)
Theorem family_rose_realization x : x ∈ completed 1 ↔ Old.realized_rose (fun a => a ∈ completed 0) x.
Proof.
 have main := finite_family_nested_main Σ modeled nrs_target nft_families declared v valid 1 (Nat.eqb 2) x.
 split.
 - intro member. have least := fstS main member.
   apply (least _). intros a step. apply (nested_lfp_closed _ (Old.rose_operator_mono _)).
   exact (fstS (family_rose_nested_step _ a) step).
 - intro member. apply (sndS main). intros P closed. apply (member P).
   intros a step. apply closed. exact (sndS (family_rose_nested_step P a) step).
Qed.
(** Regression: [Old.completed_rose_realization] reads
    [x ∈ completed_rose ↔ realized_rose (fun a => a ∈ realized_tree) x] with
    [completed_rose := finite_completed Σ nrs_target v 1] and
    [realized_tree := finite_completed Σ nrs_target v 0]; the environment
    model lives in a different (generative) functor instance, so the old
    statement is restated here with this instance's [finite_completed] and
    the same, environment-independent [Old.realized_rose]. *)
Example family_rose_regression x :
 x ∈ finite_completed Σ nrs_target v 1 ↔
 Old.realized_rose (fun a => a ∈ finite_completed Σ nrs_target v 0) x.
Proof. exact (family_rose_realization x). Qed.

(** Box at the completed Rose family is the copy family 2, from the generic
    container realization (no Box-specific observation needed). *)
Context (wellformed : wf Σ) (box_declared : declared_minductive Σ nm_target nmd_parameter_block).
Theorem completed_box_container_realization :
 completed 2 ≡ container_original Σ nm_target v 0 [completed 1].
Proof.
 exact (completed_container_realization Σ wellformed modeled nrs_target nft_families declared v valid
   nm_target nmd_parameter_block box_templates box_source_shape box_declared [1] [2]
   eq_refl eq_refl box_copy_shape eq_refl 0 2 eq_refl).
Qed.
Theorem completed_box_container_small :
 container_original Σ nm_target v 0 [completed 1] ∈ 𝕍 (lvl (subst_instance_valuation [] v) Sort.type0).
Proof.
 exact (completed_container_small Σ wellformed modeled nrs_target nft_families declared v valid
   nm_target nmd_parameter_block box_templates box_source_shape box_declared [1] [2]
   eq_refl eq_refl box_copy_shape eq_refl 0 ltac:(cbn; lia)).
Qed.
End Completed.
End ModelNestedContainerRealizationTests.
