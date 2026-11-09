(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetTheory ModelNestedJointPositivityTests
 NestedPolynomialOpeningTests NestedMutualDeclarationsTests NestedMutualSyntaxTests NestedMutualCheckingTests.
From Stdlib Require Import ssreflect.
Module ModelNestedPolynomialOpeningTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedJointPositivityTests.ModelNestedJointPositivityTests Z C.
Import L.
Set Default Goal Selector "!".
Section Source.
Context {cf : checker_flags} {gc : GuardChecker}.
Definition polynomial_emitted_sources := flat_map (fun result => match result with
 | Some sources => sources | None => [] end) npo_emitted.
Lemma polynomial_emitted_check :
 forallb (joint_constructor_check (fun name => negb (nm_target == name)) rose_joint_heads 0) polynomial_emitted_sources.
Proof. reflexivity. Qed.
Lemma polynomial_emitted_covariant g g' :
 genv_agree (fun name => negb (nm_target == name)) g g' ->
 (forall ind u, In (ind,u) rose_joint_heads -> forall v args,
   g_ind g ind u v args ⊂ g_ind g' ind u v args) ->
 forall v E result x, joint_observed_values g v E polynomial_emitted_sources result x ->
 joint_observed_values g' v E polynomial_emitted_sources result x.
Proof.
 intros same grow. apply (joint_checked_values_mono _ rose_joint_heads g g' polynomial_emitted_sources 0 same grow).
 exact polynomial_emitted_check.
Qed.
(** [npo_matches_checked_target] identifies these emitted sources with the list
    body of [nmd_rose]. Its full production checking theorem is
    [nmc_rose_checked]; [rose_block_operator_monotone] covers the actual block. *)
End Source.
End ModelNestedPolynomialOpeningTests.
