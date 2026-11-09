(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelNestedCatalogCompilation
 NestedCatalogCompilation NestedEnvironmentCatalogTests NestedRepeatedSpecializationTests
 NestedRepeatedCheckingTests.
Module ModelNestedCatalogCompilationTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedCatalogCompilation Z C.
Import L.
Set Default Goal Selector "!".
Section Regression.
Context {cf : checker_flags} {gc : GuardChecker}.
Definition automatic_sources := nullary_compiled_sources nec_emitted.
Lemma automatic_sources_shape : forallb nullary_constructor automatic_sources.
Proof. apply nullary_compiled_sources_shape. exact nec_emitted_nullary. Qed.
Lemma automatic_sources_covariant prefix g g' : genv_agree prefix g g' ->
 (forall ind u, In (ind,u) (nullary_source_references automatic_sources) -> forall v args,
   g.(g_ind) ind u v args ⊂ g'.(g_ind) ind u v args) -> forall v E result x,
 joint_observed_values g v E automatic_sources result x -> joint_observed_values g' v E automatic_sources result x.
Proof. apply nullary_sources_covariant. exact automatic_sources_shape. Qed.
Lemma automatic_target_monotone g0 : forall R S, vfam_le R S ->
 vfam_le (blockΨ g0 nrs_target nrs_mutual R) (blockΨ g0 nrs_target nrs_mutual S).
Proof.
 apply nullary_block_operator_monotone; [reflexivity|].
 intros [|[|[|j]]] body found; cbn in found.
 - inversion found; reflexivity.
 - inversion found; reflexivity.
 - inversion found; reflexivity.
 - rw nth_error_nil in found. discriminate.
Qed.
End Regression.
End ModelNestedCatalogCompilationTests.
