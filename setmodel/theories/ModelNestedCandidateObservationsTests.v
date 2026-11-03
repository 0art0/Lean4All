(* Distributed under the terms of the MIT license. *)
(** A source copy with an ancestor argument independent of the new block. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedCandidateObservations
 NestedGenericHeadCapturesTests NestedGenericCompilation NestedMutualSyntaxTests
 NestedMutualDeclarationsTests.
Module ModelNestedCandidateObservationsTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Module Import M := ModelNestedCandidateObservations.ModelNestedCandidateObservations Z C.
Import L.
Set Default Goal Selector "!".
Section Example.
Context {cf : checker_flags} {gc : GuardChecker}.
Definition candidate_observation := generic_source_observation_of_origin ngh_env nm_source nmd_rose ngh_copy ngh_origin.
Theorem ancestor_observation_candidate_independent X Y v E :
 env_model ngh_env.1 -> fresh_global nm_source ngh_env.1.(declarations) ->
 compiled_constructor_index ngh_env nm_source nmd_rose ngh_copy candidate_observation
   (gAr ngh_env.1.(declarations) nm_source nmd_rose X) v E ≡
 compiled_constructor_index ngh_env nm_source nmd_rose ngh_copy candidate_observation
   (gAr ngh_env.1.(declarations) nm_source nmd_rose Y) v E.
Proof.
 intros modeled fresh. eapply nested_candidate_closed_observations; [exact modeled|exact fresh|].
 repeat constructor; reflexivity.
Qed.
End Example.
End ModelNestedCandidateObservationsTests.
