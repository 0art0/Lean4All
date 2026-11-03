(* Distributed under the terms of the MIT license. *)
(** A source copy with an ancestor argument independent of the new block. *)
From Stdlib Require Import ssreflect Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedCandidateObservations
 NestedGenericHeadCapturesTests NestedGenericCompilation NestedMutualSyntaxTests
 NestedMutualDeclarationsTests NestedGenericMaterialCapturesTests NestedUnaryObservations.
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
Definition projection_observation := generic_source_observation_of_origin
 ngp_env ngp_tree ngp_tree_block ngp_copy ngp_origin.
Definition projection_view : unary_observation_view ngp_family_body.
Proof.
 let computed := eval vm_compute in (gso_view _ _ _ _ projection_observation) in
 lazymatch computed with Some ?view => exact view end.
Defined.
Theorem projection_source_candidate_independent X Y v E :
 ind_sem (gAr ngp_env.1.(declarations) ngp_tree ngp_tree_block X)
   ngp_family_block ngp_family_body [] v
   [interp (gAr ngp_env.1.(declarations) ngp_tree ngp_tree_block X) v E
     (tInd (mkInd ngp_tree 0) [] []); E 0] ≡
 ind_sem (gAr ngp_env.1.(declarations) ngp_tree ngp_tree_block Y)
   ngp_family_block ngp_family_body [] v
   [interp (gAr ngp_env.1.(declarations) ngp_tree ngp_tree_block Y) v E
     (tInd (mkInd ngp_tree 0) [] []); E 0].
Proof.
 eapply (nested_candidate_projection_source _ _ ngp_tree ngp_tree_block _ _
   ngp_copy projection_observation X Y v E projection_view
   ngp_projection [] [tRel 1] ngp_sort 0).
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - repeat constructor; reflexivity.
 - cbn; lia.
 - reflexivity.
Qed.
Theorem projection_candidates_share_auxiliary X Y v E :
 dnth 0 (psnd (E 0)) ∈ 𝕍 0 ->
 ind_sem (gAr ngp_env.1.(declarations) ngp_tree ngp_tree_block X)
   ngp_family_block ngp_family_body [] v
   [interp (gAr ngp_env.1.(declarations) ngp_tree ngp_tree_block X) v E
     (tInd (mkInd ngp_tree 0) [] []); E 0] ≡
 Observed.observed_family 0 (dnth 0 (psnd (E 0))) ∧
 ind_sem (gAr ngp_env.1.(declarations) ngp_tree ngp_tree_block Y)
   ngp_family_block ngp_family_body [] v
   [interp (gAr ngp_env.1.(declarations) ngp_tree ngp_tree_block Y) v E
     (tInd (mkInd ngp_tree 0) [] []); E 0] ≡
 Observed.observed_family 0 (dnth 0 (psnd (E 0))).
Proof.
 intro small. eapply (nested_candidate_projection_shared_auxiliary _ _ ngp_tree ngp_tree_block _ _
   ngp_copy projection_observation X Y v E 0 projection_view
   ngp_projection [] [tRel 1] ngp_sort 0).
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - repeat constructor; reflexivity.
 - cbn; lia.
 - reflexivity.
 - exact small.
Qed.
Definition projection_capsule_view : first_sort_observation_view ngp_capsule_record.
Proof.
 let computed := eval vm_compute in (first_sort_observation_extract ngp_capsule_record) in
 lazymatch computed with Some ?view => exact view end.
Defined.
Theorem projection_candidates_share_bounded_auxiliary X Y v E :
 E 0 ∈ ind_sem (gAr ngp_env.1.(declarations) ngp_tree ngp_tree_block X)
   ngp_capsule_block ngp_capsule_record [] v
   [interp (gAr ngp_env.1.(declarations) ngp_tree ngp_tree_block X) v E
     (tInd (mkInd ngp_tree 0) [] [])] ->
 ind_sem (gAr ngp_env.1.(declarations) ngp_tree ngp_tree_block X)
   ngp_family_block ngp_family_body [] v
   [interp (gAr ngp_env.1.(declarations) ngp_tree ngp_tree_block X) v E
     (tInd (mkInd ngp_tree 0) [] []); E 0] ≡
 Observed.observed_family 0 (dnth 0 (psnd (E 0))) ∧
 ind_sem (gAr ngp_env.1.(declarations) ngp_tree ngp_tree_block Y)
   ngp_family_block ngp_family_body [] v
   [interp (gAr ngp_env.1.(declarations) ngp_tree ngp_tree_block Y) v E
     (tInd (mkInd ngp_tree 0) [] []); E 0] ≡
 Observed.observed_family 0 (dnth 0 (psnd (E 0))).
Proof.
 intro member. apply projection_candidates_share_auxiliary.
 exact (nested_generic_projection_index_bounded
   ngp_env ngp_tree ngp_tree_block ngp_copy ngp_origin projection_view
   (gAr ngp_env.1.(declarations) ngp_tree ngp_tree_block X) v E
   ngp_projection [] [tRel 1] ngp_sort 0 ngp_capsule_block ngp_capsule_record
   projection_capsule_view []
   [interp (gAr ngp_env.1.(declarations) ngp_tree ngp_tree_block X) v E
      (tInd (mkInd ngp_tree 0) [] [])]
   eq_refl eq_refl eq_refl eq_refl member).
Qed.
End Example.
End ModelNestedCandidateObservationsTests.
