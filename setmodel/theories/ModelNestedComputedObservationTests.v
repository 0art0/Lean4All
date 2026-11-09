(* Distributed under the terms of the MIT license. *)
(** The compiler-origin descriptor computes the projection observation, including
    its actual parameter substitution. No captured-value equality, generated
    typing, model bound or factorization hypothesis is supplied. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedTypedReduction
 NestedGenericCompilation NestedGenericMaterialCaptures NestedGenericMaterialCapturesTests NestedUnaryObservations.
Module ModelNestedComputedObservationTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Module Import M := ModelNestedTypedReduction.ModelNestedTypedReduction Z C.
Import L.
Section Source.
Context {cf : checker_flags} {gc : GuardChecker}.
Definition compiler_source_choice := generic_source_observation_of_origin
 ngp_env ngp_tree ngp_tree_block ngp_copy ngp_origin.
Definition compiler_leaf_view : unary_observation_view ngp_family_body.
Proof.
 let computed := eval vm_compute in
   (gso_view _ _ _ _ compiler_source_choice) in
 lazymatch computed with Some ?view => exact view end.
Defined.
Lemma compiler_leaf_view_computed :
 generic_material_leaf_observation _ _ _ _ ngp_origin = Some compiler_leaf_view.
Proof. reflexivity. Qed.
Definition computed_index := nested_generic_observation_index
 ngp_env ngp_tree ngp_tree_block ngp_copy ngp_origin compiler_leaf_view.
Lemma compiler_index_is_projected_type g v E :
 computed_index g v E ≡ dnth 0 (psnd (E 0)).
Proof.
 exact (nested_generic_projection_index ngp_env ngp_tree ngp_tree_block
   ngp_copy ngp_origin compiler_leaf_view g v E ngp_projection [] [tRel 1]
   ngp_sort 0 eq_refl eq_refl).
Qed.
Theorem compiler_source_values g v E x :
 x ∈ ind_sem g ngp_family_block ngp_family_body [] v
  [interp g v E (tInd (mkInd ngp_tree 0) [] []); E 0] ↔
 (∃ a ∈ dnth 0 (psnd (E 0)), x ≡ ⟨tag 0;enc [a]⟩).
Proof.
 exact (nested_generic_leaf_source_values ngp_env ngp_tree ngp_tree_block
   ngp_copy ngp_origin compiler_leaf_view g v E x compiler_leaf_view_computed).
Qed.
Theorem compiler_source_payload_independent g v E g' v' E' :
 dnth 0 (psnd (E 0)) ≡ dnth 0 (psnd (E' 0)) ->
 ind_sem g ngp_family_block ngp_family_body [] v
   [interp g v E (tInd (mkInd ngp_tree 0) [] []); E 0] ≡
 ind_sem g' ngp_family_block ngp_family_body [] v'
   [interp g' v' E' (tInd (mkInd ngp_tree 0) [] []); E' 0].
Proof.
 intro same. exact (nested_generic_leaf_source_factorization
   ngp_env ngp_tree ngp_tree_block ngp_copy ngp_origin compiler_leaf_view
   g v E g' v' E' compiler_leaf_view_computed same).
Qed.
(** The captured record can contain the varying recursive family, while its
    nonrecursive [code] observation and the opened family stay invariant. *)
Theorem compiler_source_candidate_independent g bound R R' v E :
 ind_sem (gfam g ngp_tree bound R) ngp_family_block ngp_family_body [] v
   [interp (gfam g ngp_tree bound R) v E (tInd (mkInd ngp_tree 0) [] []); E 0] ≡
 ind_sem (gfam g ngp_tree bound R') ngp_family_block ngp_family_body [] v
   [interp (gfam g ngp_tree bound R') v E (tInd (mkInd ngp_tree 0) [] []); E 0].
Proof. apply compiler_source_payload_independent. reflexivity. Qed.

Definition compiler_capsule_view : first_sort_observation_view ngp_capsule_record.
Proof.
 let computed := eval vm_compute in (first_sort_observation_extract ngp_capsule_record) in
 lazymatch computed with Some ?view => exact view end.
Defined.
Lemma compiler_index_bound g v E :
 E 0 ∈ ind_sem g ngp_capsule_block ngp_capsule_record [] v
   [interp g v E (tInd (mkInd ngp_tree 0) [] [])] ->
 computed_index g v E ∈ 𝕍 0.
Proof.
 intro member. exact (nested_generic_projection_index_bounded
   ngp_env ngp_tree ngp_tree_block ngp_copy ngp_origin compiler_leaf_view
   g v E ngp_projection [] [tRel 1] ngp_sort 0 ngp_capsule_block
   ngp_capsule_record compiler_capsule_view []
   [interp g v E (tInd (mkInd ngp_tree 0) [] [])]
   eq_refl eq_refl eq_refl eq_refl member).
Qed.
Theorem compiler_auxiliary_realizes_source g v E :
 E 0 ∈ ind_sem g ngp_capsule_block ngp_capsule_record [] v
   [interp g v E (tInd (mkInd ngp_tree 0) [] [])] ->
 ind_sem g ngp_family_block ngp_family_body [] v
   [interp g v E (tInd (mkInd ngp_tree 0) [] []); E 0] ≡
 Observed.observed_family 0 (dnth 0 (psnd (E 0))).
Proof.
 intro member. exact (nested_generic_leaf_auxiliary_realization
   ngp_env ngp_tree ngp_tree_block ngp_copy ngp_origin compiler_leaf_view g v E 0
   compiler_leaf_view_computed (compiler_index_bound _ _ _ member)).
Qed.
(** Both candidate-dependent source applications use the same bounded
    auxiliary fibre; the recursive payload is not an administrative index. *)
Theorem compiler_candidates_share_auxiliary g bound R R' v E :
 E 0 ∈ ind_sem (gfam g ngp_tree bound R) ngp_capsule_block ngp_capsule_record [] v
   [interp (gfam g ngp_tree bound R) v E (tInd (mkInd ngp_tree 0) [] [])] ->
 ind_sem (gfam g ngp_tree bound R) ngp_family_block ngp_family_body [] v
   [interp (gfam g ngp_tree bound R) v E (tInd (mkInd ngp_tree 0) [] []); E 0] ≡
 Observed.observed_family 0 (dnth 0 (psnd (E 0))) ∧
 ind_sem (gfam g ngp_tree bound R') ngp_family_block ngp_family_body [] v
   [interp (gfam g ngp_tree bound R') v E (tInd (mkInd ngp_tree 0) [] []); E 0] ≡
 Observed.observed_family 0 (dnth 0 (psnd (E 0))).
Proof.
 intro member. split.
 - exact (compiler_auxiliary_realizes_source _ _ _ member).
 - exact (trans (sym (compiler_source_candidate_independent g bound R R' v E))
     (compiler_auxiliary_realizes_source _ _ _ member)).
Qed.

Theorem compiler_source_small g v E :
 E 0 ∈ ind_sem g ngp_capsule_block ngp_capsule_record [] v
   [interp g v E (tInd (mkInd ngp_tree 0) [] [])] ->
 ind_sem g ngp_family_block ngp_family_body [] v
   [interp g v E (tInd (mkInd ngp_tree 0) [] []); E 0] ∈ 𝕍 0.
Proof.
 intro member. exact (nested_generic_leaf_source_small
   ngp_env ngp_tree ngp_tree_block ngp_copy ngp_origin compiler_leaf_view g v E 0
   compiler_leaf_view_computed (compiler_index_bound _ _ _ member)).
Qed.
End Source.
End ModelNestedComputedObservationTests.
