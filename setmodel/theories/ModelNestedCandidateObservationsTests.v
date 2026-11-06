(* Distributed under the terms of the MIT license. *)
(** A source copy with an ancestor argument independent of the new block. *)
From Stdlib Require Import ssreflect Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedCandidateObservations
 NestedGenericHeadCapturesTests NestedExpansionNumbering NestedGenericCompilation NestedMutualSyntaxTests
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
Theorem projection_candidate_table_bounded X v E :
 env_model ngp_env.1 -> fresh_global ngp_tree ngp_env.1.(declarations) ->
 satisfies (subst_instance_valuation [] v)
   (global_ext_constraints (ngp_env.1, ngp_family_block.(ind_universes))) ->
 tsat (genv_of ngp_env.1.(declarations)) (subst_instance_valuation [] v)
   (ptel ngp_family_block) junk
   (firstn ngp_family_block.(ind_npars)
     (generic_constructor_arguments ngp_copy
       (gAr ngp_env.1.(declarations) ngp_tree ngp_tree_block X) v E)) ->
 Constructors.observed_constructor_index_valid 1
   (lvl (subst_instance_valuation [] v) ngp_family_body.(ind_sort))
   (compiled_constructor_index ngp_env ngp_tree ngp_tree_block ngp_copy projection_observation
     (gAr ngp_env.1.(declarations) ngp_tree ngp_tree_block X) v E).
Proof.
 intros modeled fresh constraints parameters.
 eapply (nested_candidate_observation_index_bounded _ _ ngp_tree ngp_tree_block _ _
   modeled fresh ngp_copy projection_observation X v E); [exact constraints|reflexivity|exact parameters].
Qed.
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
Section UnitProjectionExample.
Context {cf : checker_flags}
 (wfbase : wf ngp_env.1)
 (fresh : fresh_global ngp_tree ngp_env.1.(declarations))
 (modeled : env_model ngp_env.1)
 (legal : on_udecl ngp_env.1 ngp_tree_block.(ind_universes))
 (checked : on_inductive (lift_typing typing) (ngp_env.1,ngp_tree_block.(ind_universes))
   ngp_tree ngp_tree_block).
Let stage := (mk_global_env ContextSet.empty
 ((ngp_tree,InductiveDecl (arities_decl ngp_tree_block)) :: ngp_env.1.(declarations))
 Retroknowledge.empty,Monomorphic_ctx).
Let g := gAr ngp_env.1.(declarations) ngp_tree ngp_tree_block nested_unit_family.
Theorem checked_projection_application_unit_table Γ T v E :
 satisfies v (global_ext_constraints stage) -> sat_ctx g v E Γ ->
 typing stage Γ (tInd ngp_copy.(nncopy_ind) ngp_copy.(nncopy_instance)
   ngp_copy.(nncopy_arguments)) T ->
 ind_sem g ngp_family_block ngp_family_body [] v
   (generic_constructor_arguments ngp_copy g v E) ≡
 Constructors.observed_constructor_family 1
   (lvl (subst_instance_valuation [] v) ngp_family_body.(ind_sort))
   (compiled_constructor_index ngp_env ngp_tree ngp_tree_block ngp_copy
     projection_observation g v E).
Proof.
 intros universes assignment typed.
 eapply (nested_checked_unit_application_auxiliary ContextSet.empty Retroknowledge.empty
   ngp_tree ngp_tree_block ngp_env.1.(declarations) Monomorphic_ctx
   wfbase fresh modeled legal checked ngp_copy projection_observation Γ T v E); try eassumption.
 reflexivity.
Qed.
End UnitProjectionExample.
End ModelNestedCandidateObservationsTests.
