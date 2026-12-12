(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils.
Require MetaRocq.PCUIC.PCUICContextSubst MetaRocq.PCUIC.Syntax.PCUICLiftSubst.
Require MetaRocq.PCUIC.Syntax.PCUICUnivSubst MetaRocq.PCUIC.PCUICPositivityDefault.
Require MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp MetaRocq.SetModel.Core.SetLogic MetaRocq.SetModel.Core.SetTheory.
Require MetaRocq.SetModel.Nested.Pipeline.ModelNestedUniformTelescope.
Require MetaRocq.SetModel.Nested.Pipeline.NestedParameterLetInstantiation.
Require MetaRocq.SetModel.Nested.Pipeline.ModelNestedParameterLets MetaRocq.SetModel.Nested.NestedMutualSyntaxTests.
Require Stdlib.ssr.ssreflect.

Module ModelNestedParameterLetsTests.
(** A defined parameter and a defined field remain out of actual argument
    lists and constructor values; both still affect dependent result indices. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICContextSubst MetaRocq.PCUIC.Syntax.PCUICLiftSubst MetaRocq.PCUIC.Syntax.PCUICUnivSubst.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.Core.SetLogic MetaRocq.SetModel.Core.SetTheory MetaRocq.SetModel.Nested.Pipeline.ModelNestedUniformTelescope MetaRocq.SetModel.Nested.Pipeline.ModelNestedUniformTelescope.NestedUniformTelescope MetaRocq.SetModel.Nested.Pipeline.NestedParameterLetInstantiation MetaRocq.SetModel.Nested.Pipeline.ModelNestedParameterLets MetaRocq.SetModel.Nested.NestedMutualSyntaxTests.
Import Stdlib.ssr.ssreflect.
Definition npl_params : context :=
 [vdef nm_name Sort.type1 (tRel 0) (tSort Sort.type0);
  vass nm_name Sort.type1 (tSort Sort.type0)].
Definition npl_fields : context :=
 [vdef nm_name Sort.type0 (tRel 0) (tRel 1); vass nm_name Sort.type0 (tRel 0)].
Definition npl_indices := [tRel 0;tRel 1;tRel 2;tRel 3].
Definition npl_actual := [tRel 0].
Definition npl_substitution := [tRel 0;tRel 0].
Lemma npl_substituted u : context_subst npl_params@[u] npl_actual npl_substitution.
Proof.
 change (context_subst (subst_instance u npl_params) npl_actual
   (mk_ctx_subst (subst_instance u npl_params) npl_actual)).
 apply mk_ctx_subst_spec. reflexivity.
Qed.
Example npl_expanded_field_types : map decl_type (expand_lets_ctx npl_params npl_fields) = [tRel 1;tRel 0].
Proof. reflexivity. Qed.
Example npl_expanded_results : map (expand_lets_k npl_params 2) npl_indices = [tRel 0;tRel 1;tRel 2;tRel 2].
Proof. reflexivity. Qed.
Example npl_expanded_substitution_longer : #|npl_substitution| = 2 /\ #|npl_actual| = 1.
Proof. split; reflexivity. Qed.
Definition npl_constructor : constructor_body :=
 {| cstr_name := "with_alias"; cstr_args := npl_fields; cstr_indices := npl_indices; cstr_arity := 1;
    cstr_type := it_mkProd_or_LetIn (npl_fields ++ npl_params) Sort.type0
       (tInd (mkInd nm_target 0) [] (tRel 3 :: npl_indices)) |}.
Definition npl_mixed_params := vass nm_name Sort.type1 (tSort Sort.type0) :: npl_params.
Definition npl_mixed_actual := [tRel 1;tRel 0].
Example npl_mixed_substitution : mk_ctx_subst npl_mixed_params@[[]] npl_mixed_actual =
 [tRel 0;tRel 1;tRel 1].
Proof. reflexivity. Qed.
Module ModelNestedParameterLetsTests (Import Z : IZFU).
Include ModelNestedParameterLets.ModelNestedParameterLets Z.
Import L.
Set Default Goal Selector "!".
Example npl_generic_fit g v A x : x ∈ A ->
 nested_parameter_lets_fits g v [] 1 npl_params npl_actual npl_fields npl_indices
   (scons A (fun _ => ∅)) [x] [x;x;A;A].
Proof. intro hx. split; [reflexivity|]. split; [split; [exact hx|exact ttS]|reflexivity]. Qed.
Example npl_residual_fit g v A x : x ∈ A ->
 nested_parameter_lets_fits g v [] 0 npl_params npl_actual npl_fields npl_indices
   (scons A (fun _ => ∅)) [x] [x;x;A;A].
Proof. intro hx. split; [reflexivity|]. split; [split; [exact hx|exact ttS]|reflexivity]. Qed.
Example npl_source_fit g v A x : x ∈ A ->
 nested_bound_fits g v [] npl_fields npl_indices
   (tenv g v (List.rev npl_params@[[]]) (scons A (fun _ => ∅)) [A]) [x] [x;x;A;A].
Proof.
 intro hx. apply (sndS (nested_parameter_lets_source_fits g v [] 1 npl_params npl_actual npl_substitution
   npl_fields npl_indices (scons A (fun _ => ∅)) [x] [x;x;A;A] (npl_substituted []))).
 exact (npl_generic_fit g v A x hx).
Qed.
Example npl_alias_result_required g v A B x :
 nested_parameter_lets_fits g v [] 1 npl_params npl_actual npl_fields npl_indices
   (scons A (fun _ => ∅)) [x] [x;x;B;A] -> A ≡ B.
Proof. intros [_ [_ result]]. exact (fequal (fun values => nth 2 values ∅) result). Qed.
Example npl_existing_model g v md body A x :
 genv_ok g -> md.(ind_params) = npl_params -> md.(ind_npars) = 1 ->
 body.(ind_ctors) = [npl_constructor] -> x ∈ A ->
 ctor_val body 0 [x] ∈ ind_sem g md body [] v ([A] ++ [x;x;A;A]).
Proof.
 intros good params count constructors hx. set (E := scons A (fun _ => ∅)).
 assert (params_scoped : tclosed (fun _ => true) 0 (List.rev md.(ind_params))) by (rw params; reflexivity).
 assert (fields_scoped : forall k cd, nth_error body.(ind_ctors) k = Some cd ->
   tclosed (fun _ => true) #|md.(ind_params)| (List.rev cd.(cstr_args))).
 { intros [|k] cd found; rw constructors in found; cbn in found; [|destruct k; discriminate].
   inversion found; subst cd. rw params. reflexivity. }
 assert (indices_scoped : forall k cd, nth_error body.(ind_ctors) k = Some cd ->
   All (wfm (fun _ => true) (#|cd.(cstr_args)| + #|md.(ind_params)|)) cd.(cstr_indices)).
 { intros [|k] cd found; rw constructors in found; cbn in found; [|destruct k; discriminate].
   inversion found; subst cd. rw params. repeat constructor. }
 change (ctor_val body 0 [x] ∈ ind_sem g md body [] v
   (map (interp g v E) npl_actual ++ [x;x;A;A])).
 apply (sndS (nested_parameter_lets_computed_membership g v [] 1 md body npl_actual E
   [x;x;A;A] (ctor_val body 0 [x]) good ltac:(rw params count; reflexivity)
   ltac:(rw count; reflexivity) params_scoped fields_scoped indices_scoped)).
 exists 0. rw constructors. exists [x]. split; [rw params; exact (npl_generic_fit g v A x hx)|reflexivity].
Qed.
Example npl_fixed_and_residual g v A B x : x ∈ B ->
 nested_parameter_lets_fits g v [] 1 npl_mixed_params npl_mixed_actual npl_fields
   [tRel 0;tRel 1;tRel 2;tRel 3;tRel 4] (scons B (scons A (fun _ => ∅))) [x] [x;x;B;A;A].
Proof. intro hx. split; [reflexivity|]. split; [split; [exact hx|exact ttS]|reflexivity]. Qed.
Example npl_mixed_source g v A B x : x ∈ B ->
 nested_bound_fits g v [] npl_fields [tRel 0;tRel 1;tRel 2;tRel 3;tRel 4]
   (tenv g v (List.rev npl_mixed_params@[[]])
     (scons B (scons A (fun _ => ∅))) [A;B]) [x] [x;x;B;A;A].
Proof.
 intro hx.
 assert (ready : context_subst (subst_instance [] npl_mixed_params) npl_mixed_actual
   (mk_ctx_subst (subst_instance [] npl_mixed_params) npl_mixed_actual)).
 { apply mk_ctx_subst_spec. reflexivity. }
 apply (sndS (nested_parameter_lets_source_fits g v [] 1 npl_mixed_params npl_mixed_actual
   (mk_ctx_subst (subst_instance [] npl_mixed_params) npl_mixed_actual) npl_fields
   [tRel 0;tRel 1;tRel 2;tRel 3;tRel 4] (scons B (scons A (fun _ => ∅))) [x] [x;x;B;A;A]
   ready)).
 exact (npl_fixed_and_residual g v A B x hx).
Qed.
End ModelNestedParameterLetsTests.
End ModelNestedParameterLetsTests.

(* ---- run 212: host file ModelNestedSourceTests.v ---- *)
(** Reuse the kernel-checked SProp cycle under its explicit test guard.
    Certification must not require evaluating this proof or proving its
    head reduction accessible. This does not change the production guard. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPositivityReduction.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityTests.
From MetaRocq.SetModel Require Import ModelNestedStagedUniformity.
Module StagedProofOpacity.
Import NestedSPropCycle.
#[local] Existing Instance sprop_checker_flags.
#[local] Existing Instance loop_guard.
Lemma cyclic_proof_certificate n parameters :
 staged_uniform_source (convSpec0 typing) cycle_env cycle_N [] n parameters [] loop_term.
Proof.
 apply sus_proof. exists cycle_U. split; apply conv_Refl.
 - exact (loop_typed I eq_refl).
 - exact (loop_P [] localenv_nil).
Qed.
Lemma cyclic_proof_mentions_owner : no_ind_occ cycle_N.(inductive_mind) loop_term = false.
Proof. reflexivity. Qed.
Theorem cyclic_certificate_without_reduction_accessibility n parameters :
 staged_uniform_source (convSpec0 typing) cycle_env cycle_N [] n parameters [] loop_term *
 (~Acc (fun next source => ∥positivity_step cycle_env [] source next∥) loop_term).
Proof. split; [apply cyclic_proof_certificate|apply loop_inaccessible]. Qed.
End StagedProofOpacity.

(** The automatic dead-capture repair has an interpretation equation without
    generated typing, conversion soundness, or normalization assumptions. *)
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedTypedReduction
 NestedCaptureReduction NestedCapturePruningTests.
Import MetaRocq.SetModel.Nested.Pipeline.NestedCaptureReduction.NestedCaptureZeta.
Import MetaRocq.SetModel.Nested.NestedCapturePruningTests.NestedCaptureIndependenceTests MetaRocq.SetModel.Nested.NestedCapturePruningTests.NestedCaptureMinimalityTests.
Module ModelNestedCaptureZetaTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Module Import M := ModelNestedTypedReduction.ModelNestedTypedReduction Z C.
Import L.
Theorem dead_capture_representative g v E :
 interp g v E nci_dead_parameter ≡ interp g v E cp_recursive_type.
Proof.
 exact (nested_capture_type_plan_interpretation g v _ _ _ nci_automatic_capture
   nci_dead_parameter (or_introl eq_refl) E).
Qed.
End ModelNestedCaptureZetaTests.

(** A source parameter alias is observed through its computed substitution. *)
From Stdlib Require Import ssreflect Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICContextSubst PCUICUnivSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedObservationMonotonicity NestedGenericHeadCapturesTests
 NestedGenericMaterialCapturesTests NestedUnaryObservations NestedGenericCompilation.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedObservationMonotonicity.ModelNestedProjectionParameterLets.
Import ModelNestedSourceTests.ModelNestedParameterLetsTests MetaRocq.SetModel.Nested.NestedGenericHeadCapturesTests.ModelNestedConstructorParameterLetsTests.
Module ModelNestedProjectionParameterLetsTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Module Import M := ModelNestedProjectionParameterLets.ModelNestedProjectionParameterLets Z C.
Import L.
Set Default Goal Selector "!".
Theorem defined_parameter_uses_substitution g v E :
 genv_ok g ->
 penv g (subst_instance_valuation [] v) ncp_block (map (interp g v E) npl_actual) 0 ≡
 interp g v E (tRel 0).
Proof.
 intro good. eapply (projected_parameter_substitution g v E [] ncp_block npl_actual npl_substitution 0).
 - exact good.
 - change (context_subst (subst_instance [] npl_params) npl_actual npl_substitution).
   exact (npl_substituted []).
 - reflexivity.
 - cbn; lia.
Qed.
Section ComputedOrigin.
Context {cf : checker_flags} {gc : GuardChecker}.
Definition let_projection_view : unary_observation_view ngp_family_body.
Proof.
 let computed := eval vm_compute in (unary_observation_extract ngp_family_body) in
 lazymatch computed with Some ?view => exact view end.
Defined.
Theorem selected_projection_stable X Y v E :
 genv_ok (gAr ngp_env.1.(declarations) ngp_tree ngp_tree_block X) ->
 genv_ok (gAr ngp_env.1.(declarations) ngp_tree ngp_tree_block Y) ->
 nested_generic_observation_index ngp_env ngp_tree ngp_tree_block ngp_copy ngp_origin
   let_projection_view (gAr ngp_env.1.(declarations) ngp_tree ngp_tree_block X) v E ≡
 nested_generic_observation_index ngp_env ngp_tree ngp_tree_block ngp_copy ngp_origin
   let_projection_view (gAr ngp_env.1.(declarations) ngp_tree ngp_tree_block Y) v E.
Proof.
 intros goodX goodY.
 eapply (nested_generic_projection_substitution_candidates ngp_env ngp_tree ngp_tree_block
   ngp_copy ngp_origin let_projection_view _ X Y v E ngp_projection [] [tRel 1] ngp_sort 0
   [tRel 0; tInd (mkInd ngp_tree 0) [] []]).
 - reflexivity.
 - reflexivity.
 - exact goodX.
 - exact goodY.
 - change (context_subst (subst_instance [] ngp_family_block.(ind_params))
      [tInd (mkInd ngp_tree 0) [] []; tRel 0]
      (mk_ctx_subst (subst_instance [] ngp_family_block.(ind_params))
        [tInd (mkInd ngp_tree 0) [] []; tRel 0])).
   apply mk_ctx_subst_spec. reflexivity.
 - reflexivity.
 - cbn; lia.
 - reflexivity.
Qed.
End ComputedOrigin.
End ModelNestedProjectionParameterLetsTests.

(** A defined parameter lies between two assumptions. Semantic actuals contain
    only those assumptions, and a one-parameter recursive prefix selects A. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICCaseInstantiation.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetLogic SetTheory
  ModelNestedStagedConstructorLocality.
Import ModelNestedSourceTests.ModelNestedParameterLetsTests.
Module ModelNestedStagedConstructorLocalityTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedStagedConstructorLocality.ModelNestedStagedConstructorLocality Z C.
Import L.
Set Default Goal Selector "!".
Example mixed_parameter_assignment g v A B :
 A ∈ interp_sort v Sort.type0 -> B ∈ interp_sort v Sort.type0 ->
 sat_ctx g v
   (subst_env g v (List.rev (staged_value_variables [A;B])) 0 (staged_value_assignment [A;B]))
   (smash_context [] npl_mixed_params).
Proof.
 intros first second. apply staged_values_smashed_satisfied; [reflexivity|reflexivity|].
 split; [exact first|]. split; [exact second|exact ttS].
Qed.
Example mixed_parameter_prefix g v w A B :
 map (interp g w (subst_env g v (List.rev (staged_value_variables [A;B])) 0
   (staged_value_assignment [A;B])))
   (firstn 1 (to_extended_list (smash_context [] npl_mixed_params))) ≡ [A].
Proof. exact (staged_values_formal_prefix g v w npl_mixed_params [A;B] 1 eq_refl). Qed.
End ModelNestedStagedConstructorLocalityTests.

(** Actual Rose constructor membership is identified with its extracted
    observations without a source-model or conversion-soundness premise. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelNestedSourceExtraction
 NestedCompositionalOpening NestedSourceExtraction NestedRepeatedSpecializationTests
 NestedGenericHeadCapturesTests.
Import MetaRocq.SetModel.Nested.NestedGenericHeadCapturesTests.NestedCompositionalOpeningTests MetaRocq.SetModel.Nested.NestedGenericHeadCapturesTests.NestedParameterViewsTests.
From Stdlib Require Import ssreflect.
Module ModelNestedSourceExtractionTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedSourceExtraction.ModelNestedSourceExtraction Z C.
Import L.
Set Default Goal Selector "!".
Definition rose_templates := [[nco_field nsr_parameter];[nco_field (nsr_apply nrs_box [] 1 nsr_self)]].
Lemma rose_extracted_membership g actual : genv_ok g -> no_ind_occ nrs_marker.(inductive_mind) actual ->
 forall v E indices x,
 x ∈ ind_sem g nrs_rose_block nrs_rose_body [] v ([interp g v E actual] ++ indices) ↔
 nested_abstracted_constructor_values
   (nested_marker_env g nrs_marker nrs_rose [] [tRel 0] (subst_env g v [actual] 0 E)) v E nrs_rose_body
   (map (fun fields => source_constructor_term fields nrs_marker [] actual 0) rose_templates) indices x.
Proof.
 intros good absent v E indices x.
 refine (extracted_container_membership g npvt_recorded nrs_rose_name nrs_rose_block nrs_rose_body
   rose_templates nrs_marker actual eq_refl eq_refl eq_refl good eq_refl _ absent v E indices x).
 intros k cd found. destruct k as [|[|k]]; cbn in found; try discriminate; try (rw nth_error_nil in found; discriminate);
 inversion found; subst; reflexivity.
Qed.
Lemma rose_node_preserves_fields g actual : genv_ok g -> no_ind_occ nrs_marker.(inductive_mind) actual ->
 forall v E values indices,
 ctor_fits g (subst_instance_valuation [] v) nrs_rose_block nrs_rose_body [interp g v E actual] indices 1 values ↔
 nested_constructor_observation
   (nested_marker_env g nrs_marker nrs_rose [] [tRel 0] (subst_env g v [actual] 0 E)) v E
   (source_constructor_term [nco_field (nsr_apply nrs_box [] 1 nsr_self)] nrs_marker [] actual 0) values indices.
Proof.
 intros good absent v E values indices.
eapply (structural_extracted_constructor_fits npvt_recorded nrs_rose_name nrs_rose_block nrs_rose_body
   1 _ [nco_field (nsr_apply nrs_box [] 1 nsr_self)] nrs_marker actual g v E values indices);
 try exact good; try exact absent; try reflexivity.
 all: reflexivity.
Qed.
End ModelNestedSourceExtractionTests.

(** Both nested Rose and directly recursive List reach the actual global
    lookup through the extracted predicate operator, retaining its bound.
    Run 246: the extracted operator's fixed point is the unbounded one, so
    the comparison with the bounded [block_lfp] (design note R245) takes the
    bound and the monotonicity of the block operator as premises. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint ModelNestedExtractedFixedPoint
 NestedCompositionalOpening NestedRepeatedSpecializationTests NestedGenericHeadCapturesTests.
Import MetaRocq.SetModel.Nested.NestedGenericHeadCapturesTests.NestedCompositionalOpeningTests MetaRocq.SetModel.Nested.NestedGenericHeadCapturesTests.NestedParameterViewsTests MetaRocq.SetModel.Nested.NestedGenericHeadCapturesTests.NestedPolynomialOpeningTests MetaRocq.SetModel.Nested.NestedGenericHeadCapturesTests.NestedSourceExtractionTests.
From Stdlib Require Import ssreflect.
Module ModelNestedExtractedFixedPointTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedExtractedFixedPoint.ModelNestedExtractedFixedPoint Z C.
Import L.
Set Default Goal Selector "!".
Definition rose_templates := [[nco_field nsr_parameter];[nco_field (nsr_apply nrs_box [] 1 nsr_self)]].
Definition rose_step := extracted_recursive_step nrs_rose_name nrs_rose_block nrs_rose_body rose_templates nrs_marker.
Definition rose_predicate := extracted_predicate_operator nrs_rose_name nrs_rose_block nrs_rose_body rose_templates nrs_marker.
Lemma rose_candidate_exact g R w j args x :
 blockΨ g nrs_rose_name nrs_rose_block R w j args x ↔ rose_step g R w j args x.
Proof.
 unfold rose_step. eapply extracted_recursive_step_exact with (recorded:=npvt_recorded); reflexivity.
Qed.
Lemma rose_global_extracted g (good : genv_ok g)
 (bounded : ctor_mono (block_base g nrs_rose_name nrs_rose_block) nrs_rose_name nrs_rose_block)
 (monotone : forall R S, vfam_inv R -> vfam_inv S -> vfam_le R S ->
   vfam_le (blockΨ (block_base g nrs_rose_name nrs_rose_block) nrs_rose_name nrs_rose_block R) (blockΨ (block_base g nrs_rose_name nrs_rose_block) nrs_rose_name nrs_rose_block S))
 u v args x :
 x ∈ ind_of g nrs_rose_name nrs_rose_block nrs_rose u v args ↔
 x ∈ bbnd nrs_rose_block (subst_instance_valuation u v) 0 ∧
 nested_lfp (rose_predicate (block_base g nrs_rose_name nrs_rose_block))
 (subst_instance_valuation u v,(0,(args,x))).
Proof.
 unfold rose_predicate. eapply extracted_predicate_global_lookup with (recorded:=npvt_recorded);
 try reflexivity; [exact good|exact bounded|exact monotone].
Qed.
Definition list_predicate := extracted_predicate_operator npo_name npo_block npo_body [[];nse_list_fields] nrs_marker.
Lemma list_global_extracted g (good : genv_ok g)
 (bounded : ctor_mono (block_base g npo_name npo_block) npo_name npo_block)
 (monotone : forall R S, vfam_inv R -> vfam_inv S -> vfam_le R S ->
   vfam_le (blockΨ (block_base g npo_name npo_block) npo_name npo_block R) (blockΨ (block_base g npo_name npo_block) npo_name npo_block S))
 u v args x :
 x ∈ ind_of g npo_name npo_block npo_ind u v args ↔
 x ∈ bbnd npo_block (subst_instance_valuation u v) 0 ∧
 nested_lfp (list_predicate (block_base g npo_name npo_block))
 (subst_instance_valuation u v,(0,(args,x))).
Proof.
 unfold list_predicate. eapply extracted_predicate_global_lookup with (recorded:=fun _ => None);
 try reflexivity; [exact good|exact bounded|exact monotone].
Qed.
Lemma rose_no_parameter g R w x : rose_step g R w 0 [] x -> FalseS.
Proof. exact (fun bad => bad). Qed.
Lemma rose_missing_body g R w args x : rose_step g R w 1 args x -> FalseS.
Proof. exact (fun bad => bad). Qed.
End ModelNestedExtractedFixedPointTests.

(** The original constructor metadata of a relevant indexed singleton.
    Its unindexed family is shared, while its result guard retains the index. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetLogic SetTheory NestedMutualSyntax
 NestedMutualDeclarations ModelNestedSourceIndexGuard.
From Stdlib Require Import ssreflect.
Set Default Goal Selector "!".
Module SourceIndexDeclaration.
Inductive singleton (A : Set) : A -> Set := point : forall x, singleton A x.
End SourceIndexDeclaration.
Definition guard_name : aname := mkBindAnn nAnon Relevant.
Definition guard_kn : kername := (MPfile ["SourceIndexGuard"],"singleton").
Definition guard_parameter := {| nb_name := guard_name; nb_sort := Sort.type1; nb_type := tSort Sort.type0 |}.
Definition guard_index := {| nb_name := guard_name; nb_sort := Sort.type0; nb_type := tRel 0 |}.
Definition guard_constructor := ncv_argument guard_name Sort.type0 Sort.type0
 (nfv_constant (tRel 0)) (ncv_result [tRel 1;tRel 0]).
Definition guard_view := {| nbv_name := "singleton"; nbv_captures := []; nbv_indices := [guard_index];
 nbv_sort := Sort.type0; nbv_elimination := IntoAny; nbv_relevance := Relevant;
 nbv_constructors := [("point",guard_constructor)] |}.
Definition guard_block := nested_declaration_block guard_kn Monomorphic_ctx [guard_parameter] [guard_view] [].
Definition guard_body := nested_declaration_body guard_kn [] 1 [guard_parameter] 0 guard_view.
Definition guard_ctor := nested_declaration_constructor guard_kn [] 1 [guard_parameter] 0 Sort.type0 ("point",guard_constructor).
Module ModelNestedSourceIndexGuardTests (Import Z : IZFU).
Include ModelNestedSourceIndexGuard.ModelNestedSourceIndexGuard Z.
Import L.
Lemma singleton_guard g v A i x :
 source_result_guard g guard_block guard_body [] v [A;i] (ctor_val guard_body 0 [x]) ↔ x ≡ i.
Proof.
 pose proof (source_result_guard_fields g guard_block guard_body [] v [A;i] 0 guard_ctor [x]
   (ctor_val guard_body 0 [x]) eq_refl eq_refl (eqS_refl _) (eqS_refl _)) as result.
 change (source_result_guard g guard_block guard_body [] v [A;i] (ctor_val guard_body 0 [x]) ↔ [x] ≡ [i]) in result.
 split; intro h.
 - exact (fequal (fun l => hd ∅ l) (fstS result h)).
 - exact (sndS result (fequal (fun z => [z]) h)).
Qed.
Lemma singleton_member g v A x : x ∈ A ->
 ctor_val guard_body 0 [x] ∈ ind_sem g guard_block guard_body [] v [A;x].
Proof.
 intro present.
 change (ctor_sem guard_block guard_body 0 [] v ([A]++[x]) ∈
   ind_sem g guard_block guard_body [] v ([A]++[x])).
 apply ind_sem_intro; [reflexivity|]. cbn. split; [reflexivity|].
 split; [split; [exact present|exact ttS]|reflexivity].
Qed.
Lemma singleton_unindexed_shared g v A i x : x ∈ A ->
 ctor_val guard_body 0 [x] ∈ source_unindexed_family g guard_block guard_body [] v [A;i].
Proof.
 intro present.
 exact (fstS (fstS (source_index_guard_factorization g guard_block guard_body [] v [A;x]
   (ctor_val guard_body 0 [x]) eq_refl) (singleton_member g v A x present))).
Qed.
Theorem singleton_wrong_index_rejected g v A i x : (x ≡ i -> FalseS) ->
 ctor_val guard_body 0 [x] ∈ ind_sem g guard_block guard_body [] v [A;i] -> FalseS.
Proof.
 intros different member.
 have checked := sndS (fstS (source_index_guard_factorization g guard_block guard_body [] v [A;i]
   (ctor_val guard_body 0 [x]) eq_refl) member).
 exact (different (fstS (singleton_guard g v A i x) checked)).
Qed.
End ModelNestedSourceIndexGuardTests.
