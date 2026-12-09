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

(* ---- run 211: merged from ModelNestedConstructorObservationTests.v ---- *)
(** Semantic regressions for multiple constructors and result-index guards.
    The indexed metadata below exercises interpretation, not source typing. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedConstructorObservations
 NestedMutualDeclarations NestedMutualDeclarationsTests NestedMutualSyntaxTests
 NestedGenericCompilation NestedGenericMaterialCapturesTests NestedExpansionNumbering.
Module ModelNestedConstructorObservationTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Module Import M := ModelNestedConstructorObservations.ModelNestedConstructorObservations Z C.
Import L.
Set Default Goal Selector "!".
Definition list_body := nested_declaration_body nm_target [] 1 [] 1 nmd_list_view.
Example list_has_two_constructors : #|list_body.(ind_ctors)| = 2. Proof. reflexivity. Qed.
Theorem list_source_matches_finite_signature g v n :
 Constructors.observed_constructor_index_valid 2 n
   (constructor_observation_index g nmd_rose list_body [] v []) ->
 ind_sem g nmd_rose list_body [] v [] ≡
 Constructors.observed_constructor_family 2 n
   (constructor_observation_index g nmd_rose list_body [] v []).
Proof. intro valid. apply constructor_observation_auxiliary_realization; [reflexivity|cbn; lia|exact valid]. Qed.
Definition indexed_zero :=
 {| cstr_name := "zero"; cstr_args := []; cstr_indices := [tSort Sort.type0];
    cstr_type := tSort Sort.type0; cstr_arity := 0 |}.
Definition indexed_field := vass nm_name Sort.type1 (tSort Sort.type0).
Definition indexed_one :=
 {| cstr_name := "one"; cstr_args := [indexed_field]; cstr_indices := [tRel 0];
    cstr_type := tSort Sort.type0; cstr_arity := 1 |}.
Definition indexed_body :=
 {| ind_name := "indexed"; ind_indices := [indexed_field]; ind_sort := Sort.type0;
    ind_type := tSort Sort.type0; ind_type_sort := Sort.type1;
    ind_kelim := Some IntoAny; ind_ctors := [indexed_zero; indexed_one];
    ind_projs := []; ind_relevance := Relevant |}.
Lemma indexed_zero_observation_requires_index g v i :
 enc [] ∈ constructor_observation g nmd_rose indexed_body [] v [i] 0 ->
 i ≡ interp_sort (subst_instance_valuation [] v) Sort.type0.
Proof.
 intro member. apply (fstS (constructor_observation_values g nmd_rose indexed_body [] v [i] 0 _)) in member.
 destruct member as [bs [_ fits]]. unfold ctor_fits in fits. cbn in fits.
 destruct fits as [_ [_ indices]].
 exact (sym (fequal (fun xs : list ZFSet => hd ∅ xs) indices)).
Qed.
Lemma indexed_zero_observation_at_index g v :
 enc [] ∈ constructor_observation g nmd_rose indexed_body [] v
   [interp_sort (subst_instance_valuation [] v) Sort.type0] 0.
Proof.
 apply (sndS (constructor_observation_values g nmd_rose indexed_body [] v _ 0 _)).
 exists []. split; [reflexivity|]. unfold ctor_fits. cbn. repeat split; reflexivity.
Qed.
Section ComputedCopy.
Context {cf : checker_flags} {gc : GuardChecker}.
Definition source_choice := generic_source_observation_of_origin
 ngp_env ngp_tree ngp_tree_block ngp_copy ngp_origin.
Example compiled_source_constructor_count : gso_constructor_count _ _ _ _ source_choice = 1.
Proof. reflexivity. Qed.
Theorem compiled_projection_source_realization g v E n :
 Constructors.observed_constructor_index_valid 1 n
   (compiled_constructor_index ngp_env ngp_tree ngp_tree_block ngp_copy source_choice g v E) ->
 ind_sem g ngp_family_block ngp_family_body [] v
   [interp g v E (tInd (mkInd ngp_tree 0) [] []); E 0] ≡
 Constructors.observed_constructor_family 1 n
   (compiled_constructor_index ngp_env ngp_tree ngp_tree_block ngp_copy source_choice g v E).
Proof.
 intro valid. exact (compiled_constructor_auxiliary_realization
   ngp_env ngp_tree ngp_tree_block ngp_copy source_choice g v E n eq_refl valid).
Qed.
Theorem compiled_projection_index_bound v E :
 env_model ngp_env.1 ->
 satisfies (subst_instance_valuation [] v) (global_ext_constraints (ngp_env.1,ngp_family_block.(ind_universes))) ->
 tsat (genv_of ngp_env.1.(declarations)) (subst_instance_valuation [] v)
   (ptel ngp_family_block) junk
   (firstn ngp_family_block.(ind_npars)
     (generic_constructor_arguments ngp_copy (genv_of ngp_env.1.(declarations)) v E)) ->
 Constructors.observed_constructor_index_valid 1
   (lvl (subst_instance_valuation [] v) ngp_family_body.(ind_sort))
   (compiled_constructor_index ngp_env ngp_tree ngp_tree_block ngp_copy source_choice
     (genv_of ngp_env.1.(declarations)) v E).
Proof.
 intros modeled universes params.
 exact (compiled_constructor_index_bounded ngp_env ngp_tree ngp_tree_block ngp_copy source_choice
   v E modeled universes eq_refl params).
Qed.
Theorem compiled_projection_modeled_realization {gcc : GuardCheckerCorrect} v E :
 wf ngp_env.1 -> env_model ngp_env.1 ->
 consistent_instance_ext ngp_env ngp_family_block.(ind_universes) [] ->
 satisfies v (global_ext_constraints ngp_env) ->
 pars_fit (genv_of ngp_env.1.(declarations)) ngp_family_block (subst_instance_valuation [] v)
   (generic_constructor_arguments ngp_copy (genv_of ngp_env.1.(declarations)) v E) ->
 (genv_of ngp_env.1.(declarations)).(g_ind) (nncopy_ind ngp_copy) [] v
   (generic_constructor_arguments ngp_copy (genv_of ngp_env.1.(declarations)) v E) ≡
 Constructors.observed_constructor_family 1
   (lvl (subst_instance_valuation [] v) ngp_family_body.(ind_sort))
   (compiled_constructor_index ngp_env ngp_tree ngp_tree_block ngp_copy source_choice
     (genv_of ngp_env.1.(declarations)) v E).
Proof.
 intros wfenv modeled instance universes params.
 exact (compiled_modeled_source_realization ngp_env ngp_tree ngp_tree_block ngp_copy source_choice
   v E wfenv modeled instance universes params eq_refl ltac:(cbn;lia)).
Qed.
End ComputedCopy.
End ModelNestedConstructorObservationTests.

(* ---- run 211: merged from ModelNestedGenericObservationTests.v ---- *)
(** Residual indices are supplied to the generic telescope but are not encoded
    as source constructor fields. Their domain and result constraints remain. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySyntax.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedGenericObservation
 NestedUniformInstantiation NestedGenericHeadCapturesTests NestedMutualSyntaxTests NestedMutualDeclarations NestedMutualDeclarationsTests.
Import MetaRocq.SetModel.Nested.NestedGenericHeadCapturesTests.NestedUniformInstantiationTests MetaRocq.SetModel.Nested.NestedGenericHeadCapturesTests.ModelNestedConstructorParameterLetsTests.
Definition ngo_source := tProd nm_name Sort.type0 Sort.type0 (tRel 1)
 (tInd ngh_self [] [tRel 1;tRel 2]).
Definition ngo_call := it_mkProd_or_LetIn
 (nested_uniform_context [] 1 [tRel 1;tRel 0] nui_parameters) Sort.type0
 (nested_uniform_instance [] 1 [tRel 1;tRel 0] ngo_source).
Lemma ngo_shape : nested_constructor_telescope ngh_self ngo_source.
Proof. repeat constructor. Qed.
Module ModelNestedGenericObservationTests (Import Z : IZFU).
Module NC := NoChoice Z.
Include ModelNestedGenericObservation.ModelNestedGenericObservation Z NC.
Import L.
Set Default Goal Selector "!".
Example ngo_residual_and_field g v A x y : x ∈ A -> y ∈ A ->
 nested_constructor_observation g v (scons x (scons A junk)) ngo_call [x;y] [x;A].
Proof. intros hx hy. split; [exact hx|]. split; [exact hy|]. split; reflexivity. Qed.
Example ngo_residual_required g v A x y :
 nested_constructor_observation g v (scons x (scons A junk)) ngo_call [x;y] [x;A] -> x ∈ A.
Proof. intros [hx _]. exact hx. Qed.
Example ngo_residual_result_retained g v A x y z :
 nested_constructor_observation g v (scons x (scons A junk)) ngo_call [x;y] [z;A] -> x ≡ z.
Proof. intros [_ [_ [_ result]]]. exact (fequal (fun values => nth 0 values ∅) result). Qed.
Example ngo_erased_residual_value g v A x y : x ∈ A -> y ∈ A ->
 nested_generic_observed_values g v (scons x (scons A junk)) ngh_body [ngo_call] [x] [x;A]
 (ctor_val ngh_body 0 [y]).
Proof. intros hx hy. exists 0. exists [y]. split; [reflexivity|exact (ngo_residual_and_field g v A x y hx hy)]. Qed.
Example ngo_supplied_equation g v E values result :
 nested_constructor_observation g v E ngo_call (map (interp g v E) [tRel 0] ++ values) result ↔
 (tsat g v (List.rev (nested_uniform_context [] 1 [tRel 1;tRel 0] nui_parameters)) E
    (map (interp g v E) [tRel 0]) ∧
  nested_constructor_observation g v E (nested_constructor_instance [] [tRel 1;tRel 0] ngo_source) values result).
Proof.
 exact (nested_generic_observation_supplied g v [] 1 [tRel 1;tRel 0] nui_parameters Sort.type0 ngh_self ngo_source
   eq_refl ngo_shape E values result).
Qed.
Example ngo_no_extra_field_for_parameter g v A x y z :
 nested_constructor_observation g v (scons x (scons A junk)) ngo_call [x;y;z] [x;A] -> FalseS.
Proof. intros [_ [_ [length _]]].
 exact (transpS (fun n => match n with 0 => FalseS | S _ => TrueS end)
   (fequal (@List.length ZFSet) length) ttS).
Qed.
Section CheckedAlias.
Context {cf : checker_flags} (wfenv : wf ncp_env.1) (modeled : env_model ncp_env.1)
 (injectivity : DeepTypeCtorInjStatement ncp_env) (heads : DeclarativeNeutralInjectivity ncp_env)
 {normalization : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn ncp_env}.
Let g := genv_of ncp_env.1.(declarations).
Example ngo_checked_parameter_alias v E x :
 satisfies v (global_ext_constraints ncp_env) ->
 sat_ctx g v (subst_env g v [tRel 0] 0 E) [nested_binder_decl nmd_parameter]@[[]] ->
 x ∈ ind_sem g ncp_block ncp_body [] v [E 0] ↔
 nested_generic_observed_values
   (nested_actual_marker_environment g nm_target ncp_block ngh_self 0 [] [tRel 0] v E) v E ncp_body
   [it_mkProd_or_LetIn (nested_uniform_context [] 0 [tRel 0] ncp_block.(ind_params))
     ncp_body.(ind_sort)@[[]] (nested_uniform_instance [] 0 [tRel 0] ncp_residual)]
   [E 0] [E 0] x.
Proof.
 destruct (ncp_typed wfenv) as [T typed].
 apply (nested_generic_container_source wfenv injectivity heads g
   (sound_in ncp_env.1 ncp_env.2 ncp_env.1 modeled wfenv eq_refl).2
   nm_target ncp_block ncp_body ngh_self 0 [] [tRel 0] [ncp_residual]).
 - reflexivity.
 - constructor.
 - repeat constructor; discriminate.
 - apply genv_of_ok.
 - reflexivity.
 - intros [|k] cd found; cbn in found; [|destruct k; discriminate]. inversion found; reflexivity.
 - repeat constructor.
 - reflexivity.
 - constructor; [split; [exact ncp_abstract_residual|exists T; exact typed]|constructor].
 - reflexivity.
Qed.
Example ngo_checked_generic_witness v E x :
 satisfies v (global_ext_constraints ncp_env) ->
 sat_ctx g v (subst_env g v [tRel 0] 0 E) [nested_binder_decl nmd_parameter]@[[]] ->
 x ∈ E 0 ->
 nested_generic_observed_values
   (nested_actual_marker_environment g nm_target ncp_block ngh_self 0 [] [tRel 0] v E) v E ncp_body
   [it_mkProd_or_LetIn (nested_uniform_context [] 0 [tRel 0] ncp_block.(ind_params))
     ncp_body.(ind_sort)@[[]] (nested_uniform_instance [] 0 [tRel 0] ncp_residual)]
   [E 0] [E 0] (ctor_val ncp_body 0 [x]).
Proof.
 intros hv hE hx. apply (fstS (ngo_checked_parameter_alias v E _ hv hE)).
 change (ctor_sem ncp_block ncp_body 0 [] v ([E 0] ++ [x]) ∈ ind_sem g ncp_block ncp_body [] v ([E 0] ++ [])).
 eapply ind_sem_intro; [reflexivity|]. split; [reflexivity|]. split; [split; [exact hx|exact ttS]|reflexivity].
Qed.
End CheckedAlias.
End ModelNestedGenericObservationTests.

(* ---- run 211: merged from ModelNestedObservationRecoveryTests.v ---- *)
(** Observation data are recovered from an actual recursive record. They are
    absent from the outer constructor encoding and cannot be recovered
    without the source constraint. *)
From Stdlib Require Import List ssreflect Lia.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedConstrainedFibres.
Import MetaRocq.SetModel.Nested.ModelNestedConstrainedFibres.ModelNestedObservationRecovery.
Import ListNotations.
Module ModelNestedObservationRecoveryTests (Import Z : IZFU).
Include ModelNestedObservationRecovery.ModelNestedObservationRecovery Z.
Import L.
Set Default Goal Selector "!".
Definition record A payload := ⟨tag 0;enc [A;payload]⟩.
Definition assembly (_ : ZFSet) (_ : nat) (_ : ZFSet) (h : nat -> ZFSet -> ZFSet) := [h 0 ∅].
Definition observation (_ : ZFSet) (_ : nat) (values : list ZFSet) := dnth 0 (psnd (hd ∅ values)).
Definition domains (_ : ZFSet) (_ : nat) (_ : nat) (_ : ZFSet) := oneS.
Definition source_constraint := observation_node_constraint (fun _ => 1) assembly observation.
Lemma code_observation A payload : dnth 0 (psnd (record A payload)) ≡ A.
Proof.
 unfold record. refine (trans (fequal (dnth 0) (psnd_pair _ _)) _).
 exact (dnth_enc 0 [A;payload] ltac:(cbn;lia)).
Qed.
Example stored_child_admissible i c A payload : source_constraint i c A (fun _ _ => record A payload).
Proof.
 apply (sndS (observation_node_constraint_fields (fun _ => 1) assembly observation
   (fun _ _ _ _ => eq_refl) i c A (fun _ _ => record A payload))).
 exact (sym (code_observation A payload)).
Qed.
Example outer_encoding_does_not_store_observation i c A B h :
 observation_node assembly i c A h ≡ observation_node assembly i c B h.
Proof. reflexivity. Qed.
Lemma source_constraint_recovers_data_and_children i c c' A B h h' :
 source_constraint i c A h -> source_constraint i c' B h' ->
 observation_node assembly i c A h ≡ observation_node assembly i c' B h' ->
 c ≡ c' ∧ A ≡ B ∧ (forall p d, p < 1 -> d ∈ oneS -> h p d ≡ h' p d).
Proof.
 intros admissible admissible' equal.
 refine (observation_node_inj 1 (fun _ => 1) assembly observation domains
   (fun _ _ _ _ => eq_refl) i c c' A B h h' admissible admissible' _ equal).
 intros k data f f' fields p d hp hd. assert (p = 0) by lia. subst p.
 apply in_oneS in hd.
 exact (transpS (fun z => f 0 z ≡ f' 0 z) (sym hd) (fequal (List.hd ∅) fields)).
Qed.
End ModelNestedObservationRecoveryTests.

(* ---- run 211: merged from ModelNestedObservedChildrenTests.v ---- *)
(** Projection observations retain a type code and forget both a recursive
    payload and unused captures. Reconstruction still enforces family bounds. *)
From Stdlib Require Import List ssreflect Lia.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedTypedReconstruction.
Import MetaRocq.SetModel.Nested.ModelNestedTypedReconstruction.ModelNestedObservedChildren.
Import ListNotations.
Module ModelNestedObservedChildrenTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedObservedChildren.ModelNestedObservedChildren Z C.
Import L.
Set Default Goal Selector "!".
Definition projection_observe (_ : nat) (args : list ZFSet) :=
 dnth 0 (psnd (List.nth 0 args ∅)).
Definition captured A payload := ⟨tag 0;enc [A;payload]⟩.
Lemma projection_observe_value j A payload extra :
 projection_observe j (captured A payload :: extra) ≡ A.
Proof.
 unfold projection_observe, captured. cbn [List.nth].
 refine (trans (fequal (dnth 0) (psnd_pair _ _)) _).
 exact (dnth_enc 0 [A;payload] ltac:(cbn;lia)).
Qed.
Lemma different_captures_same_index j A payload payload' extra extra' :
 telescope_observed_index projection_observe j (captured A payload :: extra) ≡
 telescope_observed_index projection_observe j (captured A payload' :: extra').
Proof.
 apply (fequal (fun a => ⟨tag j;a⟩)).
 exact (trans (projection_observe_value _ _ _ _) (sym (projection_observe_value _ _ _ _))).
Qed.
Theorem reconstruction_after_capture_change md w Q j A payload payload' extra extra' x :
 telescope_bounded_candidate md (telescope_observed_candidate projection_observe Q) (wabs md w)
   j (captured A payload :: extra) x ->
 rebuilt_child md w (telescope_bounded_candidate md (telescope_observed_candidate projection_observe Q))
   j (captured A payload' :: extra') x.
Proof.
 intro member. apply telescope_observed_children_backward.
 refine (transpS (fun index => telescope_observed_children md w Q (index,x))
   (different_captures_same_index j A payload payload' extra extra') _).
 exact (telescope_observed_children_forward md w projection_observe Q _ _ _ member).
Qed.
Example raw_argument_length_need_not_be_preserved j A payload :
 telescope_observed_index projection_observe j [captured A payload] ≡
 telescope_observed_index projection_observe j [captured A ∅;∅;A].
Proof. apply different_captures_same_index. Qed.
End ModelNestedObservedChildrenTests.
