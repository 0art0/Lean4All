(* Distributed under the terms of the MIT license. *)
(** A fixed phantom value must not become a recursive administrative index.
    These scope/expansion fixtures make no generated-typing claim. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICUnivSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedUnaryObservations NestedGenericMaterialCaptures NestedGenericHeadCaptures
 NestedGenericHeadCapturesTests NestedGenericCopyCaptures NestedGenericPositivity NestedGenericExpansion
 NestedExpansionNumbering NestedPositivityExpansion NestedMutualSyntax NestedMutualDeclarations NestedMutualDeclarationsTests NestedMutualSyntaxTests
 NestedCapturePruning NestedCaptureNonrecursive NestedCaptureMinimalityTests NestedCapturePruningTests.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Definition ngm_params := [nmd_parameter; nmd_bind (tRel 0)].
Definition ngm_constructor := ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant (tRel 1))
 (ncv_result [tRel 2;tRel 1]).
Definition ngm_view := {| nbv_name := "phantom_value"; nbv_captures := []; nbv_indices := [];
 nbv_sort := Sort.type0; nbv_elimination := IntoAny; nbv_relevance := Relevant;
 nbv_constructors := [("make",ngm_constructor)] |}.
Definition ngm_block := nested_declaration_block nm_target Monomorphic_ctx ngm_params [ngm_view] [].
Definition ngm_body := nested_declaration_body nm_target [] 2 ngm_params 0 ngm_view.
Definition ngm_recursive := tInd (mkInd nm_source 0) [] [].
Definition ngm_context := [vass nm_name Sort.type0 ngm_recursive].
Definition ngm_abstracted := tProd nm_name Sort.type0 Sort.type0 (tRel 1) (tInd ngh_self [] []).
Definition ngm_copy := {| nncopy_ind := mkInd nm_target 0; nncopy_instance := [];
 nncopy_arguments := [ngm_recursive;tRel 0]; nncopy_marker := ngh_self;
 nncopy_constructors := [nnc_field nm_name Sort.type0 Sort.type0 (nnf_recursive 0 []) (nnc_result [])] |}.
Definition ngm_env := (mk_global_env ContextSet.empty [(nm_target,InductiveDecl ngm_block)]
 Retroknowledge.empty,Monomorphic_ctx).
Section Copy.
Context {cf : checker_flags} {gc : GuardChecker}.
Definition ngm_origin : generic_copy_origin ngm_env nm_source nmd_rose ngm_copy.
Proof.
 refine (@Build_generic_copy_origin ngm_env nm_source nmd_rose ngm_copy ngm_context []
   _ _ _ ngm_block ngm_body 2 _ _ _ _ _ _ _ _ _).
 - repeat constructor.
 - reflexivity.
 - reflexivity.
 - split; [now left|reflexivity].
 - reflexivity.
 - reflexivity.
 - cbn. lia.
 - cbn. lia.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - constructor; [|constructor]. exists ngm_abstracted. split.
   + split; [reflexivity|].
     change (abstract_nested_constructor ngm_env (mkInd nm_target 0) ngh_self [] 2
       [tRel 1;tRel 0] (smash_context [] ngm_block.(ind_params))
       (tProd nm_name Sort.type0 Sort.type0 (tRel 1)
         (tInd (mkInd nm_target 0) [] [tRel 2;tRel 1])) ngm_abstracted).
     eapply anc_product; [apply anc_closed; reflexivity|].
     apply anc_recursive; repeat constructor; try (eexists; split; [apply up_reduct_red, pos_red_refl|apply up_of_refl]).
   + rewrite (nested_generic_constructor_instance_all [] (nncopy_arguments ngm_copy)
       ngm_block ngm_body ngm_abstracted ltac:(reflexivity)).
     unfold nested_constructor_instance. rewrite (closedu_subst_instance [] ngm_abstracted eq_refl).
     change (generic_container_expansion ngm_env nm_source nmd_rose [(ngh_self,[])]
       ngm_context ngh_self [] (tProd nm_name Sort.type0 Sort.type0 ngm_recursive (tInd ngh_self [] []))
       (nec_field nm_name Sort.type0 Sort.type0 (nef_recursive 0 []) (nec_result []))).
     apply gce_field; [eapply gfe_recursive; [reflexivity|reflexivity|constructor]|].
     apply gce_result. constructor.
Defined.
Definition ngm_material := generic_material_capture_total ngm_env nm_source nmd_rose
 ngm_copy ngm_origin [] (fun _ => false) eq_refl.
Example ngm_prefix_forces_recursive_local :
 capture_prune ngm_context (generic_head_capture_roots ngm_env nm_source nmd_rose
   ngm_copy ngm_origin []) (fun _ => false) = Some [true].
Proof. reflexivity. Qed.
Example ngm_material_drops_phantom_local : gmcp_mask _ _ _ _ _ _ _ ngm_material = [false].
Proof. reflexivity. Qed.
Example ngm_material_is_nonrecursive :
 All (fun d => capture_block_free nm_source d)
   (capture_context (gmcp_mask _ _ _ _ _ _ _ ngm_material) ngm_context).
Proof. constructor. Qed.
End Copy.

(** The corresponding source nested block is rejected by the public kernel:
    the recursive argument [y] is captured as a uniform parameter of the inner
    nested container, which the [rc_notin] condition excludes (as the paper's
    [pos_arg_is_nested] does). It remains a model-side material-capture
    fixture. *)
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateNestedKernelTests.
Definition ngm_outer_constructor :=
 ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant (tRel 0))
 (ncv_argument nm_name Sort.type0 Sort.type0
   (nfv_constant (PCUICAst.tInd (mkInd nm_target 0) [] [PCUICAst.tRel 1;PCUICAst.tRel 0]))
   (ncv_result [PCUICAst.tRel 2])).
Definition ngm_outer_view := {| nbv_name := "outer"; nbv_captures := []; nbv_indices := [];
 nbv_sort := Sort.type0; nbv_elimination := IntoAny; nbv_relevance := Relevant;
 nbv_constructors := [("make_outer",ngm_outer_constructor)] |}.
Definition ngm_outer_block := nested_declaration_block nm_source Monomorphic_ctx [nmd_parameter] [ngm_outer_view] [].
Definition ngm_tree_kn := ngh_target.(inductive_mind).
Definition ngm_tree_view := {| nbv_name := "tree"; nbv_captures := []; nbv_indices := [];
 nbv_sort := Sort.type0; nbv_elimination := IntoAny; nbv_relevance := Relevant;
 nbv_constructors := [("leaf",ncv_result []);
   ("node",ncv_argument nm_name Sort.type0 Sort.type0
     (nfv_constant (PCUICAst.tInd (mkInd nm_source 0) [] [PCUICAst.tInd (mkInd ngm_tree_kn 0) [] []]))
     (ncv_result []))] |}.
Definition ngm_tree_block := nested_declaration_block ngm_tree_kn Monomorphic_ctx [] [ngm_tree_view] [].
Definition ngm_public_source := mk_global_env ContextSet.empty
 [(ngm_tree_kn,InductiveDecl ngm_tree_block);(nm_source,InductiveDecl ngm_outer_block);
  (nm_target,InductiveDecl ngm_block)] Retroknowledge.empty.
Example ngm_public_erasure_present : isSome (trans_global_env ngm_public_source) = true.
Proof. vm_compute. reflexivity. Qed.
Definition ngm_public_environment :=
 match trans_global_env ngm_public_source with Some env => env | None => Ast.Env.empty_global_env end.

(** A dependency removed by a certified beta step, not merely a phantom or let. *)
Definition ngm_beta_type :=
 PCUICAst.tApp nm_name Sort.type0 (Sort.super Sort.type0)
   (PCUICAst.tRel 1) (PCUICAst.tSort Sort.type0)
   (PCUICAst.tLambda nm_name Sort.type0 (Sort.super Sort.type0)
     (PCUICAst.tRel 1) (PCUICAst.tSort Sort.type0) (PCUICAst.tRel 2)) (PCUICAst.tRel 0).
Definition ngm_beta_constructor :=
 ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant ngm_beta_type) (ncv_result [PCUICAst.tRel 2;PCUICAst.tRel 1]).
Definition ngm_beta_view := {| nbv_name := "beta_value"; nbv_captures := []; nbv_indices := [];
 nbv_sort := Sort.type0; nbv_elimination := IntoAny; nbv_relevance := Relevant;
 nbv_constructors := [("make_beta",ngm_beta_constructor)] |}.
Definition ngm_beta_block := nested_declaration_block nm_target Monomorphic_ctx ngm_params [ngm_beta_view] [].
Definition ngm_beta_public_source := mk_global_env ContextSet.empty
 [(ngm_tree_kn,InductiveDecl ngm_tree_block);(nm_source,InductiveDecl ngm_outer_block);
  (nm_target,InductiveDecl ngm_beta_block)] Retroknowledge.empty.
Definition ngm_beta_public_environment :=
 match trans_global_env ngm_beta_public_source with Some env => env | None => Ast.Env.empty_global_env end.

Definition ngm_beta_env := (mk_global_env ContextSet.empty [(nm_target,InductiveDecl ngm_beta_block)]
 Retroknowledge.empty,Monomorphic_ctx).
Definition ngm_beta_body := nested_declaration_body nm_target [] 1 ngm_params 0 ngm_beta_view.
Definition ngm_beta_abstracted := tProd nm_name Sort.type0 Sort.type0 ngm_beta_type (tInd ngh_self [] []).
Definition ngm_beta_instantiated :=
 tApp nm_name Sort.type0 (Sort.super Sort.type0) ngm_recursive (tSort Sort.type0)
   (tLambda nm_name Sort.type0 (Sort.super Sort.type0) ngm_recursive (tSort Sort.type0) ngm_recursive) (tRel 0).
Section BetaCopy.
Context {cf : checker_flags} {gc : GuardChecker}.
Definition ngm_beta_origin : generic_copy_origin ngm_beta_env nm_source nmd_rose ngm_copy.
Proof.
 refine (@Build_generic_copy_origin ngm_beta_env nm_source nmd_rose ngm_copy ngm_context []
   _ _ _ ngm_beta_block ngm_beta_body 2 _ _ _ _ _ _ _ _ _).
 - repeat constructor.
 - reflexivity.
 - reflexivity.
 - split; [now left|reflexivity].
 - reflexivity.
 - reflexivity.
 - cbn. lia.
 - cbn. lia.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - constructor; [|constructor]. exists ngm_beta_abstracted. split.
   + split; [reflexivity|].
     change (abstract_nested_constructor ngm_beta_env (mkInd nm_target 0) ngh_self [] 2
       [tRel 1;tRel 0] (smash_context [] ngm_beta_block.(ind_params))
       (tProd nm_name Sort.type0 Sort.type0 ngm_beta_type
         (tInd (mkInd nm_target 0) [] [tRel 2;tRel 1])) ngm_beta_abstracted).
     eapply anc_product; [apply anc_closed; reflexivity|].
     apply anc_recursive; repeat constructor; try (eexists; split; [apply up_reduct_red, pos_red_refl|apply up_of_refl]).
   + rewrite (nested_generic_constructor_instance_all [] (nncopy_arguments ngm_copy)
       ngm_beta_block ngm_beta_body ngm_beta_abstracted ltac:(reflexivity)).
     unfold nested_constructor_instance. rewrite (closedu_subst_instance [] ngm_beta_abstracted eq_refl).
     change (generic_container_expansion ngm_beta_env nm_source nmd_rose [(ngh_self,[])]
       ngm_context ngh_self [] (tProd nm_name Sort.type0 Sort.type0 ngm_beta_instantiated (tInd ngh_self [] []))
       (nec_field nm_name Sort.type0 Sort.type0 (nef_recursive 0 []) (nec_result []))).
     apply gce_field.
     * eapply gfe_reduction with (reduct := ngm_recursive).
       -- eapply pos_red_step; [apply pos_beta|constructor].
       -- eapply gfe_recursive; [reflexivity|reflexivity|constructor].
     * apply gce_result. constructor.
Defined.
Definition ngm_beta_material := generic_material_capture_total ngm_beta_env nm_source nmd_rose
 ngm_copy ngm_beta_origin [] (fun _ => false) eq_refl.
(** The computed beta-reduced copy carries its generic positivity proof. *)
Definition ngm_beta_material_positive :=
 generic_material_sources_positive _ _ _ _ _ (gmcp_sources _ _ _ _ _ _ _ ngm_beta_material).
Example ngm_beta_material_drops_recursive_local : gmcp_mask _ _ _ _ _ _ _ ngm_beta_material = [false].
Proof. reflexivity. Qed.
End BetaCopy.

(** A neutral projection is not removable by beta/zeta normalization. *)
Definition ngp_sort := Sort.super Sort.type0.
Definition ngp_name label : kername := (MPfile [],label).
Definition ngp_capsule := ngp_name "projection_capture_capsule".
Definition ngp_family := ngp_name "projection_capture_family".
Definition ngp_outer := ngp_name "projection_capture_outer".
Definition ngp_tree := ngp_name "projection_capture_tree".
Definition ngp_parameter := {| nb_name := nm_name; nb_sort := Sort.super ngp_sort; nb_type := tSort ngp_sort |}.
Definition ngp_bind s t := {| nb_name := nm_name; nb_sort := s; nb_type := t |}.
Definition ngp_app kn args := PCUICAst.tInd (mkInd kn 0) [] args.
Definition ngp_projection := mkProjection (mkInd ngp_capsule 0) 1 0.
Definition ngp_code c := PCUICAst.tProj ngp_projection [] [tRel 1] ngp_sort c.
Definition ngp_capsule_constructor :=
 ncv_argument (mkBindAnn (nNamed "code") Relevant) ngp_sort ngp_sort (nfv_constant (tSort Sort.type0))
 (ncv_argument (mkBindAnn (nNamed "payload") Relevant) ngp_sort ngp_sort (nfv_constant (tRel 1)) (ncv_result [tRel 2])).
Definition ngp_view name sort ctor := {| nbv_name := name; nbv_captures := []; nbv_indices := [];
 nbv_sort := sort; nbv_elimination := IntoAny; nbv_relevance := Relevant;
 nbv_constructors := [("make",ctor)] |}.
Definition ngp_capsule_body := nested_declaration_body ngp_capsule [] 1 [ngp_parameter] 0
 (ngp_view "capsule" ngp_sort ngp_capsule_constructor).
Definition ngp_capsule_record : one_inductive_body :=
 {| ind_name := ngp_capsule_body.(ind_name); ind_indices := []; ind_sort := ngp_sort;
    ind_type_sort := ngp_capsule_body.(ind_type_sort); ind_type := ngp_capsule_body.(ind_type); ind_kelim := Some IntoAny;
    ind_ctors := ngp_capsule_body.(ind_ctors); ind_relevance := Relevant;
    ind_projs := [{| proj_name := "code"; proj_sort := ngp_sort; proj_relevance := Relevant; proj_type := tSort Sort.type0 |};
                 {| proj_name := "payload"; proj_sort := ngp_sort; proj_relevance := Relevant; proj_type := tRel 1 |}] |}.
Definition ngp_capsule_block : mutual_inductive_body :=
 {| ind_finite := BiFinite; ind_npars := 1; ind_npars_rec := 1;
    ind_params := nested_binders_context [ngp_parameter]; ind_bodies := [ngp_capsule_record];
    ind_universes := Monomorphic_ctx; ind_variance := None |}.
Definition ngp_family_params := [ngp_parameter; ngp_bind ngp_sort (ngp_app ngp_capsule [tRel 0])].
Definition ngp_family_constructor := ncv_argument nm_name Sort.type0 Sort.type0
 (nfv_constant (ngp_code (tRel 0))) (ncv_result [tRel 2;tRel 1]).
Definition ngp_family_block := nested_declaration_block ngp_family Monomorphic_ctx ngp_family_params
 [ngp_view "family" Sort.type0 ngp_family_constructor] [].
Definition ngp_outer_constructor := ncv_argument nm_name ngp_sort ngp_sort
 (nfv_constant (ngp_app ngp_capsule [tRel 0]))
 (ncv_argument nm_name Sort.type0 ngp_sort
   (nfv_constant (ngp_app ngp_family [tRel 1;tRel 0])) (ncv_result [tRel 2])).
Definition ngp_outer_block := nested_declaration_block ngp_outer Monomorphic_ctx [ngp_parameter]
 [ngp_view "outer" ngp_sort ngp_outer_constructor] [].
Definition ngp_tree_view := {| nbv_name := "tree"; nbv_captures := []; nbv_indices := [];
 nbv_sort := ngp_sort; nbv_elimination := IntoAny; nbv_relevance := Relevant;
 nbv_constructors := [("leaf",ncv_result []);("node",ncv_argument nm_name ngp_sort ngp_sort
   (nfv_constant (ngp_app ngp_outer [ngp_app ngp_tree []])) (ncv_result []))] |}.
Definition ngp_tree_block := nested_declaration_block ngp_tree Monomorphic_ctx [] [ngp_tree_view] [].
Definition ngp_public_source := mk_global_env ContextSet.empty
 [(ngp_tree,InductiveDecl ngp_tree_block); (ngp_outer,InductiveDecl ngp_outer_block);
  (ngp_family,InductiveDecl ngp_family_block); (ngp_capsule,InductiveDecl ngp_capsule_block)] Retroknowledge.empty.
Definition ngp_public_environment :=
 match trans_global_env ngp_public_source with Some env => env | None => Ast.Env.empty_global_env end.

From MetaRocq.SetModel Require Import NestedCaptureMinimality.
Definition ngp_context := [vass nm_name ngp_sort (ngp_app ngp_capsule [ngp_app ngp_tree []])].
Definition ngp_material_code :=
 PCUICAst.tProj ngp_projection [] [ngp_app ngp_tree []] ngp_sort (tRel 0).
Definition ngp_material_constructor := tProd nm_name Sort.type0 Sort.type0
 ngp_material_code (PCUICAst.tInd ngh_self [] []).
Example ngp_code_is_owner_free : no_ind_occ ngp_tree ngp_material_code = true.
Proof. reflexivity. Qed.
Example ngp_neutral_capture_required :
 capture_prune ngp_context [ngp_material_constructor] (fun _ => false) = Some [true].
Proof. reflexivity. Qed.
Example ngp_neutral_capture_obstruction mask :
 capture_check ngp_context [ngp_material_constructor] (fun _ => false) mask ->
 capture_only (capture_block_free ngp_tree) mask ngp_context = false.
Proof. eapply (capture_prune_only_obstruction _ _ _ [true]); reflexivity. Qed.

From MetaRocq.SetModel Require Import SupportedDec.
Example ngp_preserves_independence_restrictions :
 supported_declb ngp_capsule ngp_capsule_block = true /\
 supported_declb ngp_family ngp_family_block = true /\
 supported_declb ngp_outer ngp_outer_block = true /\
 supported_declb ngp_tree ngp_tree_block = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

Definition ngp_family_body := nested_declaration_body ngp_family [] 2 ngp_family_params 0
 (ngp_view "family" Sort.type0 ngp_family_constructor).
Definition ngp_env := (mk_global_env ContextSet.empty
 [(ngp_family,InductiveDecl ngp_family_block);(ngp_capsule,InductiveDecl ngp_capsule_block)]
 Retroknowledge.empty,Monomorphic_ctx).
Definition ngp_abstracted := tProd nm_name Sort.type0 Sort.type0
 (ngp_code (tRel 0)) (PCUICAst.tInd ngh_self [] []).
Definition ngp_copy := {| nncopy_ind := mkInd ngp_family 0; nncopy_instance := [];
 nncopy_arguments := [ngp_app ngp_tree [];tRel 0]; nncopy_marker := ngh_self;
 nncopy_constructors := [nnc_field nm_name Sort.type0 Sort.type0
   (nnf_closed ngp_material_code) (nnc_result [])] |}.
Section NeutralCopy.
Context {cf : checker_flags} {gc : GuardChecker}.
Definition ngp_origin : generic_copy_origin ngp_env ngp_tree ngp_tree_block ngp_copy.
Proof.
 refine (@Build_generic_copy_origin ngp_env ngp_tree ngp_tree_block ngp_copy ngp_context []
   _ _ _ ngp_family_block ngp_family_body 2 _ _ _ _ _ _ _ _ _).
 - repeat constructor.
 - reflexivity.
 - reflexivity.
 - split; [now left|reflexivity].
 - reflexivity.
 - reflexivity.
 - cbn. lia.
 - cbn. lia.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - constructor; [|constructor]. exists ngp_abstracted. split.
   + split; [reflexivity|].
     change (abstract_nested_constructor ngp_env (mkInd ngp_family 0) ngh_self [] 2
       [tRel 1;tRel 0] (smash_context [] ngp_family_block.(ind_params))
       (tProd nm_name Sort.type0 Sort.type0 (ngp_code (tRel 0))
         (tInd (mkInd ngp_family 0) [] [tRel 2;tRel 1])) ngp_abstracted).
     eapply anc_product; [apply anc_closed; reflexivity|].
     apply anc_recursive; repeat constructor; try (eexists; split; [apply up_reduct_red, pos_red_refl|apply up_of_refl]).
   + rewrite (nested_generic_constructor_instance_all [] (nncopy_arguments ngp_copy)
       ngp_family_block ngp_family_body ngp_abstracted ltac:(reflexivity)).
     unfold nested_constructor_instance. rewrite (closedu_subst_instance [] ngp_abstracted eq_refl).
     change (generic_container_expansion ngp_env ngp_tree ngp_tree_block [(ngh_self,[])]
       ngp_context ngh_self [] (tProd nm_name Sort.type0 Sort.type0 ngp_material_code (tInd ngh_self [] []))
       (nec_field nm_name Sort.type0 Sort.type0 (nef_closed ngp_material_code) (nec_result []))).
     apply gce_field; [apply gfe_closed; reflexivity|].
     apply gce_result. constructor.
Defined.
Definition ngp_material := generic_material_capture_total ngp_env ngp_tree ngp_tree_block
 ngp_copy ngp_origin [] (fun _ => false) eq_refl.
Example ngp_material_preserves_neutral_dependency : gmcp_mask _ _ _ _ _ _ _ ngp_material = [true].
Proof. reflexivity. Qed.
Example ngp_material_is_not_block_free :
 capture_only (capture_block_free ngp_tree) (gmcp_mask _ _ _ _ _ _ _ ngp_material) ngp_context = false.
Proof. reflexivity. Qed.
End NeutralCopy.

Example ngm_beta_public_erasure_present : isSome (trans_global_env ngm_beta_public_source) = true.
Proof. vm_compute. reflexivity. Qed.
Example ngp_public_erasure_present : isSome (trans_global_env ngp_public_source) = true.
Proof. vm_compute. reflexivity. Qed.
Example ngp_public_contains_four_declarations : #|ngp_public_environment.(Ast.Env.declarations)| = 4.
Proof. vm_compute. reflexivity. Qed.

(** Observation descriptors are computed from the compiler origin, not supplied
    as semantic factorization premises. Other shapes remain accepted sources. *)
Example ngp_compiler_observation_is_projection :
 match generic_material_unary_view _ _ _ _ ngp_origin with
 | Some view => uov_type _ view = ngp_code (tRel 0)
 | None => False
 end.
Proof. vm_compute. reflexivity. Qed.
Example ngp_multifield_observation_deferred :
 unary_observation_extract ngp_capsule_record = None.
Proof. vm_compute. reflexivity. Qed.

Example ngp_capsule_type_observation_computed :
 match first_sort_observation_extract ngp_capsule_record with
 | Some view => fsov_sort _ view = Sort.type0
 | None => False
 end.
Proof. vm_compute. reflexivity. Qed.
Example ngp_type_observation_cache_unchanged :
 match first_sort_observation_extract ngp_capsule_record with
 | Some view => fsov_tail _ view = [vass (mkBindAnn (nNamed "payload") Relevant) ngp_sort (tRel 1)]
 | None => False
 end.
Proof. vm_compute. reflexivity. Qed.

Example ngp_material_leaf_observation_computed :
 match generic_material_leaf_observation _ _ _ _ ngp_origin with
 | Some view => uov_type _ view = ngp_code (tRel 0)
 | None => False
 end.
Proof. vm_compute. reflexivity. Qed.
Example ngm_recursive_material_is_not_a_leaf_observation :
 generic_material_leaf_observable _ _ _ _ ngm_origin = false.
Proof. vm_compute. reflexivity. Qed.

(** Generic opening can quantify a recursive residual parameter before the
    genuine, nonrecursive source field. It must not misclassify that parameter
    as an extra source-constructor field. *)
Example ngp_leaf_under_residual_parameter :
 generic_material_leaf_after _ _ _ _ ngp_origin 1
  (nec_field nm_name Sort.type0 Sort.type0 (nef_recursive 0 [])
   (nec_field nm_name Sort.type0 Sort.type0 (nef_closed ngp_material_code) (nec_result []))) = true.
Proof. vm_compute. reflexivity. Qed.
Example ngp_actual_recursive_field_not_observed :
 generic_material_leaf_after _ _ _ _ ngp_origin 0
  (nec_field nm_name Sort.type0 Sort.type0 (nef_recursive 0 []) (nec_result [])) = false.
Proof. vm_compute. reflexivity. Qed.
