(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.PCUIC.PCUICAst.
Require MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICPositivityDefault.
Require MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp MetaRocq.SetModel.Nested.NestedUniformInstantiation.
Require MetaRocq.SetModel.Nested.NestedMutualSyntaxTests Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Require Stdlib.micromega.Lia MetaRocq.Common.config MetaRocq.PCUIC.PCUICGuardSpecification.
Require MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedGenericPositivity.
Require MetaRocq.SetModel.Nested.NestedGenericExpansion MetaRocq.SetModel.Nested.NestedGenericCopyCaptures.
Require MetaRocq.SetModel.Nested.NestedGenericCopyCaptures MetaRocq.SetModel.Nested.NestedCapturePruning.
Require MetaRocq.SetModel.Nested.NestedCapturePruningTests.
Require MetaRocq.SetModel.Nested.NestedMutualDeclarationsTests.
Require MetaRocq.SetModel.Nested.NestedExpansionNumbering MetaRocq.SetModel.SetLogic.
Require MetaRocq.SetModel.SetTheory MetaRocq.SetModel.Nested.NestedCopyCaptures.
Require MetaRocq.SetModel.Nested.NestedCopyCaptures.
Require MetaRocq.SetModel.Nested.NestedCopyCaptures MetaRocq.SetModel.Nested.NestedCapturePruning.
Require MetaRocq.SetModel.Nested.NestedGenericHeadCaptures MetaRocq.PCUIC.Conversion.PCUICNormalInjectivity.
Require MetaRocq.SafeChecker.PCUICNestedPositivitySyntax MetaRocq.SetModel.Nested.ModelNestedTypedReduction.
Require MetaRocq.PCUIC.PCUICCaseInstantiation MetaRocq.PCUIC.Conversion.PCUICUnivSubstitutionConv.
Require MetaRocq.SetModel.Nested.ModelNestedConstructorAbstraction MetaRocq.PCUIC.Syntax.PCUICUnivSubst.
Require MetaRocq.PCUIC.Syntax.PCUICLiftSubst MetaRocq.SetModel.Nested.NestedParameterViews.
Require MetaRocq.SetModel.Nested.NestedPolynomialOpening.
Require MetaRocq.SetModel.Nested.NestedGenericActiveRefinement.
Require MetaRocq.SetModel.Nested.NestedRepeatedSpecializationTests.
Require MetaRocq.SetModel.Nested.NestedGenericActiveRefinement.
Require MetaRocq.SetModel.Nested.NestedPositivityExpansion MetaRocq.SetModel.Nested.NestedNumberedCompilation.
Require MetaRocq.SetModel.Nested.NestedCompositionalOpening MetaRocq.SetModel.Nested.NestedSourceExtraction.
Require MetaRocq.SetModel.Nested.NestedPolynomialOpening MetaRocq.SetModel.Nested.NestedCapturePruning.
Require MetaRocq.SetModel.Nested.NestedPositivityExpansion MetaRocq.SetModel.Nested.NestedMutualSyntax.
Require MetaRocq.SetModel.Nested.NestedEnvironmentCatalog.
Require MetaRocq.SetModel.Nested.NestedCompositionalOpening MetaRocq.SetModel.Nested.ModelNestedJointPositivity.
Require MetaRocq.SetModel.Nested.NestedFiniteTarget MetaRocq.SetModel.Nested.NestedFiniteTargetReading.
Require MetaRocq.SetModel.Nested.NestedGenericMaterialReduction.
Require MetaRocq.SetModel.Nested.NestedGenericHeadCaptures.
Require MetaRocq.SetModel.Nested.NestedGenericLexicalCaptures.

(* ---- run 212: merged from NestedUniformInstantiationTests.v ---- *)
Module NestedUniformInstantiationTests.
(** Generic instances retain variable suffixes and specialize their dependent
    types. These are substitution regressions, not typing certificates. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.BasicAst MetaRocq.Common.Universes.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.Nested.NestedUniformInstantiation MetaRocq.SetModel.Nested.NestedMutualSyntaxTests.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia.
Set Default Goal Selector "!".
Definition nui_source := tInd (mkInd nm_target 0) [] [tRel 0].
Definition nui_actual := [nm_tree;tSort Sort.type0].
Example nui_suffix_stays_variable :
 nested_uniform_instance [] 1 nui_actual nui_source = nui_source.
Proof. reflexivity. Qed.
Example nui_other_suffix_same_generic_instance :
 nested_uniform_instance [] 1 [nm_tree;nm_term] nui_source =
 nested_uniform_instance [] 1 nui_actual nui_source.
Proof. apply nested_uniform_instance_suffix_independent; reflexivity. Qed.
Example nui_recover_supplied_suffix :
 subst [tSort Sort.type0] 0 (nested_uniform_instance [] 1 nui_actual nui_source) =
 tInd (mkInd nm_target 0) [] [tSort Sort.type0].
Proof. reflexivity. Qed.
Example nui_complete_instance :
 subst [tSort Sort.type0] 0 (nested_uniform_instance [] 1 nui_actual nui_source) =
 nested_constructor_instance [] nui_actual nui_source.
Proof. apply (nested_uniform_instance_complete [] 1 nui_actual nui_source). Qed.
Definition nui_parameters :=
 [vass nm_name Sort.type0 (tRel 0); vass nm_name Sort.type1 (tSort Sort.type0)].
Example nui_residual_parameter_type :
 map decl_type (nested_uniform_context [] 1 [nm_type;nm_term] nui_parameters) = [nm_type].
Proof. reflexivity. Qed.
Example nui_residual_parameter_count :
 #|nested_uniform_context [] 1 [nm_type;nm_term] nui_parameters| = 1.
Proof. reflexivity. Qed.
Example nui_full_prefix_context_empty :
 nested_uniform_context [] 2 [nm_type;nm_term] nui_parameters = [].
Proof. reflexivity. Qed.

Example nui_generic_source_scoped :
 closedn 1 (nested_uniform_source 1 nui_parameters Sort.type0 nui_source).
Proof. apply nested_uniform_source_scoped; [cbn; lia|reflexivity|reflexivity]. Qed.
Example nui_generic_telescope_instance :
 nested_constructor_instance [] [nm_type]
   (nested_uniform_source 1 nui_parameters Sort.type0 nui_source) =
 it_mkProd_or_LetIn (nested_uniform_context [] 1 [nm_type;nm_term] nui_parameters)
   Sort.type0@[[]]
   (nested_uniform_instance [] 1 [nm_type;nm_term] nui_source).
Proof. apply (nested_uniform_source_instance [] 1 [nm_type;nm_term] nui_parameters Sort.type0 nui_source). reflexivity. Qed.
End NestedUniformInstantiationTests.

(* ---- run 212: merged from NestedGenericCopyCapturesTests.v ---- *)
Module NestedGenericCopyCapturesTests.
(** Residual parameter binders and their dependent types survive capture
    compression. The concrete syntax fixture does not assert typing. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.Nested.NestedUniformInstantiation MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedGenericPositivity MetaRocq.SetModel.Nested.NestedGenericExpansion MetaRocq.SetModel.Nested.NestedGenericCopyCaptures MetaRocq.SetModel.Nested.NestedGenericCopyCaptures.NestedGenericCaptureInstance MetaRocq.SetModel.Nested.NestedCapturePruning MetaRocq.SetModel.Nested.NestedCapturePruningTests NestedGenericHeadCapturesTests.NestedUniformInstantiationTests MetaRocq.SetModel.Nested.NestedMutualSyntaxTests MetaRocq.SetModel.Nested.NestedMutualDeclarationsTests MetaRocq.SetModel.Nested.NestedExpansionNumbering.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia.
Set Default Goal Selector "!".
Definition ngc_container :=
 {| ind_finite := Finite; ind_npars := 2; ind_npars_rec := 2; ind_params := nui_parameters;
    ind_bodies := []; ind_universes := Monomorphic_ctx; ind_variance := None |}.
Definition ngc_body := hd (nested_declaration_body nm_target [] 0 [] 0 nmd_tree_view)
  nmd_rose.(ind_bodies).
Definition ngc_args := [tRel 1; tSort Sort.type0].
Example ngc_commutes :
 capture_term [false;true;false]
   (nested_generic_constructor_instance [] 1 ngc_args ngc_container ngc_body nui_source) =
 nested_generic_constructor_instance [] 1 [tRel 0;tSort Sort.type0]
   ngc_container ngc_body nui_source.
Proof.
 apply (capture_generic_constructor_instance [false;true;false] [] 1 ngc_args ngc_container ngc_body nui_source);
   try reflexivity; cbn; lia.
Qed.
Example ngc_residual_type_reindexed :
 map decl_type (nested_uniform_context [] 1 [tRel 0;tSort Sort.type0] nui_parameters) = [tRel 0].
Proof. reflexivity. Qed.
Example ngc_generic_result_retains_variable :
 nested_uniform_instance [] 1 [tRel 0;tSort Sort.type0] nui_source = nui_source.
Proof. reflexivity. Qed.
Example ngc_capture_certificate :
 generic_capture_instance_certificate [false;true;false] cp_context [] 1 ngc_args
   ngc_container ngc_body nui_source.
Proof.
 eapply (generic_capture_instance_correct _ _ (fun _ => false)); try reflexivity; cbn; lia.
Qed.
Section Rose.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 (base : global_env) (wfbase : wf base).
Lemma ngc_rose_positive : generic_block_positive (base,Monomorphic_ctx) nm_target nmd_rose.
Proof.
 unfold generic_block_positive.
 destruct (nmd_rose_constructor_views []) as [[node nil] cons].
 repeat first [apply Alli_cons | apply Alli_nil | apply All_cons | apply All_nil].
 all: apply positive_constructor_is_generic;
   eapply nested_declaration_constructor_positive; [constructor|eassumption].
Qed.
Lemma ngc_rose_scopes :
 All (fun source => closedn 0 source.2.(cstr_type)) (nested_block_constructor_sources nmd_rose).
Proof. repeat constructor; reflexivity. Qed.
Definition ngc_numbered_rose_captures :=
 generic_capture_block (base,Monomorphic_ctx) wfbase nm_target nmd_rose (fun _ _ => false)
   ngc_rose_scopes ngc_rose_positive.
End Rose.

(** The supplied residual value is an index at each use, not a fixed capture. *)
Definition ngc_suffix_args := [tRel 1;tRel 0].
Example ngc_only_fixed_prefix_captured :
 capture_prune cp_context (firstn 1 ngc_suffix_args) (fun _ => false) = Some [false;true;false].
Proof. reflexivity. Qed.
Example ngc_all_arguments_would_capture_more :
 capture_prune cp_context ngc_suffix_args (fun _ => false) = Some [true;true;false].
Proof. reflexivity. Qed.
Example ngc_uncaptured_suffix_certificate :
 generic_capture_instance_certificate [false;true;false] cp_context [] 1 ngc_suffix_args
   ngc_container ngc_body nui_source.
Proof.
 eapply (generic_capture_instance_correct _ _ (fun _ => false)); try reflexivity; cbn; lia.
Qed.
End NestedGenericCopyCapturesTests.

(* ---- run 212: host file NestedGenericHeadCapturesTests.v ---- *)
(** A copied box field is closed relative to the original owner but contains an
    ancestor's symbolic arity. Translation exposes that ancestor's captures.
    These are syntax/expansion fixtures, not generated-declaration typing claims. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICSigmaCalculus PCUICUnivSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedMutualDeclarations NestedMutualDeclarationsTests
 NestedMutualSyntaxTests NestedCapturePruning NestedCapturePruningTests NestedPositivityExpansion
 NestedExpansionNumbering NestedGenericPositivity NestedGenericExpansion NestedGenericCopyCaptures NestedGenericHeadCaptures NestedCaptureReduction.
Import MetaRocq.SetModel.Nested.NestedCapturePruning.NestedHeadTranslation MetaRocq.SetModel.Nested.NestedCapturePruning.NestedHeadCaptureSupport MetaRocq.SetModel.Nested.NestedCaptureReduction.NestedCaptureZeta.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Definition ngh_parent := mkInd (MPfile [],"ancestor") 0.
Definition ngh_self := mkInd (MPfile [],"current") 0.
Definition ngh_target := mkInd (MPfile [],"translated") 1.
Definition ngh_parent_target := mkInd (MPfile [],"translated") 0.
Definition ngh_type := tInd ngh_parent [] [].
Definition ngh_abstracted := tProd nm_name Sort.type0 Sort.type0 (tRel 0) (tInd ngh_self [] []).
Definition ngh_child := nnc_field nm_name Sort.type0 Sort.type0 (nnf_closed ngh_type) (nnc_result []).
Definition ngh_copy := {| nncopy_ind := mkInd nm_target 0; nncopy_instance := [];
 nncopy_arguments := [ngh_type]; nncopy_marker := ngh_self; nncopy_constructors := [ngh_child] |}.
Definition ngh_body := nested_declaration_body nm_target [] 1 [nmd_parameter] 0 nmd_parameter_view.
Definition ngh_env := (mk_global_env ContextSet.empty [(nm_target,InductiveDecl nmd_parameter_block)]
 Retroknowledge.empty, Monomorphic_ctx).
Definition ngh_external : nested_head_bindings := [((ngh_parent,[]),
 {| nht_inductive := ngh_parent_target; nht_instance := []; nht_prefix := [tRel 1] |})].
Section Copy.
Context {cf : checker_flags} {gc : GuardChecker}.
Definition ngh_origin : generic_copy_origin ngh_env nm_source nmd_rose ngh_copy.
Proof.
 refine (@Build_generic_copy_origin ngh_env nm_source nmd_rose ngh_copy cp_context [(ngh_parent,[])]
   _ _ _ nmd_parameter_block ngh_body 1 _ _ _ _ _ _ _ _ _).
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
 - constructor; [|constructor]. exists ngh_abstracted. split.
   + split; [reflexivity|].
     change (abstract_nested_constructor ngh_env (mkInd nm_target 0) ngh_self [] 1 [tRel 0]
       [nested_binder_decl nmd_parameter]
       (tProd nm_name Sort.type0 Sort.type0 (tRel 0) (tInd (mkInd nm_target 0) [] [tRel 1])) ngh_abstracted).
     apply anc_product; [apply anc_closed; reflexivity|].
     apply anc_recursive; repeat constructor; try (eexists; split; [apply up_reduct_red, pos_red_refl|apply up_of_refl]).
   + rw (nested_generic_constructor_instance_all [] (nncopy_arguments ngh_copy)
       nmd_parameter_block ngh_body ngh_abstracted ltac:(reflexivity)).
     unfold nested_constructor_instance. rw (closedu_subst_instance [] ngh_abstracted eq_refl).
     change (generic_container_expansion ngh_env nm_source nmd_rose
       [(ngh_self,[]);(ngh_parent,[])] cp_context ngh_self []
       (tProd nm_name Sort.type0 Sort.type0 ngh_type (tInd ngh_self [] []))
       (nec_field nm_name Sort.type0 Sort.type0 (nef_closed ngh_type) (nec_result []))).
     apply gce_field; [apply gfe_closed; reflexivity|apply gce_result; constructor].
Defined.
Definition ngh_plan := generic_head_capture_total ngh_env nm_source nmd_rose ngh_copy ngh_origin
 ngh_target [] ngh_external (fun _ => false) eq_refl.
Example ngh_hidden_capture_required :
 capture_prune cp_context (generic_head_capture_roots ngh_env nm_source nmd_rose ngh_copy ngh_origin ngh_external)
   (fun _ => false) = Some [false;true;false].
Proof. reflexivity. Qed.
Example ngh_old_roots_drop_hidden_capture :
 capture_prune cp_context [ngh_type] (fun _ => false) = Some [false;false;false].
Proof. reflexivity. Qed.
Example ngh_compiled_constructor :
 nested_captured_head_translation [false;true;false]
   (generic_copy_head_bindings ngh_copy ngh_target [] [false;true;false] ngh_external)
   (generic_head_copy_instance ngh_env nm_source nmd_rose ngh_copy ngh_origin ngh_abstracted) =
 tProd nm_name Sort.type0 Sort.type0 (tInd ngh_parent_target [] [tRel 0]) (tInd ngh_target [] [tRel 1]).
Proof.
 unfold generic_head_copy_instance.
 rw (nested_generic_constructor_instance_all [] (nncopy_arguments ngh_copy)
   nmd_parameter_block ngh_body ngh_abstracted ltac:(reflexivity)).
 unfold nested_constructor_instance. rw (closedu_subst_instance [] ngh_abstracted eq_refl).
 reflexivity.
Qed.
Example ngh_self_prefix_does_not_pin_unused_variables :
 nested_capture_arguments [false;true;false] = [tRel 1].
Proof. reflexivity. Qed.
Example ngh_capture_argument_order : nested_capture_arguments [true;false;true] = [tRel 2;tRel 0].
Proof. reflexivity. Qed.
Example ngh_compressed_argument_order :
 map (capture_term [true;false;true]) (nested_capture_arguments [true;false;true]) = [tRel 1;tRel 0].
Proof. reflexivity. Qed.
(** The literal and model-facing plans coexist. Both preserve the ancestor
    prefix that really uses local variable 1. *)
Example ngh_model_capture_preserves_ancestor :
 ctp_mask _ _ _ (ghcp_representatives _ _ _ _ _ _ _ _ _ ngh_plan) = [false;true;false].
Proof. reflexivity. Qed.

Definition ngh_dead_parameter :=
 tLetIn nm_name Sort.type0 (tRel 0) ngh_type ngh_type (tSort Sort.type0).
Definition ngh_dead_child := nnc_field nm_name Sort.type0 Sort.type0
 (nnf_closed ngh_dead_parameter) (nnc_result []).
Definition ngh_dead_copy := {| nncopy_ind := mkInd nm_target 0; nncopy_instance := [];
 nncopy_arguments := [ngh_dead_parameter]; nncopy_marker := ngh_self;
 nncopy_constructors := [ngh_dead_child] |}.
Definition ngh_dead_origin : generic_copy_origin ngh_env nm_source nmd_rose ngh_dead_copy.
Proof.
 refine (@Build_generic_copy_origin ngh_env nm_source nmd_rose ngh_dead_copy cp_context [(ngh_parent,[])]
   _ _ _ nmd_parameter_block ngh_body 1 _ _ _ _ _ _ _ _ _).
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
 - constructor; [|constructor]. exists ngh_abstracted. split.
   + split; [reflexivity|].
     change (abstract_nested_constructor ngh_env (mkInd nm_target 0) ngh_self [] 1 [tRel 0]
       [nested_binder_decl nmd_parameter]
       (tProd nm_name Sort.type0 Sort.type0 (tRel 0) (tInd (mkInd nm_target 0) [] [tRel 1])) ngh_abstracted).
     apply anc_product; [apply anc_closed; reflexivity|].
     apply anc_recursive; repeat constructor; try (eexists; split; [apply up_reduct_red, pos_red_refl|apply up_of_refl]).
   + rw (nested_generic_constructor_instance_all [] (nncopy_arguments ngh_dead_copy)
       nmd_parameter_block ngh_body ngh_abstracted ltac:(reflexivity)).
     unfold nested_constructor_instance. rw (closedu_subst_instance [] ngh_abstracted eq_refl).
     change (generic_container_expansion ngh_env nm_source nmd_rose
       [(ngh_self,[]);(ngh_parent,[])] cp_context ngh_self []
       (tProd nm_name Sort.type0 Sort.type0 ngh_dead_parameter (tInd ngh_self [] []))
       (nec_field nm_name Sort.type0 Sort.type0 (nef_closed ngh_dead_parameter) (nec_result []))).
     apply gce_field; [apply gfe_closed; reflexivity|apply gce_result; constructor].
Defined.
Definition ngh_dead_plan := generic_head_capture_total ngh_env nm_source nmd_rose
 ngh_dead_copy ngh_dead_origin ngh_target [] ngh_external (fun _ => false) eq_refl.
Example ngh_dead_literal_capture :
 ghcp_mask _ _ _ _ _ _ _ _ _ ngh_dead_plan = [true;true;false].
Proof. reflexivity. Qed.
Example ngh_dead_representative_drops_only_dead_local :
 ctp_mask _ _ _ (ghcp_representatives _ _ _ _ _ _ _ _ _ ngh_dead_plan) = [false;true;false].
Proof. reflexivity. Qed.

Example ngh_dead_representative_constructor_scope :
 nested_head_capture_certificate [false;true;false] cp_context
   (generic_copy_head_bindings ngh_dead_copy ngh_target [] [false;true;false]
      (capture_type_head_bindings ngh_external))
   (generic_head_copy_instance ngh_env nm_source nmd_rose ngh_copy ngh_origin ngh_abstracted).
Proof.
 exact (generic_representative_instance_capture_correct ngh_env nm_source nmd_rose
   ngh_dead_copy ngh_dead_origin ngh_target [] ngh_external (fun _ => false)
   ngh_dead_plan ngh_abstracted eq_refl).
Qed.
Example ngh_dead_representative_constructor :
 nested_captured_head_translation [false;true;false]
   (generic_copy_head_bindings ngh_dead_copy ngh_target [] [false;true;false]
      (capture_type_head_bindings ngh_external))
   (nested_generic_constructor_instance [] 1 (capture_type_roots ngh_dead_copy.(nncopy_arguments))
      nmd_parameter_block ngh_body ngh_abstracted) =
 tProd nm_name Sort.type0 Sort.type0 (tInd ngh_parent_target [] [tRel 0])
   (tInd ngh_target [] [tRel 1]).
Proof. exact ngh_compiled_constructor. Qed.
End Copy.

(* ---- run 212: merged from ModelCapturesTests.v ---- *)
Module ModelCapturesTests.
(** A constructor-shaped fixture uses its captured type both as a field domain
    and as a result index. This tests capture interpretation, not source typing. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.SetLogic MetaRocq.SetModel.SetTheory MetaRocq.SetModel.Nested.NestedCopyCaptures MetaRocq.SetModel.Nested.NestedCopyCaptures.ModelCopyCaptures MetaRocq.SetModel.Nested.NestedCapturePruning MetaRocq.SetModel.Nested.NestedCapturePruningTests MetaRocq.SetModel.Nested.NestedCopyCaptures.NestedCaptureOpening.
Import MetaRocq.SetModel.Nested.NestedCapturePruningTests.NestedCopyCapturesTests.
Definition ncc_indexed_constructor :=
 tProd cp_name Sort.type0 Sort.type0 (tRel 0) (tInd ncc_marker [] [tRel 1]).
Example ncc_constructor_capture :
 capture_instance_certificate [false;true;false] cp_context [] [tRel 1] ncc_indexed_constructor.
Proof. repeat split; reflexivity. Qed.

Module ModelCopyCapturesTests (Import Z : IZFU).
Module Import C := ModelCopyCaptures.ModelCopyCaptures Z.
Import M.
Example ncc_constructor_interpretation g v env :
 interp g v env (nested_constructor_instance [] [tRel 1] ncc_indexed_constructor) ≡
 interp g v (capture_environment [false;true;false] env)
   (nested_constructor_instance [] [tRel 0] ncc_indexed_constructor).
Proof.
 exact (capture_instance_interpretation _ _ _ _ _ g v env ncc_constructor_capture).
Qed.
End ModelCopyCapturesTests.

(* ---- run 211: merged from ModelGenericCopyCapturesTests.v ---- *)
Import MetaRocq.Utils.utils.
Import MetaRocq.PCUIC.PCUICAst.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.SetLogic MetaRocq.SetModel.SetTheory MetaRocq.SetModel.Nested.NestedCopyCaptures MetaRocq.SetModel.Nested.NestedCopyCaptures.ModelGenericCopyCaptures MetaRocq.SetModel.Nested.NestedGenericPositivity NestedGenericHeadCapturesTests.NestedGenericCopyCapturesTests NestedGenericHeadCapturesTests.NestedUniformInstantiationTests.
Module ModelGenericCopyCapturesTests (Import Z : IZFU).
Include ModelGenericCopyCaptures.ModelGenericCopyCaptures Z.
Import M.
Example ngc_interpretation_without_suffix_capture g v env :
 interp g v env (nested_generic_constructor_instance [] 1 ngc_suffix_args
   ngc_container ngc_body nui_source) ≡
 interp g v (capture_environment [false;true;false] env)
   (nested_generic_constructor_instance [] 1 [tRel 0;tRel 0]
     ngc_container ngc_body nui_source).
Proof.
 eapply generic_capture_instance_interpretation. exact ngc_uncaptured_suffix_certificate.
Qed.
End ModelGenericCopyCapturesTests.

(* ---- run 211: merged from ModelGenericHeadCapturesTests.v ---- *)
Import MetaRocq.Utils.utils.
Import MetaRocq.PCUIC.PCUICAst.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.SetLogic MetaRocq.SetModel.SetTheory MetaRocq.SetModel.Nested.NestedCopyCaptures MetaRocq.SetModel.Nested.NestedCopyCaptures.ModelGenericHeadCaptures MetaRocq.SetModel.Nested.NestedCapturePruning MetaRocq.SetModel.Nested.NestedCapturePruning.NestedHeadCaptureSupport MetaRocq.SetModel.Nested.NestedGenericHeadCaptures MetaRocq.SetModel.Nested.NestedCapturePruningTests MetaRocq.SetModel.Nested.NestedMutualSyntaxTests MetaRocq.SetModel.Nested.NestedMutualDeclarationsTests.
Module ModelGenericHeadCapturesTests (Import Z : IZFU).
Include ModelGenericHeadCaptures.ModelGenericHeadCaptures Z.
Import M.
Lemma ngh_hidden_head_interpretation g v root :
 interp (nested_head_aliases g root (nested_head_lookup
   (generic_copy_head_bindings ngh_copy ngh_target [] [false;true;false] ngh_external))) v root
   (generic_head_copy_instance ngh_env nm_source nmd_rose ngh_copy ngh_origin ngh_abstracted) ≡
 interp g v (capture_environment [false;true;false] root)
   (tProd nm_name Sort.type0 Sort.type0 (tInd ngh_parent_target [] [tRel 0]) (tInd ngh_target [] [tRel 1])).
Proof.
 refine (match ngh_compiled_constructor in _ = compiled return
   interp (nested_head_aliases g root (nested_head_lookup
     (generic_copy_head_bindings ngh_copy ngh_target [] [false;true;false] ngh_external))) v root
     (generic_head_copy_instance ngh_env nm_source nmd_rose ngh_copy ngh_origin ngh_abstracted) ≡
   interp g v (capture_environment [false;true;false] root) compiled with eq_refl => _ end).
 apply (nested_head_alias_certificate_interpretation cp_context).
 exact (generic_head_instance_capture_correct ngh_env nm_source nmd_rose ngh_copy ngh_origin
   ngh_target [] [false;true;false] ngh_external (fun _ => false) ngh_abstracted eq_refl ngh_hidden_capture_required).
Qed.
End ModelGenericHeadCapturesTests.
End ModelCapturesTests.

(* ---- run 212: merged from ModelNestedAbstractionTests.v ---- *)
Module ModelNestedAbstractionTests.
(** The original box source typing is extracted from its checked declaration;
    the symbolic box need not be a declaration in that environment. *)
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.PCUIC.Conversion.PCUICNormalInjectivity.
Import MetaRocq.SafeChecker.PCUICNestedPositivitySyntax.
Import MetaRocq.SetModel.SetLogic MetaRocq.SetModel.SetTheory MetaRocq.SetModel.Nested.ModelNestedTypedReduction MetaRocq.SetModel.Nested.ModelNestedTypedReduction.ModelNestedAbstraction MetaRocq.SetModel.Nested.NestedMutualSyntaxTests MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMutualDeclarationsTests.
Definition nab_constructor := nested_declaration_constructor nm_target [] 1 [nmd_parameter] 0
 Sort.type0 ("box",nmd_parameter_constructor).
Definition nab_source := nested_constructor_source nm_target nmd_parameter_block ngh_body nab_constructor.
Section Source.
Context {cf : checker_flags} {gc : GuardChecker}.
Definition nab_abstract : abstract_nested_constructor ngh_env (mkInd nm_target 0) ngh_self [] 1
 [tRel 0] [nested_binder_decl nmd_parameter] nab_source ngh_abstracted.
Proof.
 change (abstract_nested_constructor ngh_env (mkInd nm_target 0) ngh_self [] 1 [tRel 0]
   [nested_binder_decl nmd_parameter]
   (tProd nm_name Sort.type0 Sort.type0 (tRel 0) (tInd (mkInd nm_target 0) [] [tRel 1])) ngh_abstracted).
 apply anc_product; [apply anc_closed; reflexivity|]. apply anc_recursive; repeat constructor; try (eexists; split; [apply up_reduct_red, pos_red_refl|apply up_of_refl]).
Defined.
Lemma nab_declared : declared_constructor ngh_env.1 (mkInd nm_target 0,0)
 nmd_parameter_block ngh_body nab_constructor.
Proof. split; [split; [now left|reflexivity]|reflexivity]. Qed.
Context {gcc : GuardCheckerCorrect} (wfenv : wf ngh_env.1).
Lemma nab_source_typed : ∑ T, ngh_env ⨾ [nested_binder_decl nmd_parameter] ⊢ nab_source : T.
Proof.
 exact (nested_declared_constructor_source_typed (Σ:=ngh_env) (wfΣ:=wfenv)
   nm_target nmd_parameter_block ngh_body nab_constructor 0 nab_declared).
Qed.
End Source.
Module ModelNestedAbstractionTests (Import Z : IZFU).
Module NC := NoChoice Z.
Include ModelNestedAbstraction.ModelNestedAbstraction Z NC.
Import L.
Section Checked.
Context {cf : checker_flags} (wfenv : wf ngh_env.1) (modeled : env_model ngh_env.1)
 (injectivity : DeepTypeCtorInjStatement ngh_env) (heads : DeclarativeNeutralInjectivity ngh_env)
 {normalization : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn ngh_env}.
Example nab_checked_box v E : satisfies v (global_ext_constraints ngh_env) ->
 sat_ctx (genv_of ngh_env.1.(declarations)) v E [nested_binder_decl nmd_parameter] ->
 interp (genv_of ngh_env.1.(declarations)) v E nab_source ≡
 interp (nested_marker_env (genv_of ngh_env.1.(declarations)) ngh_self (mkInd nm_target 0) [] [tRel 0] E)
   v E ngh_abstracted.
Proof.
 destruct (nab_source_typed wfenv) as [T typed].
 apply (nested_modeled_abstraction ngh_env wfenv modeled injectivity heads
   (mkInd nm_target 0) ngh_self [] 1 [tRel 0] _ nab_source ngh_abstracted T).
 - repeat constructor; discriminate.
 - exact nab_abstract.
 - exact typed.
Qed.
End Checked.
End ModelNestedAbstractionTests.
End ModelNestedAbstractionTests.

(* ---- run 212: merged from ModelNestedConstructorParameterLetsTests.v ---- *)
Module ModelNestedConstructorParameterLetsTests.
(** Parameter aliases are checked in the source environment, expanded before
    abstraction, and absent from supplied arguments and constructor values. *)
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification MetaRocq.PCUIC.PCUICCaseInstantiation.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.PCUIC.Conversion.PCUICNormalInjectivity MetaRocq.PCUIC.Conversion.PCUICUnivSubstitutionConv.
Import MetaRocq.SafeChecker.PCUICNestedPositivitySyntax.
Import MetaRocq.SetModel.SetLogic MetaRocq.SetModel.SetTheory MetaRocq.SetModel.Nested.ModelNestedConstructorAbstraction MetaRocq.SetModel.Nested.NestedMutualSyntaxTests MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMutualDeclarationsTests.
Module ParameterAliasHost.
Inductive alias (A : Set) (B := A) : Set := pack : B -> alias A.
End ParameterAliasHost.
Definition ncp_params : context :=
 [vdef nm_name Sort.type1 (tRel 0) (tSort Sort.type0); nested_binder_decl nmd_parameter].
Definition ncp_args : context := [vass nm_name Sort.type0 (tRel 0)].
Definition ncp_ctor : constructor_body :=
 {| cstr_name := "pack"; cstr_args := ncp_args; cstr_indices := []; cstr_arity := 1;
    cstr_type := it_mkProd_or_LetIn (ncp_args ++ ncp_params) Sort.type0
      (tInd (mkInd nm_target 0) [] [tRel 2]) |}.
Definition ncp_body : one_inductive_body :=
 {| ind_name := "alias"; ind_indices := []; ind_sort := Sort.type0;
    ind_type := it_mkProd_or_LetIn ncp_params (Sort.super Sort.type0) (tSort Sort.type0);
    ind_type_sort := it_sort_of_prod ncp_params (Sort.super Sort.type0);
    ind_kelim := Some IntoAny; ind_ctors := [ncp_ctor]; ind_projs := []; ind_relevance := Relevant |}.
Definition ncp_block : mutual_inductive_body :=
 {| ind_finite := Finite; ind_npars := 1; ind_npars_rec := 1; ind_params := ncp_params; ind_bodies := [ncp_body];
    ind_universes := Monomorphic_ctx; ind_variance := None |}.
Definition ncp_env := (mk_global_env ContextSet.empty [(nm_target,InductiveDecl ncp_block)] Retroknowledge.empty,Monomorphic_ctx).
Definition ncp_source := nested_constructor_source nm_target ncp_block ncp_body ncp_ctor.
Example ncp_source_erases_alias : ncp_source =
 tProd nm_name Sort.type0 Sort.type0 (tRel 0) (tInd (mkInd nm_target 0) [] [tRel 1]).
Proof. reflexivity. Qed.
Definition ncp_residual := tProd nm_name Sort.type0 Sort.type0 (tRel 0) (tInd ngh_self [] [tRel 1]).
Section Source.
Context {cf : checker_flags} {gc : GuardChecker}.
Definition ncp_abstract : abstract_nested_constructor ncp_env (mkInd nm_target 0) ngh_self [] 1
 [tRel 0] [nested_binder_decl nmd_parameter] ncp_source ngh_abstracted.
Proof. apply anc_product; [apply anc_closed; reflexivity|]. apply anc_recursive; repeat constructor; try (eexists; split; [apply up_reduct_red, pos_red_refl|apply up_of_refl]). Defined.
Definition ncp_abstract_residual : abstract_nested_constructor ncp_env (mkInd nm_target 0) ngh_self [] 0
 [] [nested_binder_decl nmd_parameter] ncp_source ncp_residual.
Proof. apply anc_product; [apply anc_closed; reflexivity|]. apply anc_recursive; repeat constructor; try (eexists; split; [apply up_reduct_red, pos_red_refl|apply up_of_refl]). Defined.
Lemma ncp_declared : declared_constructor ncp_env.1 (mkInd nm_target 0,0) ncp_block ncp_body ncp_ctor.
Proof. split; [split; [now left|reflexivity]|reflexivity]. Qed.
Context {gcc : GuardCheckerCorrect} (wfenv : wf ncp_env.1).
Lemma ncp_typed : ∑ T, ncp_env ⨾ [nested_binder_decl nmd_parameter] ⊢ ncp_source : T.
Proof. exact (nested_declared_constructor_source_typed (Σ:=ncp_env) (wfΣ:=wfenv) nm_target ncp_block ncp_body ncp_ctor 0 ncp_declared). Qed.
End Source.
Module ModelNestedConstructorParameterLetsTests (Import Z : IZFU).
Module NC := NoChoice Z.
Include ModelNestedConstructorAbstraction.ModelNestedConstructorAbstraction Z NC.
Import L.
Section Checked.
Context {cf : checker_flags} (wfenv : wf ncp_env.1) (modeled : env_model ncp_env.1)
 (injectivity : DeepTypeCtorInjStatement ncp_env) (heads : DeclarativeNeutralInjectivity ncp_env)
 {normalization : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn ncp_env}.
Let g := genv_of ncp_env.1.(declarations).
Example ncp_checked_fits v E values :
 satisfies v (global_ext_constraints ncp_env) ->
 sat_ctx g v (subst_env g v [tRel 0] 0 E) [nested_binder_decl nmd_parameter]@[[]] ->
 ctor_fits g (subst_instance_valuation [] v) ncp_block ncp_body [E 0] [] 0 values ↔
 nested_constructor_observation (nested_marker_env g ngh_self (mkInd nm_target 0) [] [tRel 0]
   (subst_env g v [tRel 0] 0 E)) v E (nested_constructor_instance [] [tRel 0] ngh_abstracted) values [].
Proof.
 destruct (ncp_typed wfenv) as [T typed].
 apply (nested_instantiated_abstraction_fits wfenv injectivity heads g
   (sound_in ncp_env.1 ncp_env.2 ncp_env.1 modeled wfenv eq_refl).2 nm_target ncp_block ncp_body 0 ncp_ctor
   ngh_self 1 [] [tRel 0] ngh_abstracted T).
 - reflexivity.
 - reflexivity.
 - constructor.
 - repeat constructor; discriminate.
 - exact ncp_abstract.
 - exact typed.
 - apply genv_of_ok.
 - reflexivity.
 - reflexivity.
 - repeat constructor.
 - reflexivity.
Qed.
Example ncp_residual_fits v E values :
 satisfies v (global_ext_constraints ncp_env) ->
 sat_ctx g v (subst_env g v [tRel 0] 0 E) [nested_binder_decl nmd_parameter]@[[]] ->
 ctor_fits g (subst_instance_valuation [] v) ncp_block ncp_body [E 0] [] 0 values ↔
 nested_constructor_observation (nested_marker_env g ngh_self (mkInd nm_target 0) [] []
   (subst_env g v [tRel 0] 0 E)) v E (nested_constructor_instance [] [tRel 0] ncp_residual) values [E 0].
Proof.
 destruct (ncp_typed wfenv) as [T typed].
 apply (nested_instantiated_abstraction_fits wfenv injectivity heads g
   (sound_in ncp_env.1 ncp_env.2 ncp_env.1 modeled wfenv eq_refl).2 nm_target ncp_block ncp_body 0 ncp_ctor
   ngh_self 0 [] [tRel 0] ncp_residual T).
 - reflexivity.
 - reflexivity.
 - constructor.
 - repeat constructor; discriminate.
 - exact ncp_abstract_residual.
 - exact typed.
 - apply genv_of_ok.
 - reflexivity.
 - reflexivity.
 - repeat constructor.
 - reflexivity.
Qed.
Example ncp_checked_witness v E x :
 satisfies v (global_ext_constraints ncp_env) ->
 sat_ctx g v (subst_env g v [tRel 0] 0 E) [nested_binder_decl nmd_parameter]@[[]] -> x ∈ E 0 ->
 nested_constructor_observation (nested_marker_env g ngh_self (mkInd nm_target 0) [] [tRel 0]
   (subst_env g v [tRel 0] 0 E)) v E (nested_constructor_instance [] [tRel 0] ngh_abstracted) [x] [].
Proof. intros hv hE hx. apply (fstS (ncp_checked_fits v E [x] hv hE)).
 split; [reflexivity|]. split; [split; [exact hx|exact ttS]|reflexivity]. Qed.
Example ncp_checked_container v E x :
 satisfies v (global_ext_constraints ncp_env) ->
 sat_ctx g v (subst_env g v [tRel 0] 0 E) [nested_binder_decl nmd_parameter]@[[]] ->
 x ∈ ind_sem g ncp_block ncp_body [] v [E 0] ↔
 nested_abstracted_constructor_values
   (nested_marker_env g ngh_self (mkInd nm_target 0) [] [tRel 0] (subst_env g v [tRel 0] 0 E)) v E ncp_body
   [nested_constructor_instance [] [tRel 0] ngh_abstracted] [] x.
Proof.
 destruct (ncp_typed wfenv) as [T typed].
 apply (nested_instantiated_container_observation wfenv injectivity heads g
   (sound_in ncp_env.1 ncp_env.2 ncp_env.1 modeled wfenv eq_refl).2
   nm_target ncp_block ncp_body ngh_self 1 [] [tRel 0] [ngh_abstracted]).
 - reflexivity.
 - constructor.
 - repeat constructor; discriminate.
 - apply genv_of_ok.
 - reflexivity.
 - intros [|k] cd found; cbn in found; [|destruct k; discriminate]. inversion found; reflexivity.
 - repeat constructor.
 - reflexivity.
 - constructor; [split; [exact ncp_abstract|exists T; exact typed]|constructor].
 - reflexivity.
Qed.
End Checked.
End ModelNestedConstructorParameterLetsTests.
End ModelNestedConstructorParameterLetsTests.

(* ---- run 212: merged from NestedParameterViewsTests.v ---- *)
Module NestedParameterViewsTests.
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.Syntax.PCUICUnivSubst MetaRocq.PCUIC.Syntax.PCUICLiftSubst.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.Nested.NestedParameterViews MetaRocq.SetModel.Nested.NestedPolynomialOpening MetaRocq.SetModel.Nested.NestedPolynomialOpening.NestedParameterViewOpening MetaRocq.SetModel.Nested.NestedGenericActiveRefinement MetaRocq.SetModel.Nested.NestedGenericActiveRefinement.NestedRepeatedSpecialization MetaRocq.SetModel.Nested.NestedRepeatedSpecializationTests MetaRocq.SetModel.Nested.NestedGenericPositivity MetaRocq.SetModel.Nested.NestedGenericExpansion MetaRocq.SetModel.Nested.NestedPositivityExpansion MetaRocq.SetModel.Nested.NestedMutualDeclarationsTests MetaRocq.SetModel.Nested.NestedMutualSyntaxTests MetaRocq.SetModel.Nested.NestedExpansionNumbering MetaRocq.SetModel.Nested.NestedNumberedCompilation.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Set Default Goal Selector "!".
Definition npvt_recorded ind := if ind == nrs_box then Some 1 else None.
Definition npvt_active := npv_head nrs_marker [] [].
Definition npvt_box v := npv_nested nrs_box [] 1 [v] [].
Example npvt_nested_substitution : parameter_view_subst [npvt_box npvt_active] 0 (npvt_box (npv_variable 0)) =
 npvt_box (npvt_box npvt_active).
Proof. reflexivity. Qed.
Example npvt_parse_keeps_nested_actual :
 parameter_view_parse npvt_recorded (tInd nrs_box [] [tInd nrs_box [] [nrs_head]]) = npvt_box (npvt_box npvt_active).
Proof. reflexivity. Qed.
Example npvt_recorded_suffix : parameter_view_specialize [] 1 [npvt_active;npv_constant (tSort Sort.type0)]
 (npv_nested nrs_box [] 1 [npv_variable 1] [tRel 0]) = npv_nested nrs_box [] 1 [npvt_active] [tRel 0].
Proof. reflexivity. Qed.
Example npvt_no_uniform_recovery : parameter_view_specialize [] 0 [npvt_active;npv_constant (tSort Sort.type0)]
 (npv_nested nrs_box [] 1 [npv_variable 1] [tRel 0]) = npv_nested nrs_box [] 1 [npv_variable 1] [tRel 0].
Proof. reflexivity. Qed.
Example npvt_lambda_capture_lift :
 parameter_view_subst [npv_nested nrs_box [] 1 [npv_head nrs_marker [] [tRel 0]] []] 0
   (npv_lambda nm_name Sort.type0 Sort.type0 (tSort Sort.type0) (tSort Sort.type0) (npv_variable 1)) =
 npv_lambda nm_name Sort.type0 Sort.type0 (tSort Sort.type0) (tSort Sort.type0)
   (npv_nested nrs_box [] 1 [npv_head nrs_marker [] [tRel 1]] []).
Proof. reflexivity. Qed.
Example npvt_constructor_field_stays_structured :
 parameter_constructor_specialize [] 1 [npvt_box npvt_active]
   (parameter_constructor_parse npvt_recorded (tProd nm_name Sort.type0 Sort.type0
     (tInd nrs_box [] [tRel 0]) (tInd nrs_marker [] []))) =
 npcv_field nm_name Sort.type0 Sort.type0 (npvt_box (npvt_box npvt_active)) (npcv_tail (tInd nrs_marker [] [])).
Proof. cbn. rw (closedu_subst_instance_level_expr [] LevelExpr.set eq_refl). reflexivity. Qed.
Example npvt_constructor_let_lifts :
 parameter_constructor_subst [npv_head nrs_marker [] [tRel 0]] 0
   (npcv_let nm_name Sort.type0 (tSort Sort.type0) (tSort Sort.type0) (tSort Sort.type0)
     (npcv_field nm_name Sort.type0 Sort.type0 (npv_variable 1) (npcv_tail (tInd nrs_marker [] [])))) =
 npcv_let nm_name Sort.type0 (tSort Sort.type0) (tSort Sort.type0) (tSort Sort.type0)
   (npcv_field nm_name Sort.type0 Sort.type0 (npv_head nrs_marker [] [tRel 1]) (npcv_tail (tInd nrs_marker [] []))).
Proof. reflexivity. Qed.

Section Source.
Context {cf : checker_flags} {gc : GuardChecker}.
Definition npvt_box_source ind u uniform (same : ind = nrs_box) (instance : u = []) (prefix : uniform = 1) :
 unary_parameter_source generic_reduction_abstraction nrs_env nm_source ind u uniform.
Proof.
 refine {| ups_container := nmd_parameter_block; ups_body := nrs_box_body;
   ups_constructor := nmd_parameter_ctor; ups_name := nm_name; ups_sort := Sort.type0;
   ups_result_sort := Sort.type0;
   ups_abstracted := fun marker => tProd nm_name Sort.type0 Sort.type0 (tRel 0) (tInd marker [] []) |}.
 all: subst ind u uniform.
 all: try reflexivity.
 - split; [right; now left|reflexivity].
 - discriminate.
 - intros marker. apply anc_product; [apply anc_closed; reflexivity|]. apply anc_recursive; repeat constructor; try (eexists; split; [apply up_reduct_red, pos_red_refl|apply up_of_refl]).
 - intros marker actual.
   rw (nested_generic_constructor_instance_all [] [actual] nmd_parameter_block nrs_box_body _ ltac:(reflexivity)).
   unfold nested_constructor_instance.
   rw (closedu_subst_instance [] (tProd nm_name Sort.type0 Sort.type0 (tRel 0) (tInd marker [] [])) eq_refl).
   change (tProd nm_name Sort.type0 Sort.type0 (lift0 0 actual) (tInd marker [] []) = tProd nm_name Sort.type0 Sort.type0 actual (tInd marker [] [])).
   now rw lift0_id.
Defined.
Definition npvt_catalog ind u uniform : option (unary_parameter_source generic_reduction_abstraction nrs_env nm_source ind u uniform).
Proof.
 destruct ((ind == nrs_box) && (u == []) && (uniform == 1)) eqn:found; [|exact None].
 refine (Some (npvt_box_source ind u uniform _ _ _)).
 all: move/andP: found=> [/andP [same instance] prefix]; apply eqb_eq; assumption.
Defined.
Definition npvt_reopening := parameter_view_reopening generic_reduction_abstraction nrs_env nm_source nrs_tree_block npvt_catalog npvt_recorded.
Definition npvt_pass := respecialize_field _ _ _ _ npvt_reopening [] nrs_initial.
Definition npvt_pass_checked := generic_respecialize_field _ _ _ _ npvt_reopening _ _ _ _ nrs_initial_checked.
Example npvt_one_pass_matches_previous_two : npvt_pass = nrs_pass2.
Proof. reflexivity. Qed.
Example npvt_one_pass_exposed : nested_active_field_exposed [] npvt_pass = true.
Proof. reflexivity. Qed.
Example npvt_reuses_rose : nested_field_copy_count npvt_pass = 2.
Proof. reflexivity. Qed.
Definition npvt_many := npvt_box (npvt_box (npvt_box npvt_active)).
Definition npvt_many_open := open_parameter_view _ nrs_env nm_source npvt_catalog [(nrs_marker,[])] npvt_many.
Example npvt_three_wrappers : nested_field_copy_count npvt_many_open = 3.
Proof. reflexivity. Qed.
Example npvt_three_wrappers_exposed : nested_active_field_exposed [(nrs_marker,[])] npvt_many_open = true.
Proof. reflexivity. Qed.
Example npvt_three_wrappers_source : generic_field_expansion nrs_env nm_source nrs_tree_block [(nrs_marker,[])] []
 (parameter_view_term npvt_many) npvt_many_open.
Proof. apply open_parameter_view_checked. reflexivity. Defined.
Example npvt_recorded_zero_not_opened : open_parameter_view _ nrs_env nm_source npvt_catalog [(nrs_marker,[])]
 (npv_nested nrs_box [] 0 [] [nrs_head]) = nef_closed (tInd nrs_box [] [nrs_head]).
Proof. reflexivity. Qed.
Fixpoint npvt_tower n := match n with 0 => npvt_active | S n => npvt_box (npvt_tower n) end.
Lemma npvt_tower_exposed n : forall heads, active_headb heads nrs_marker [] = true ->
 nested_active_field_exposed heads (open_parameter_view _ nrs_env nm_source npvt_catalog heads (npvt_tower n)) = true.
Proof.
 induction n as [|n IH]; intros heads member.
 - cbn. now rw member.
 - pose (more := (parameter_view_marker nrs_env nm_source heads (parameter_view_term (npvt_tower n)),[])::heads).
   change ((nested_active_field_exposed more (open_parameter_view _ nrs_env nm_source npvt_catalog more (npvt_tower n)) && true) && true = true).
   rw !andb_true_r. apply IH. unfold more, active_headb in *. cbn. now rw member orb_true_r.
Qed.
Lemma npvt_tower_copies n : forall heads,
 nested_field_copy_count (open_parameter_view _ nrs_env nm_source npvt_catalog heads (npvt_tower n)) = n.
Proof.
 induction n as [|n IH]; intro heads.
 - apply refine_active_closed_copy_count.
 - pose (more := (parameter_view_marker nrs_env nm_source heads (parameter_view_term (npvt_tower n)),[])::heads).
   change (S ((nested_field_copy_count (open_parameter_view _ nrs_env nm_source npvt_catalog more (npvt_tower n)) + 0) + 0) = S n).
   now rw IH !Nat.add_0_r.
Qed.
Definition npvt_numbered := option_map (fun p => p.π1) (nested_number_field npvt_pass [] 0).
Definition npvt_copies := match npvt_numbered with Some f => nested_numbered_field_copies f | None => [] end.
Definition npvt_emitted := map (fun entry => nested_compile_numbered_constructors nrs_target [] 1 nrs_calls nrs_bindings
 entry.2.(nncopy_marker) entry.2.(nncopy_instance) entry.2.(nncopy_constructors)) npvt_copies.
Example npvt_emission_matches : npvt_emitted = nrs_emitted.
Proof. reflexivity. Qed.
Example npvt_assembled_matches :
 map (fun body => Some (map cstr_type body.(ind_ctors))) (skipn 1 nrs_mutual.(ind_bodies)) = npvt_emitted.
Proof. rw npvt_emission_matches. exact nrs_assembled_matches_emission. Qed.
End Source.
End NestedParameterViewsTests.

(* ---- run 212: merged from NestedCompositionalOpeningTests.v ---- *)
Module NestedCompositionalOpeningTests.
(** Rose's source contains Box self. Build Box first, then Rose over that
    certified operator; the final catalog specializes structured actuals. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.Syntax.PCUICLiftSubst MetaRocq.PCUIC.Syntax.PCUICUnivSubst.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.Nested.NestedCompositionalOpening MetaRocq.SetModel.Nested.NestedSourceExtraction MetaRocq.SetModel.Nested.NestedPolynomialOpening MetaRocq.SetModel.Nested.NestedParameterViews NestedGenericHeadCapturesTests.NestedParameterViewsTests MetaRocq.SetModel.Nested.NestedGenericPositivity MetaRocq.SetModel.Nested.NestedGenericExpansion MetaRocq.SetModel.Nested.NestedGenericActiveRefinement MetaRocq.SetModel.Nested.NestedGenericActiveRefinement.NestedRepeatedSpecialization MetaRocq.SetModel.Nested.NestedRepeatedSpecializationTests MetaRocq.SetModel.Nested.NestedPositivityExpansion MetaRocq.SetModel.Nested.NestedMutualSyntaxTests MetaRocq.SetModel.Nested.NestedExpansionNumbering MetaRocq.SetModel.Nested.NestedNumberedCompilation MetaRocq.SetModel.Nested.NestedCapturePruning MetaRocq.SetModel.Nested.NestedCapturePruning.NestedHeadTranslation MetaRocq.SetModel.Nested.NestedCapturePruning.NestedHeadCaptureSupport MetaRocq.SetModel.Nested.NestedPositivityExpansion.NestedFreshMarkers.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia.
Set Default Goal Selector "!".
Definition nco_field recipe := {|nsf_name:=nm_name;nsf_sort:=Sort.type0;nsf_result_sort:=Sort.type0;nsf_recipe:=recipe|}.
Section Source.
Context {cf : checker_flags} {gc : GuardChecker}.
Definition nco_box_catalog ind u uniform := option_map
 (fun source => polynomial_operator _ nrs_env nm_source nrs_tree_block ind u uniform
   (polynomial_of_unary _ nrs_env nm_source ind u uniform source)) (npvt_catalog ind u uniform).
Definition nco_rose_source ind u uniform (same : ind = nrs_rose) (instance : u = []) (prefix : uniform = 1) :
 compositional_parameter_source generic_reduction_abstraction nrs_env nm_source ind u uniform.
Proof.
 refine {| cps_container:=nrs_rose_block; cps_body:=nrs_rose_body;
   cps_templates := [[nco_field nsr_parameter];[nco_field (nsr_apply nrs_box [] 1 nsr_self)]] |}.
 all: subst ind u uniform.
 all: try reflexivity.
 - split; [now left|reflexivity].
 - discriminate.
 - apply (read_source_templates_certificates nrs_env npvt_recorded); reflexivity.
Defined.
Lemma nco_box_catalog_exposes ind u uniform op : nco_box_catalog ind u uniform = Some op ->
 container_operator_exposes _ nrs_env nm_source nrs_tree_block ind u uniform op.
Proof.
 unfold nco_box_catalog. destruct (npvt_catalog ind u uniform); [|discriminate].
 intro found. inversion found; subst. apply polynomial_operator_exposes.
Qed.
Definition nco_rose_entry ind u uniform : option
 (∑ op : certified_container_operator generic_reduction_abstraction nrs_env nm_source nrs_tree_block ind u uniform,
   container_operator_exposes _ nrs_env nm_source nrs_tree_block ind u uniform op).
Proof.
 destruct ((ind == nrs_rose) && (u == []) && (uniform == 1)) eqn:found.
 - assert (same : ind = nrs_rose).
   { move/andP: found=> [/andP [si su] sn]. now apply eqb_eq. }
   assert (instance : u = []).
   { move/andP: found=> [/andP [si su] sn]. now apply eqb_eq. }
   assert (prefix : uniform = 1).
   { move/andP: found=> [/andP [si su] sn]. now apply eqb_eq. }
   refine (Some (@existT _ _ (compositional_operator _ nrs_env nm_source nrs_tree_block nco_box_catalog ind u uniform
     (nco_rose_source ind u uniform same instance prefix)) _)).
   apply compositional_operator_exposes; [exact nco_box_catalog_exposes|reflexivity].
 - destruct (nco_box_catalog ind u uniform) as [op|] eqn:box; [|exact None].
   exact (Some (@existT _ _ op (nco_box_catalog_exposes _ _ _ _ box))).
Defined.
Definition nco_rose_catalog ind u uniform := option_map (fun entry => entry.π1) (nco_rose_entry ind u uniform).
Lemma nco_rose_catalog_exposes ind u uniform op : nco_rose_catalog ind u uniform = Some op ->
 container_operator_exposes _ nrs_env nm_source nrs_tree_block ind u uniform op.
Proof.
 unfold nco_rose_catalog. destruct (nco_rose_entry ind u uniform) as [[candidate complete]|]; [|discriminate].
 intro found. inversion found; subst. exact complete.
Qed.
Definition nco_recorded ind := if ind == nrs_rose then Some 1 else npvt_recorded ind.
Definition nco_reopening := compositional_view_reopening _ nrs_env nm_source nrs_tree_block nco_rose_catalog nco_recorded.
Definition nco_pass := respecialize_field _ _ _ _ nco_reopening [] nrs_initial.
Example nco_pass_matches : nco_pass = nrs_pass2.
Proof. reflexivity. Qed.
Definition nco_pass_checked : generic_field_expansion nrs_env nm_source nrs_tree_block [] []
 (tInd nrs_rose [] [nrs_tree]) nco_pass :=
 generic_respecialize_field _ _ _ _ nco_reopening _ _ _ _ nrs_initial_checked.
Definition nco_actual := npv_head nrs_marker [] [].
Definition nco_rose actual := npv_nested nrs_rose [] 1 [actual] [].
Definition nco_open := open_compositional_view _ nrs_env nm_source nrs_tree_block nco_rose_catalog [(nrs_marker,[])] 0 (nco_rose nco_actual).
Example nco_source_expansion : generic_field_expansion nrs_env nm_source nrs_tree_block [(nrs_marker,[])] []
 (tInd nrs_rose [] [nrs_head]) nco_open.
Proof. apply (open_compositional_view_checked _ nrs_env nm_source nrs_tree_block nco_rose_catalog
 (nco_rose nco_actual) [(nrs_marker,[])] [] 0). reflexivity. Defined.
Example nco_parser_opens_rose : respecialize_field _ _ _ _ nco_reopening [(nrs_marker,[])]
 (nef_closed (tInd nrs_rose [] [nrs_head])) = nco_open.
Proof. reflexivity. Qed.
Example nco_nested_self_is_exposed : nested_active_field_exposed [(nrs_marker,[])] nco_open = true.
Proof. reflexivity. Qed.
Example nco_two_copies : nested_field_copy_count nco_open = 2.
Proof. reflexivity. Qed.
Example nco_nested_roses : nested_field_copy_count (open_compositional_view _ nrs_env nm_source nrs_tree_block nco_rose_catalog
 [(nrs_marker,[])] 0 (nco_rose (nco_rose nco_actual))) = 4.
Proof. reflexivity. Qed.
Example nco_nested_roses_exposed : nested_active_field_exposed [(nrs_marker,[])]
 (open_compositional_view _ nrs_env nm_source nrs_tree_block nco_rose_catalog [(nrs_marker,[])] 0
 (nco_rose (nco_rose nco_actual))) = true.
Proof. reflexivity. Qed.
Example nco_zero_not_recovered : open_compositional_view _ nrs_env nm_source nrs_tree_block nco_rose_catalog [(nrs_marker,[])] 0
 (npv_nested nrs_rose [] 0 [] [nrs_head]) = nef_closed (tInd nrs_rose [] [nrs_head]).
Proof. reflexivity. Qed.
Fixpoint nco_tower n := match n with 0 => nco_actual | S n => nco_rose (nco_tower n) end.
Lemma nco_tower_registered n : registered_active_view _ nrs_env nm_source nrs_tree_block nco_rose_catalog
 [(nrs_marker,[])] (nco_tower n).
Proof. induction n; [reflexivity|exact IHn]. Qed.
Lemma nco_tower_exposed n heads shift : In (nrs_marker,[]) heads ->
 nested_active_field_exposed heads
 (open_compositional_view _ nrs_env nm_source nrs_tree_block nco_rose_catalog heads shift (nco_tower n)).
Proof.
 intro member. apply (open_compositional_view_exposed _ nrs_env nm_source nrs_tree_block nco_rose_catalog
 nco_rose_catalog_exposes _ [(nrs_marker,[])]); [apply nco_tower_registered|].
 intros x [same|absent]; [now subst|contradiction].
Qed.
Lemma nco_tower_copies n : forall heads shift, nested_field_copy_count
 (open_compositional_view _ nrs_env nm_source nrs_tree_block nco_rose_catalog heads shift (nco_tower n)) = (2*n)%nat.
Proof.
 induction n as [|n IH]; intros heads shift.
 - apply refine_active_closed_copy_count.
 - set (more := (specialization_marker nrs_env.1 nm_source heads
     [lift0 shift (parameter_view_term (nco_tower n))] [],[])::heads).
   change (S ((nested_field_copy_count (open_compositional_view _ nrs_env nm_source nrs_tree_block
     nco_rose_catalog more shift (nco_tower n)) + 0) + ((1+0)+0)) = (2*S n)%nat).
   rw IH. lia.
Qed.
Definition nco_numbered := option_map (fun p => p.π1) (nested_number_field nco_open [((nrs_marker,[]),0)] 1).
Definition nco_copies := match nco_numbered with Some f => nested_numbered_field_copies f | None => [] end.
Definition nco_bindings : nested_head_bindings :=
 ((nrs_marker,[]),{|nht_inductive:=mkInd nrs_target 0;nht_instance:=[];nht_prefix:=[]|}) ::
 map (fun entry => ((entry.2.(nncopy_marker),entry.2.(nncopy_instance)),
   {|nht_inductive:=mkInd nrs_target entry.1;nht_instance:=[];nht_prefix:=[]|})) nco_copies.
Definition nco_calls := map (fun entry => (entry.1,{|ncall_uniform:=1;ncall_mask:=[]|})) nco_copies.
Definition nco_emitted := map (fun entry => nested_compile_numbered_constructors nrs_target [] 0 nco_calls nco_bindings
 entry.2.(nncopy_marker) entry.2.(nncopy_instance) entry.2.(nncopy_constructors)) nco_copies.
Example nco_numbering_reuses_existing_family : map fst nco_copies = [1;2].
Proof. reflexivity. Qed.
Example nco_matches_checked_emission : nco_emitted = nrs_emitted.
Proof. reflexivity. Qed.
End Source.
End NestedCompositionalOpeningTests.

(* ---- run 212: merged from NestedPolynomialOpeningTests.v ---- *)
Module NestedPolynomialOpeningTests.
(** A source-certified recursive list: parameter fields are specialized,
    recursive tails reuse the current copy, and nil/cons share that copy. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.Syntax.PCUICLiftSubst MetaRocq.PCUIC.Syntax.PCUICUnivSubst.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.Nested.NestedPolynomialOpening MetaRocq.SetModel.Nested.NestedParameterViews MetaRocq.SetModel.Nested.NestedGenericPositivity MetaRocq.SetModel.Nested.NestedGenericExpansion MetaRocq.SetModel.Nested.NestedGenericActiveRefinement MetaRocq.SetModel.Nested.NestedGenericActiveRefinement.NestedRepeatedSpecialization MetaRocq.SetModel.Nested.NestedRepeatedSpecializationTests NestedGenericHeadCapturesTests.NestedParameterViewsTests MetaRocq.SetModel.Nested.NestedPositivityExpansion MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMutualDeclarationsTests MetaRocq.SetModel.Nested.NestedMutualSyntaxTests MetaRocq.SetModel.Nested.NestedCapturePruningTests MetaRocq.SetModel.Nested.NestedExpansionNumbering MetaRocq.SetModel.Nested.NestedNumberedCompilation MetaRocq.SetModel.Nested.NestedCapturePruning MetaRocq.SetModel.Nested.NestedCapturePruning.NestedHeadTranslation MetaRocq.SetModel.Nested.NestedCapturePruning.NestedHeadCaptureSupport.
Import MetaRocq.SetModel.Nested.NestedCapturePruningTests.NestedMutualCheckingTests.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia.
Set Default Goal Selector "!".
Definition npo_name : kername := (MPfile [],"SourceList").
Definition npo_ind := mkInd npo_name 0.
Definition npo_nil := ncv_result [tRel 0].
Definition npo_cons := ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant (tRel 0))
 (ncv_argument nm_name Sort.type0 Sort.type0 (nfv_recursive 0 [tRel 1]) (ncv_result [tRel 2])).
Definition npo_view :=
 {| nbv_name := "list"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant; nbv_constructors := [("nil",npo_nil);("cons",npo_cons)] |}.
Definition npo_block := nested_declaration_block npo_name Monomorphic_ctx [nmd_parameter] [npo_view] [].
Definition npo_body := nested_declaration_body npo_name [] 1 [nmd_parameter] 0 npo_view.
Definition npo_env := (mk_global_env ContextSet.empty [(npo_name,InductiveDecl npo_block)] Retroknowledge.empty,Monomorphic_ctx).
Definition npo_field parameter := {| pf_parameter := parameter; pf_name := nm_name; pf_sort := Sort.type0; pf_result_sort := Sort.type0 |}.
Definition npo_first := {| pf_parameter := true; pf_name := nm_name; pf_sort := Sort.type0; pf_result_sort := Sort.sort_of_product Sort.type0 Sort.type0 |}.
Section Source.
Context {cf : checker_flags} {gc : GuardChecker}.
Definition npo_source ind u uniform (same : ind = npo_ind) (instance : u = []) (prefix : uniform = 1) :
 polynomial_parameter_source generic_reduction_abstraction npo_env nm_source ind u uniform.
Proof.
 refine {| pps_container := npo_block; pps_body := npo_body; pps_templates := [[];[npo_first;npo_field false]] |}.
 all: subst ind u uniform.
 all: try reflexivity.
 - split; [now left|reflexivity].
 - discriminate.
 - constructor.
   + intros marker actual. exists (tInd marker [] []). split.
     * apply anc_recursive; repeat constructor; try (eexists; split; [apply up_reduct_red, pos_red_refl|apply up_of_refl]).
     * rw (nested_generic_constructor_instance_all [] [actual] npo_block npo_body _ ltac:(reflexivity)).
       unfold nested_constructor_instance. rw (closedu_subst_instance [] (tInd marker [] []) eq_refl). reflexivity.
   + constructor; [|constructor]. intros marker actual.
     exists (tProd nm_name Sort.type0 (Sort.sort_of_product Sort.type0 Sort.type0) (tRel 0)
       (tProd nm_name Sort.type0 Sort.type0 (tInd marker [] []) (tInd marker [] []))). split.
     * apply anc_product; [apply anc_closed; reflexivity|]. apply anc_product; apply anc_recursive; repeat constructor; try (eexists; split; [apply up_reduct_red, pos_red_refl|apply up_of_refl]).
     * rw (nested_generic_constructor_instance_all [] [actual] npo_block npo_body _ ltac:(reflexivity)).
       unfold nested_constructor_instance.
       rw (closedu_subst_instance [] (tProd nm_name Sort.type0 (Sort.sort_of_product Sort.type0 Sort.type0) (tRel 0)
         (tProd nm_name Sort.type0 Sort.type0 (tInd marker [] []) (tInd marker [] []))) eq_refl).
       reflexivity.
Defined.
Definition npo_catalog ind u uniform : option (polynomial_parameter_source generic_reduction_abstraction npo_env nm_source ind u uniform).
Proof.
 destruct ((ind == npo_ind) && (u == []) && (uniform == 1)) eqn:found; [|exact None].
 refine (Some (npo_source ind u uniform _ _ _)).
 all: move/andP: found=> [/andP [same instance] prefix]; apply eqb_eq; assumption.
Defined.
Definition npo_recorded ind := if ind == npo_ind then Some 1 else None.
Definition npo_reopening := polynomial_view_reopening _ npo_env nm_source nmd_rose npo_catalog npo_recorded.
Definition npo_active := npv_head nrs_marker [] [].
Definition npo_list actual := npv_nested npo_ind [] 1 [actual] [].
Definition npo_open := open_polynomial_view _ npo_env nm_source npo_catalog [(nrs_marker,[])] 0 (npo_list npo_active).
Definition npo_self := polynomial_marker npo_env nm_source [(nrs_marker,[])] nrs_head.
Example npo_recursive_expansion : npo_open = nef_open npo_ind [] [nrs_head] npo_self
 [nec_result [];nec_field nm_name Sort.type0 (Sort.sort_of_product Sort.type0 Sort.type0) (nef_active nrs_marker [] [])
   (nec_field nm_name Sort.type0 Sort.type0 (nef_active npo_self [] []) (nec_result []))].
Proof. reflexivity. Qed.
Example npo_source_expansion : generic_field_expansion npo_env nm_source nmd_rose [(nrs_marker,[])] []
 (tInd npo_ind [] [nrs_head]) npo_open.
Proof. apply (open_polynomial_view_checked _ npo_env nm_source nmd_rose npo_catalog (npo_list npo_active) [(nrs_marker,[])] [] 0). reflexivity. Defined.
Example npo_parser_opens_closed : respecialize_field _ _ _ _ npo_reopening [(nrs_marker,[])]
 (nef_closed (tInd npo_ind [] [nrs_head])) = npo_open.
Proof. reflexivity. Qed.
Example npo_reopened_source : generic_field_expansion npo_env nm_source nmd_rose [(nrs_marker,[])] []
 (tInd npo_ind [] [nrs_head])
 (respecialize_field _ _ _ _ npo_reopening [(nrs_marker,[])] (nef_closed (tInd npo_ind [] [nrs_head]))).
Proof. apply generic_respecialize_field. apply gfe_closed. reflexivity. Defined.
Example npo_tail_allocates_no_copy : nested_field_copy_count npo_open = 1.
Proof. reflexivity. Qed.
Example npo_nested_lists : nested_field_copy_count
 (open_polynomial_view _ npo_env nm_source npo_catalog [(nrs_marker,[])] 0 (npo_list (npo_list (npo_list npo_active)))) = 3.
Proof. reflexivity. Qed.
Example npo_nested_lists_exposed : nested_active_field_exposed [(nrs_marker,[])]
 (open_polynomial_view _ npo_env nm_source npo_catalog [(nrs_marker,[])] 0 (npo_list (npo_list (npo_list npo_active)))) = true.
Proof. reflexivity. Qed.
Example npo_parameter_after_self_lifted :
 polynomial_constructor_expand [npo_field false;npo_field true] npo_self []
 (fun depth => open_polynomial_view _ npo_env nm_source npo_catalog [(nrs_marker,[])] depth
   (npv_head nrs_marker [] [tRel 0])) 0 =
 nec_field nm_name Sort.type0 Sort.type0 (nef_active npo_self [] [])
 (nec_field nm_name Sort.type0 Sort.type0 (nef_active nrs_marker [] [tRel 1]) (nec_result [])).
Proof. reflexivity. Qed.
Example npo_zero_not_recovered : open_polynomial_view _ npo_env nm_source npo_catalog [(nrs_marker,[])] 0
 (npv_nested npo_ind [] 0 [] [nrs_head]) = nef_closed (tInd npo_ind [] [nrs_head]).
Proof. reflexivity. Qed.
Fixpoint npo_tower n := match n with 0 => npo_active | S n => npo_list (npo_tower n) end.
Lemma npo_tower_bound n : polynomial_view_copies _ npo_env nm_source npo_catalog (npo_tower n) = n.
Proof.
 induction n as [|n IH]; [reflexivity|].
 change (S (1 * polynomial_view_copies _ npo_env nm_source npo_catalog (npo_tower n)) = S n).
 now rw IH Nat.mul_1_l.
Qed.
Lemma npo_tower_copies n heads shift : nested_field_copy_count
 (open_polynomial_view _ npo_env nm_source npo_catalog heads shift (npo_tower n)) = n.
Proof. rw open_polynomial_view_copies. apply npo_tower_bound. Qed.
Lemma npo_tower_exposed n : forall heads shift, active_headb heads nrs_marker [] = true ->
 nested_active_field_exposed heads
 (open_polynomial_view _ npo_env nm_source npo_catalog heads shift (npo_tower n)) = true.
Proof.
 induction n as [|n IH]; intros heads shift member.
 - cbn. now rw member.
 - set (more := (polynomial_marker npo_env nm_source heads (lift0 shift (parameter_view_term (npo_tower n))),[])::heads).
   change (true && ((nested_active_field_exposed more
     (open_polynomial_view _ npo_env nm_source npo_catalog more shift (npo_tower n)) && (true && true)) && true) = true).
   cbn. rw !andb_true_r. apply IH.
   unfold more, active_headb in *. cbn. now rw member orb_true_r.
Qed.
Definition npo_numbered := option_map (fun p => p.π1) (nested_number_field npo_open [((nrs_marker,[]),0)] 1).
Definition npo_copies := match npo_numbered with Some f => nested_numbered_field_copies f | None => [] end.
Definition npo_bindings : nested_head_bindings :=
 ((nrs_marker,[]),{|nht_inductive:=mkInd nm_target 0;nht_instance:=[];nht_prefix:=[]|}) ::
 map (fun entry => ((entry.2.(nncopy_marker),entry.2.(nncopy_instance)),
   {|nht_inductive:=mkInd nm_target entry.1;nht_instance:=[];nht_prefix:=[]|})) npo_copies.
Definition npo_calls := map (fun entry => (entry.1,{|ncall_uniform:=1;ncall_mask:=[]|})) npo_copies.
Definition npo_emitted := map (fun entry => nested_compile_numbered_constructors nm_target [] 0 npo_calls npo_bindings
 entry.2.(nncopy_marker) entry.2.(nncopy_instance) entry.2.(nncopy_constructors)) npo_copies.
Example npo_numbering_allocates_one : map fst npo_copies = [1].
Proof. reflexivity. Qed.
Example npo_matches_checked_target :
 map (fun body => Some (map cstr_type body.(ind_ctors))) (skipn 1 nmd_rose.(ind_bodies)) = npo_emitted.
Proof. reflexivity. Qed.
(** The generalized source engine also consumes the previous Box certificates. *)
Definition npo_wrapper_catalog ind u uniform := option_map
 (polynomial_of_unary _ nrs_env nm_source ind u uniform) (npvt_catalog ind u uniform).
Definition npo_wrapper_reopening := polynomial_view_reopening _ nrs_env nm_source nrs_tree_block
 npo_wrapper_catalog npvt_recorded.
Definition npo_wrapper_pass := respecialize_field _ _ _ _ npo_wrapper_reopening [] nrs_initial.
Definition npo_wrapper_pass_checked := generic_respecialize_field _ _ _ _ npo_wrapper_reopening _ _ _ _ nrs_initial_checked.
Example npo_wrapper_compatibility : npo_wrapper_pass = npvt_pass.
Proof. reflexivity. Qed.
End Source.
End NestedPolynomialOpeningTests.

(* ---- run 212: merged from NestedSourceExtractionTests.v ---- *)
Module NestedSourceExtractionTests.
(** Constructor views and abstraction proofs come from original source
    metadata. The tests deliberately include shapes outside the reader. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.Nested.NestedSourceExtraction MetaRocq.SetModel.Nested.NestedCompositionalOpening NestedGenericHeadCapturesTests.NestedCompositionalOpeningTests NestedGenericHeadCapturesTests.NestedPolynomialOpeningTests MetaRocq.SetModel.Nested.NestedPolynomialOpening NestedGenericHeadCapturesTests.NestedParameterViewsTests MetaRocq.SetModel.Nested.NestedRepeatedSpecializationTests MetaRocq.SetModel.Nested.NestedMutualSyntaxTests MetaRocq.SetModel.Nested.NestedMutualDeclarationsTests MetaRocq.SetModel.Nested.NestedGenericPositivity MetaRocq.SetModel.Nested.NestedPositivityExpansion MetaRocq.SetModel.Nested.NestedExpansionNumbering MetaRocq.SetModel.Nested.NestedNumberedCompilation MetaRocq.SetModel.Nested.NestedCapturePruning MetaRocq.SetModel.Nested.NestedCapturePruning.NestedHeadTranslation MetaRocq.SetModel.Nested.NestedCapturePruning.NestedHeadCaptureSupport.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Set Default Goal Selector "!".
Definition nse_list_fields := [
 {|nsf_name:=nm_name; nsf_sort:=Sort.type0; nsf_result_sort:=Sort.sort_of_product Sort.type0 Sort.type0; nsf_recipe:=nsr_parameter|};
 nco_field nsr_self].
Example nse_read_list : read_source_templates (fun _ => None) nm_source npo_ind npo_block npo_body npo_body.(ind_ctors) =
 Some [[];nse_list_fields].
Proof. reflexivity. Qed.
Example nse_read_rose : read_source_templates npvt_recorded nm_source nrs_rose nrs_rose_block nrs_rose_body nrs_rose_body.(ind_ctors) =
 Some [[nco_field nsr_parameter];[nco_field (nsr_apply nrs_box [] 1 nsr_self)]].
Proof. reflexivity. Qed.
Example nse_read_box : read_source_templates (fun _ => None) nm_source nrs_box nmd_parameter_block ngh_body ngh_body.(ind_ctors) =
 Some [[nco_field nsr_parameter]].
Proof. reflexivity. Qed.
Example nse_no_nonuniform_self : read_source_recipe npvt_recorded nrs_rose 1 (tInd nrs_rose [] [tRel 0]) = None.
Proof. reflexivity. Qed.
Example nse_no_negative_field : read_source_recipe npvt_recorded nrs_rose 0
 (tProd nm_name Sort.type0 Sort.type0 (tInd nrs_rose [] [tRel 0]) (tRel 1)) = None.
Proof. reflexivity. Qed.
Example nse_no_larger_prefix : read_source_recipe (fun _ => Some 0) nrs_rose 0
 (tInd nrs_box [] [tInd nrs_rose [] [tRel 0]]) = None.
Proof. reflexivity. Qed.
Example nse_no_undeclared_nested_view : read_source_recipe (fun _ => None) nrs_rose 0
 (tInd nrs_box [] [tInd nrs_rose [] [tRel 0]]) = None.
Proof. reflexivity. Qed.
Example nse_no_unhandled_mutual_head : read_source_recipe npvt_recorded nrs_rose 0
 (tInd (mkInd nrs_rose.(inductive_mind) 1) [] [tRel 0]) = None.
Proof. reflexivity. Qed.
Example nse_no_preceding_field_as_parameter : read_source_recipe npvt_recorded nrs_rose 2 (tRel 0) = None.
Proof. reflexivity. Qed.
Example nse_no_indexed_result : read_source_constructor npvt_recorded nrs_rose 0
 (tInd nrs_rose [] [tRel 0;tRel 0]) = None.
Proof. reflexivity. Qed.
Section Sources.
Context {cf : checker_flags} {gc : GuardChecker}.
Definition nse_list_source uniform : option (compositional_parameter_source generic_reduction_abstraction npo_env nm_source npo_ind [] uniform).
Proof.
 refine (read_compositional_source npo_env (fun _ => None) nm_source npo_ind uniform npo_block npo_body _ _ _ _ _ _ _ _ _ _).
 all: try reflexivity.
 - split; [now left|reflexivity].
 - discriminate.
Defined.
Example nse_list_source_found : option_map (cps_templates _ _ _ _ _ _) (nse_list_source 1) = Some [[];nse_list_fields].
Proof. reflexivity. Qed.
Example nse_source_zero_not_recovered : nse_list_source 0 = None.
Proof. reflexivity. Qed.
Definition nse_rose_source : option (compositional_parameter_source generic_reduction_abstraction nrs_env nm_source nrs_rose [] 1).
Proof.
 refine (read_compositional_source nrs_env npvt_recorded nm_source nrs_rose 1 nrs_rose_block nrs_rose_body _ _ _ _ _ _ _ _ _ _).
 all: try reflexivity.
 - split; [now left|reflexivity].
 - discriminate.
Defined.
Example nse_rose_source_found : option_map (cps_templates _ _ _ _ _ _) nse_rose_source =
 Some [[nco_field nsr_parameter];[nco_field (nsr_apply nrs_box [] 1 nsr_self)]].
Proof. reflexivity. Qed.
Definition nse_open := option_map (fun source =>
 cco_run _ _ _ _ _ _ _ (compositional_operator _ nrs_env nm_source nrs_tree_block nco_box_catalog _ _ _ source)
   [(nrs_marker,[])] nrs_head (fun _ _ => nef_active nrs_marker [] [])) nse_rose_source.
Example nse_extracted_open_matches : nse_open = Some nco_open.
Proof. reflexivity. Qed.
Definition nse_numbered := match nse_open with
 | Some expanded => option_map (fun p => p.π1) (nested_number_field expanded [((nrs_marker,[]),0)] 1)
 | None => None end.
Definition nse_copies := match nse_numbered with Some f => nested_numbered_field_copies f | None => [] end.
Definition nse_bindings : nested_head_bindings :=
 ((nrs_marker,[]),{|nht_inductive:=mkInd nrs_target 0;nht_instance:=[];nht_prefix:=[]|}) ::
 map (fun entry => ((entry.2.(nncopy_marker),entry.2.(nncopy_instance)),
   {|nht_inductive:=mkInd nrs_target entry.1;nht_instance:=[];nht_prefix:=[]|})) nse_copies.
Definition nse_calls := map (fun entry => (entry.1,{|ncall_uniform:=1;ncall_mask:=[]|})) nse_copies.
Definition nse_emitted := map (fun entry => nested_compile_numbered_constructors nrs_target [] 0 nse_calls nse_bindings
 entry.2.(nncopy_marker) entry.2.(nncopy_instance) entry.2.(nncopy_constructors)) nse_copies.
Example nse_extracted_emission_matches : nse_emitted = nco_emitted.
Proof. reflexivity. Qed.
End Sources.
End NestedSourceExtractionTests.

(* ---- run 212: merged from NestedEnvironmentCatalogTests.v ---- *)
Module NestedEnvironmentCatalogTests.
(** The source environment and recorded counts are the only catalog inputs:
    no per-container metadata proofs, templates or operator stages. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.Nested.NestedEnvironmentCatalog MetaRocq.SetModel.Nested.NestedCompositionalOpening NestedGenericHeadCapturesTests.NestedCompositionalOpeningTests NestedGenericHeadCapturesTests.NestedSourceExtractionTests MetaRocq.SetModel.Nested.NestedRepeatedSpecializationTests MetaRocq.SetModel.Nested.NestedGenericActiveRefinement MetaRocq.SetModel.Nested.NestedGenericActiveRefinement.NestedRepeatedSpecialization MetaRocq.SetModel.Nested.NestedGenericExpansion MetaRocq.SetModel.Nested.NestedGenericPositivity MetaRocq.SetModel.Nested.NestedPositivityExpansion MetaRocq.SetModel.Nested.NestedExpansionNumbering MetaRocq.SetModel.Nested.NestedNumberedCompilation MetaRocq.SetModel.Nested.NestedCapturePruning MetaRocq.SetModel.Nested.NestedCapturePruning.NestedHeadTranslation MetaRocq.SetModel.Nested.NestedCapturePruning.NestedHeadCaptureSupport MetaRocq.SetModel.Nested.NestedParameterViews MetaRocq.SetModel.Nested.NestedMutualSyntaxTests MetaRocq.SetModel.Nested.NestedEnvironmentCatalog.NestedCatalogShape MetaRocq.SetModel.Nested.NestedCompositionalOpening.NestedCompositionalShape MetaRocq.SetModel.Nested.ModelNestedJointPositivity MetaRocq.SetModel.Nested.ModelNestedJointPositivity.NestedCatalogCompilation.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Set Default Goal Selector "!".
Section Catalog.
Context {cf : checker_flags} {gc : GuardChecker}.
Definition nec_catalog := environment_catalog nrs_env nm_source nrs_tree_block nco_recorded.
Example nec_rose_found : isSome (nec_catalog nrs_rose [] 1) = true.
Proof. reflexivity. Qed.
Example nec_box_found : isSome (nec_catalog nrs_box [] 1) = true.
Proof. reflexivity. Qed.
Example nec_zero_not_recovered : isSome (environment_catalog nrs_env nm_source nrs_tree_block
 (fun _ => Some 0) nrs_rose [] 0) = false.
Proof. reflexivity. Qed.
Example nec_wrong_selected_count : isSome (nec_catalog nrs_rose [] 0) = false.
Proof. reflexivity. Qed.
Example nec_missing_nested_registration : isSome (environment_catalog nrs_env nm_source nrs_tree_block
 (fun ind => if ind == nrs_rose then Some 1 else None) nrs_rose [] 1) = false.
Proof. reflexivity. Qed.
Definition nec_wrong_order := (set_declarations nrs_env.1 (rev nrs_env.1.(declarations)),nrs_env.2).
Example nec_forward_dependency_not_opened : isSome
 (environment_catalog nec_wrong_order nm_source nrs_tree_block nco_recorded nrs_rose [] 1) = false.
Proof. reflexivity. Qed.
Definition nec_reopening := environment_reopening nrs_env nm_source nrs_tree_block nco_recorded.
Definition nec_pass := respecialize_field _ _ _ _ nec_reopening [] nrs_initial.
Example nec_original_pass_matches : nec_pass = nrs_pass2.
Proof. reflexivity. Qed.
Definition nec_original_source_checked : generic_field_expansion nrs_env nm_source nrs_tree_block [] []
 (tInd nrs_rose [] [nrs_tree]) nec_pass :=
 generic_respecialize_field _ _ _ _ nec_reopening _ _ _ _ nrs_initial_checked.
Definition nec_open := open_compositional_view _ nrs_env nm_source nrs_tree_block nec_catalog
 [(nrs_marker,[])] 0 (nco_rose nco_actual).
Example nec_open_matches : nec_open = nco_open.
Proof. reflexivity. Qed.
Lemma nec_tower_registered n : registered_active_view _ nrs_env nm_source nrs_tree_block nec_catalog
 [(nrs_marker,[])] (nco_tower n).
Proof. induction n; [reflexivity|exact IHn]. Qed.
Lemma nec_tower_exposed n heads shift : In (nrs_marker,[]) heads ->
 nested_active_field_exposed heads (open_compositional_view _ nrs_env nm_source nrs_tree_block nec_catalog heads shift (nco_tower n)).
Proof.
 intro member. apply (environment_catalog_view_exposed nrs_env nm_source nrs_tree_block nco_recorded
 _ [(nrs_marker,[])]); [apply nec_tower_registered|].
 intros x [same|absent]; [now subst|contradiction].
Qed.
Lemma nec_tower_nullary n heads shift : In (nrs_marker,[]) heads ->
 nullary_expanded_field (open_compositional_view _ nrs_env nm_source nrs_tree_block nec_catalog heads shift (nco_tower n)).
Proof.
 intro member. apply (environment_catalog_view_nullary nrs_env nm_source nrs_tree_block nco_recorded
 _ [(nrs_marker,[])]); [apply nec_tower_registered|].
 intros x [same|absent]; [now subst|contradiction].
Qed.
Lemma nec_open_nullary : nullary_expanded_field nec_open.
Proof. apply (nec_tower_nullary 1). now left. Qed.
Definition nec_numbered := option_map (fun p => p.π1) (nested_number_field nec_open [((nrs_marker,[]),0)] 1).
Definition nec_copies := match nec_numbered with Some f => nested_numbered_field_copies f | None => [] end.
Definition nec_bindings : nested_head_bindings :=
 ((nrs_marker,[]),{|nht_inductive:=mkInd nrs_target 0;nht_instance:=[];nht_prefix:=[]|}) ::
 map (fun entry => ((entry.2.(nncopy_marker),entry.2.(nncopy_instance)),
   {|nht_inductive:=mkInd nrs_target entry.1;nht_instance:=[];nht_prefix:=[]|})) nec_copies.
Definition nec_calls := map (fun entry => (entry.1,{|ncall_uniform:=1;ncall_mask:=[]|})) nec_copies.
Definition nec_emitted := map (fun entry => nested_compile_numbered_constructors nrs_target [] 0 nec_calls nec_bindings
 entry.2.(nncopy_marker) entry.2.(nncopy_instance) entry.2.(nncopy_constructors)) nec_copies.
Example nec_emission_matches : nec_emitted = nco_emitted.
Proof. reflexivity. Qed.
Lemma nec_calls_valid : nullary_call_table nec_calls.
Proof. apply nullary_copy_calls_valid. Qed.
Lemma nec_bindings_empty : empty_head_prefixes nec_bindings.
Proof. change (empty_head_prefixes (tl nec_bindings)). apply empty_copy_bindings. Qed.
Lemma nec_copies_nullary : forallb nullary_copy_shape nec_copies.
Proof.
 unfold nec_copies, nec_numbered.
 destruct (nested_number_field nec_open [((nrs_marker, []), 0)] 1) as [[numbered numbering]|]; [|reflexivity].
 cbn [option_map]. apply nullary_field_inventory.
 eapply nullary_numbering_field; [exact numbering|exact nec_open_nullary].
Qed.
Lemma nec_emitted_total : forallb isSome nec_emitted.
Proof. reflexivity. Qed.
Lemma nec_emitted_nullary : forallb (fun output => match output with Some sources => forallb nullary_constructor sources | None => false end) nec_emitted.
Proof.
 unfold nec_emitted. rw forallb_map. apply forallb_forall. intros entry inside.
 pose proof ((proj1 (forallb_forall _ _) nec_copies_nullary) entry inside) as shape.
 destruct (nested_compile_numbered_constructors nrs_target [] 0 nec_calls nec_bindings
   (nncopy_marker entry.2) (nncopy_instance entry.2) (nncopy_constructors entry.2)) as [sources|] eqn:emitted.
 - eapply nullary_compile_constructors; [exact shape|exact nec_calls_valid|exact nec_bindings_empty|exact emitted].
 - pose proof nec_emitted_total as total. unfold nec_emitted in total. rw forallb_map in total.
   pose proof ((proj1 (forallb_forall _ _) total) entry inside) as succeeds.
   rw emitted in succeeds. discriminate.
Qed.
End Catalog.
End NestedEnvironmentCatalogTests.

(* ---- run 212: merged from NestedFiniteTargetTests.v ---- *)
Module NestedFiniteTargetTests.
(** Actual automatic-catalog emissions are read, assembled and checked by the
    general backend. No fixture-specific typing or positivity proof is used. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.Nested.NestedFiniteTarget MetaRocq.SetModel.Nested.NestedFiniteTargetReading NestedGenericHeadCapturesTests.NestedEnvironmentCatalogTests MetaRocq.SetModel.Nested.NestedRepeatedSpecializationTests MetaRocq.SetModel.Nested.NestedMutualSyntaxTests MetaRocq.SetModel.Nested.NestedNumberedCompilation MetaRocq.SetModel.Nested.NestedExpansionNumbering MetaRocq.SetModel.Nested.NestedMutualDeclarations NestedGenericHeadCapturesTests.NestedPolynomialOpeningTests MetaRocq.SetModel.Nested.NestedMutualDeclarationsTests.
Import Stdlib.ssr.ssreflect.
Set Default Goal Selector "!".
Section ActualOutput.
Context {cf : checker_flags} {gc : GuardChecker}.
Definition nft_main_output :=
 match nec_numbered with
 | Some f => match nested_compile_numbered_field nrs_target [] 0 nec_calls nec_bindings f with
   | Some field => Some [nrs_family 0; tProd nm_name Sort.type0 Sort.type0 field (nrs_family 0)]
   | None => None end
 | None => None end.
Definition nft_outputs := nft_main_output :: nec_emitted.
Definition nft_labels : list (ident * list ident) :=
 [("Tree",["leaf";"node"]);("RoseTree",["leaf";"node"]);("BoxRoseTree",["box"])].
Definition nft_families :=
 [{|ff_name:="Tree";ff_constructors:=[("leaf",[]);("node",[(nm_name,1)])]|};
  {|ff_name:="RoseTree";ff_constructors:=[("leaf",[(nm_name,0)]);("node",[(nm_name,2)])]|};
  {|ff_name:="BoxRoseTree";ff_constructors:=[("box",[(nm_name,1)])]|}].
Example nft_read_actual_output : read_finite_emissions nrs_target nft_labels nft_outputs = Some nft_families.
Proof. reflexivity. Qed.
Lemma nft_bounded : finite_target_bounded nft_families.
Proof. exact (proj1 (read_finite_emissions_sound _ _ _ _ nft_read_actual_output)). Qed.
Theorem nft_actual_output_checked Σ : on_inductive (lift_typing typing) Σ nrs_target (finite_target nrs_target nft_families).
Proof. apply (finite_target_checked nrs_target); exact nft_bounded. Qed.
Example nft_same_metadata : finite_target nrs_target nft_families = nrs_mutual.
Proof. reflexivity. Qed.
Example nft_no_dropped_emission : read_finite_emissions nrs_target nft_labels [nft_main_output;None;last nec_emitted None] = None.
Proof. reflexivity. Qed.
Example nft_no_dropped_constructor : name_finite_emissions [("Tree",["leaf";"node"])] [Some [nrs_family 0]] = None.
Proof. reflexivity. Qed.
Definition nft_list_main_output :=
 match npo_numbered with
 | Some f => match nested_compile_numbered_field nm_target [] 0 npo_calls npo_bindings f with
   | Some field => Some [tProd nm_name Sort.type0 Sort.type0 field (tInd (mkInd nm_target 0) [] [])]
   | None => None end
 | None => None end.
Definition nft_list_outputs := nft_list_main_output :: npo_emitted.
Definition nft_list_labels : list (ident * list ident) := [("tree",["node"]);("tree_list",["nil";"cons"])].
Definition nft_list_families :=
 [{|ff_name:="tree";ff_constructors:=[("node",[(nm_name,1)])]|};
  {|ff_name:="tree_list";ff_constructors:=[("nil",[]);("cons",[(nm_name,0);(nm_name,1)])]|}].
Example nft_read_list_output : read_finite_emissions nm_target nft_list_labels nft_list_outputs = Some nft_list_families.
Proof. reflexivity. Qed.
Example nft_list_metadata : finite_target nm_target nft_list_families = nmd_rose.
Proof. reflexivity. Qed.
Theorem nft_list_output_checked Σ : on_inductive (lift_typing typing) Σ nm_target (finite_target nm_target nft_list_families).
Proof.
 apply (finite_target_checked nm_target).
 exact (proj1 (read_finite_emissions_sound _ _ _ _ nft_read_list_output)).
Qed.
End ActualOutput.
Definition nft_good_field := tProd nm_name Sort.type0 Sort.type0 (nrs_family 0) (nrs_family 0).
Example nft_reject_out_of_range : read_finite_constructor nrs_target 1 0
 (tProd nm_name Sort.type0 Sort.type0 (nrs_family 1) (nrs_family 0)) = None.
Proof. reflexivity. Qed.
Example nft_reject_wrong_result : read_finite_constructor nrs_target 2 0 (nrs_family 1) = None.
Proof. reflexivity. Qed.
Example nft_reject_foreign_head : read_finite_constructor nrs_target 1 0
 (tProd nm_name Sort.type0 Sort.type0 nrs_tree (nrs_family 0)) = None.
Proof. reflexivity. Qed.
Example nft_reject_nonempty_instance : read_finite_constructor nrs_target 1 0
 (tInd (mkInd nrs_target 0) [Universe.zero] []) = None.
Proof. reflexivity. Qed.
Example nft_reject_residual_argument : read_finite_constructor nrs_target 1 0
 (tInd (mkInd nrs_target 0) [] [tRel 0]) = None.
Proof. reflexivity. Qed.
Example nft_reject_wrong_sort : read_finite_constructor nrs_target 1 0
 (tProd nm_name Sort.sProp Sort.type0 (nrs_family 0) (nrs_family 0)) = None.
Proof. reflexivity. Qed.
Example nft_reject_wrong_result_sort : read_finite_constructor nrs_target 1 0
 (tProd nm_name Sort.type0 Sort.sProp (nrs_family 0) (nrs_family 0)) = None.
Proof. reflexivity. Qed.
Example nft_reject_irrelevant_field : read_finite_constructor nrs_target 1 0
 (tProd {|binder_name:=nAnon;binder_relevance:=Irrelevant|} Sort.type0 Sort.type0 (nrs_family 0) (nrs_family 0)) = None.
Proof. reflexivity. Qed.
Example nft_reject_constructor_let : read_finite_constructor nrs_target 1 0
 (tLetIn nm_name Sort.type0 (nrs_family 0) (tSort Sort.type0) (nrs_family 0) (tSort Sort.type0)) = None.
Proof. reflexivity. Qed.
End NestedFiniteTargetTests.

(* ---- run 212: merged from NestedGenericLexicalCapturesTests.v ---- *)
Module NestedGenericLexicalCapturesTests.
(** Scope/expansion regressions: an opening inside a function field inherits
    its parent's computed captures, shifted past the function argument. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification MetaRocq.PCUIC.Syntax.PCUICUnivSubst.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMutualDeclarationsTests MetaRocq.SetModel.Nested.NestedMutualSyntaxTests MetaRocq.SetModel.Nested.NestedCapturePruningTests MetaRocq.SetModel.Nested.NestedPositivityExpansion MetaRocq.SetModel.Nested.NestedExpansionNumbering MetaRocq.SetModel.Nested.NestedGenericPositivity MetaRocq.SetModel.Nested.NestedGenericExpansion MetaRocq.SetModel.Nested.NestedGenericMaterialReduction MetaRocq.SetModel.Nested.NestedGenericHeadCaptures MetaRocq.SetModel.Nested.NestedCapturePruning MetaRocq.SetModel.Nested.NestedCapturePruning.NestedHeadTranslation MetaRocq.SetModel.Nested.NestedCapturePruning.NestedHeadCaptureSupport MetaRocq.SetModel.Nested.NestedGenericHeadCaptures.NestedLexicalHeadBindings MetaRocq.SetModel.Nested.NestedGenericLexicalCaptures.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia.
Set Default Goal Selector "!".
Definition ngl_sort := subst_instance_sort [] Sort.type0.
Definition ngl_inner := nef_open (mkInd nm_target 0) [] [tRel 2] ngh_self
 [nec_field nm_name ngl_sort ngl_sort (nef_closed (tRel 2)) (nec_result [])].
Definition ngl_function := tProd nm_name Sort.type0 Sort.type0 (tRel 1)
 (tInd (mkInd nm_target 0) [] [tRel 2]).
Definition ngl_tree := nef_open (mkInd nm_target 0) [] [ngl_function] ngh_parent
 [nec_field nm_name ngl_sort ngl_sort
   (nef_product nm_name Sort.type0 Sort.type0 (tRel 1) ngl_inner) (nec_result [])].
Definition ngl_numbered := nnf_open (mkInd nm_target 0) [] [ngl_function] ngh_parent 7
 [nnc_field nm_name ngl_sort ngl_sort
   (nnf_product nm_name Sort.type0 Sort.type0 (tRel 1)
     (nnf_open (mkInd nm_target 0) [] [tRel 2] ngh_self 8
       [nnc_field nm_name ngl_sort ngl_sort (nnf_closed (tRel 2)) (nnc_result [])]))
   (nnc_result [])].
Definition ngl_numbering : nested_field_numbering [] 7 ngl_tree ngl_numbered.
Proof. repeat constructor. Defined.
Section Expansion.
Context {cf : checker_flags} {gc : GuardChecker}.
Definition ngl_box_open Γ heads marker actual child :
 marker.(inductive_ind) = 0 ->
 closedn #|Γ| actual -> lookup_env ngh_env.1 marker.(inductive_mind) = None ->
 marker.(inductive_mind) <> nm_source ->
 All (fun h => marker.(inductive_mind) <> h.1.(inductive_mind)) heads ->
 no_ind_occ marker.(inductive_mind) actual ->
 generic_container_expansion ngh_env nm_source nmd_rose ((marker,[])::heads) Γ marker []
   (tProd nm_name ngl_sort ngl_sort (lift0 0 actual) (tInd marker [] [])) child ->
 generic_field_expansion ngh_env nm_source nmd_rose heads Γ (tInd (mkInd nm_target 0) [] [actual])
   (nef_open (mkInd nm_target 0) [] [actual] marker [child]).
Proof.
 intros marker_zero scope missing foreign fresh absent expanded.
 eapply gfe_open with (container := nmd_parameter_block) (body := ngh_body) (nrec := 1).
 - split; [now left|reflexivity].
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - discriminate.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - constructor.
 - cbn. now rw scope.
 - exact missing.
 - exact foreign.
 - exact fresh.
 - constructor; [exact absent|constructor].
 - constructor; [|constructor].
   exists (tProd nm_name Sort.type0 Sort.type0 (tRel 0) (tInd marker [] [])). split.
   + apply anc_product; [apply anc_closed; reflexivity|].
     apply anc_recursive; repeat constructor; try (eexists; split; [apply up_reduct_red, pos_red_refl|apply up_of_refl]).
   + exact expanded.
 - exact marker_zero.
Defined.
Definition ngl_expansion : generic_field_expansion ngh_env nm_source nmd_rose [] cp_context
 (tInd (mkInd nm_target 0) [] [ngl_function]) ngl_tree.
Proof.
 apply ngl_box_open; try reflexivity; try discriminate; [constructor|].
 apply gce_field; [|apply gce_result; constructor].
 apply gfe_product; [reflexivity|].
 apply ngl_box_open; try reflexivity; try discriminate.
 - constructor; [discriminate|constructor].
 - apply gce_field; [apply gfe_closed; reflexivity|apply gce_result; constructor].
Defined.
(** The nested expansion retains the generic positivity of its source. *)
Lemma ngl_expansion_positive : generic_positive_argument ngh_env nm_source nmd_rose [] cp_context
 (tInd (mkInd nm_target 0) [] [ngl_function]).
Proof. eapply generic_expansion_field_positive; exact ngl_expansion. Qed.
Lemma ngl_material_positive : generic_positive_argument ngh_env nm_source nmd_rose [] cp_context
 (material_field_term nm_source (abstract_ind_instance nmd_rose) ngl_tree).
Proof. eapply generic_material_field_positive; exact ngl_expansion. Qed.
Context {gcc : GuardCheckerCorrect} (wfenv : wf ngh_env.1).
Definition ngl_plans := generic_lexical_field ngh_env wfenv nm_source nm_target nmd_rose []
 (fun _ _ => false) [] cp_context _ ngl_tree ngl_expansion
 ltac:(repeat constructor) eq_refl eq_refl [] 7 ngl_numbered ngl_numbering
 (nested_original_head_bindings nm_source [] nm_target [] 2) eq_refl.
Fixpoint ngl_summary entries
 (plans : All (generic_lexical_copy_plan ngh_env nm_source nm_target nmd_rose [] (fun _ _ => false)) entries)
 : list (nat * list bool * list term).
Proof.
 destruct plans as [|entry rest [origin [external plan]] tail]; [exact []|].
 destruct plan as [mask computed certified].
 exact ((entry.1,mask,nested_head_capture_roots external)::ngl_summary _ tail).
Defined.
Example ngl_parent_then_child : ngl_summary _ ngl_plans =
 [(7,[false;true;false],[]);(8,[false;false;true;false],[tRel 2])].
Proof. reflexivity. Qed.
Definition ngl_sibling := nef_open (mkInd nm_target 0) [] [tRel 2] ngh_parent
 [nec_field nm_name ngl_sort ngl_sort (nef_closed (tRel 2)) (nec_result [])].
Definition ngl_constructor := nec_field nm_name Sort.type0 Sort.type0 ngl_tree
 (nec_field nm_name Sort.type0 Sort.type0 ngl_sibling (nec_result [])).
Definition ngl_constructor_type := tProd nm_name Sort.type0 Sort.type0
 (tInd (mkInd nm_target 0) [] [ngl_function])
 (tProd nm_name Sort.type0 Sort.type0 (tInd (mkInd nm_target 0) [] [tRel 2])
   (tInd (mkInd nm_source 0) [] [])).
Definition ngl_constructor_numbered := nnc_field nm_name Sort.type0 Sort.type0 ngl_numbered
 (nnc_field nm_name Sort.type0 Sort.type0
   (nnf_open (mkInd nm_target 0) [] [tRel 2] ngh_parent 9
     [nnc_field nm_name ngl_sort ngl_sort (nnf_closed (tRel 2)) (nnc_result [])])
   (nnc_result [])).
Definition ngl_constructor_numbering : nested_constructor_numbering [] 7 ngl_constructor ngl_constructor_numbered.
Proof. repeat constructor. Defined.
Definition ngl_constructor_expansion : generic_container_expansion ngh_env nm_source nmd_rose []
 cp_context (mkInd nm_source 0) [] ngl_constructor_type ngl_constructor.
Proof.
 apply gce_field; [exact ngl_expansion|]. apply gce_field; [|apply gce_result; constructor].
 apply ngl_box_open; try reflexivity; try discriminate; [constructor|].
 apply gce_field; [apply gfe_closed; reflexivity|apply gce_result; constructor].
Defined.
Lemma ngl_outer_material_positive :
 generic_positive_constructor ngh_env nm_source nmd_rose 0 cp_context
   (material_constructor_term nm_source (abstract_ind_instance nmd_rose)
      (mkInd nm_source 0) [] ngl_constructor).
Proof.
 eapply generic_material_outer_positive; try reflexivity.
 exact ngl_constructor_expansion.
Qed.

Definition ngl_constructor_plans := generic_lexical_constructor ngh_env wfenv nm_source nm_target nmd_rose []
 (fun _ _ => false) [] cp_context (mkInd nm_source 0) [] _ ngl_constructor ngl_constructor_expansion
 ltac:(repeat constructor) eq_refl eq_refl [] 7 ngl_constructor_numbered ngl_constructor_numbering
 (nested_original_head_bindings nm_source [] nm_target [] 2) eq_refl.
Example ngl_sibling_pops_reused_marker : ngl_summary _ ngl_constructor_plans =
 [(7,[false;true;false],[]);(8,[false;false;true;false],[tRel 2]);(9,[false;false;true;false],[])].
Proof. reflexivity. Qed.
Fixpoint ngl_binding_targets entries
 (plans : All (generic_lexical_copy_plan ngh_env nm_source nm_target nmd_rose [] (fun _ _ => false)) entries)
 : list (list inductive).
Proof.
 destruct plans as [|entry rest [origin [external plan]] tail]; [exact []|].
 exact (map (fun binding => binding.2.(nht_inductive)) external :: ngl_binding_targets _ tail).
Defined.
Example ngl_family_numbers_and_lexical_stack : ngl_binding_targets _ ngl_constructor_plans =
 [[mkInd nm_target 0;mkInd nm_target 1];
  [mkInd nm_target 9;mkInd nm_target 0;mkInd nm_target 1];
  [mkInd nm_target 0;mkInd nm_target 1]].
Proof. reflexivity. Qed.
End Expansion.
End NestedGenericLexicalCapturesTests.

(* ---- run 212: merged from NestedNumberedCompilationTests.v ---- *)
Module NestedNumberedCompilationTests.
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.Nested.NestedNumberedCompilation MetaRocq.SetModel.Nested.NestedExpansionNumbering MetaRocq.SetModel.Nested.NestedGenericLexicalCaptures NestedGenericHeadCapturesTests.NestedGenericLexicalCapturesTests MetaRocq.SetModel.Nested.NestedMutualDeclarationsTests MetaRocq.SetModel.Nested.NestedMutualSyntaxTests MetaRocq.SetModel.Nested.NestedCapturePruningTests MetaRocq.SetModel.Nested.NestedGenericHeadCaptures MetaRocq.SetModel.Nested.NestedGenericHeadCaptures.NestedLexicalHeadBindings.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Set Default Goal Selector "!".
Section Compilation.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 (wfenv : wf ngh_env.1).
Definition nnc_plans := ngl_constructor_plans wfenv.
Definition nnc_calls := nested_calls_of_plans ngh_env nm_source nm_target nmd_rose []
 (fun _ _ => false) _ nnc_plans.
Definition nnc_originals := nested_original_head_bindings nm_source [] nm_target [] 2.
Example nnc_root_constructor :
 nested_compile_numbered_constructor nm_target [] 2 nnc_calls nnc_originals (mkInd nm_source 0) []
 ngl_constructor_numbered = Some
 (tProd nm_name Sort.type0 Sort.type0 (tInd (mkInd nm_target 9) [] [tRel 1])
   (tProd nm_name Sort.type0 Sort.type0 (tInd (mkInd nm_target 11) [] [tRel 2])
     (tInd (mkInd nm_target 0) [] []))).
Proof. reflexivity. Qed.
Example nnc_nested_copy_constructors :
 nested_emit_planned_copies ngh_env nm_source nm_target nmd_rose [] (fun _ _ => false) _ nnc_plans =
 Some [
 {| ncompiled_id := 7; ncompiled_erased_prefix := 1; ncompiled_captures := [cp_type];
    ncompiled_constructors := [tProd nm_name ngl_sort ngl_sort
      (tProd nm_name Sort.type0 Sort.type0 (tRel 0) (tInd (mkInd nm_target 10) [] [tRel 1]))
      (tInd (mkInd nm_target 9) [] [tRel 1])]; ncompiled_capture_supported := true |};
 {| ncompiled_id := 8; ncompiled_erased_prefix := 1; ncompiled_captures := [cp_type];
    ncompiled_constructors := [tProd nm_name ngl_sort ngl_sort (tRel 0) (tInd (mkInd nm_target 10) [] [tRel 1])]; ncompiled_capture_supported := true |};
 {| ncompiled_id := 9; ncompiled_erased_prefix := 1; ncompiled_captures := [cp_type];
    ncompiled_constructors := [tProd nm_name ngl_sort ngl_sort (tRel 0) (tInd (mkInd nm_target 11) [] [tRel 1])]; ncompiled_capture_supported := true |}].
Proof. reflexivity. Qed.
Example nnc_missing_copy_rejected :
 nested_compile_numbered_field nm_target [] 2 [] nnc_originals ngl_numbered = None.
Proof. reflexivity. Qed.
Example nnc_retains_nonuniform_suffix :
 nested_compile_numbered_field nm_target [] 2 [(0,{| ncall_uniform := 1; ncall_mask := [false;true] |})]
 nnc_originals (nnf_open (mkInd nm_target 0) [] [tSort Sort.type0;tRel 0] ngh_self 0 []) =
 Some (tInd (mkInd nm_target 2) [] [tRel 1;tRel 0]).
Proof. reflexivity. Qed.
Example nnc_source_and_target_instances_distinct (cd : constructor_body) :
 nested_compile_roots nm_source [] nm_target (Instance.of_level_instance [Level.lzero]) 2 []
   (nested_original_head_bindings nm_source [] nm_target (Instance.of_level_instance [Level.lzero]) 2)
   [(0,cd)] [nnc_result []] =
 Some [(0,tInd (mkInd nm_target 0) (Instance.of_level_instance [Level.lzero]) [])].
Proof. reflexivity. Qed.
Example nnc_copy_bodies_scoped :
 option_default (forallb (fun copy => forallb (closedn #|copy.(ncompiled_captures)|)
   copy.(ncompiled_constructors)))
   (nested_emit_planned_copies ngh_env nm_source nm_target nmd_rose [] (fun _ _ => false) _ nnc_plans) false = true.
Proof. reflexivity. Qed.
Definition nnc_protected_plans := generic_lexical_constructor ngh_env wfenv nm_source nm_target nmd_rose []
 (fun id index => Nat.eqb id 8 && Nat.eqb index 1) [] cp_context (mkInd nm_source 0) [] _
 ngl_constructor ngl_constructor_expansion ltac:(repeat constructor) eq_refl eq_refl [] 7
 ngl_constructor_numbered ngl_constructor_numbering nnc_originals eq_refl.
Example nnc_protected_child_reports_missing_parent_capture :
 option_map (map ncompiled_capture_supported)
 (nested_emit_planned_copies ngh_env nm_source nm_target nmd_rose []
   (fun id index => Nat.eqb id 8 && Nat.eqb index 1) _ nnc_protected_plans) = Some [false;true;true].
Proof. reflexivity. Qed.
End Compilation.
End NestedNumberedCompilationTests.
