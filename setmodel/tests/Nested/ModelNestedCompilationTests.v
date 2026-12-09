(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes.
Require MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification.
Require MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Require MetaRocq.SetModel.Nested.NestedConstructorRecords MetaRocq.SetModel.Nested.NestedCompiledConclusion.
Require MetaRocq.SetModel.Nested.NestedGenericHeadCapturesTests.
Require MetaRocq.SetModel.Nested.NestedMutualSyntaxTests.
Require MetaRocq.SetModel.Nested.NestedMutualDeclarationsTests.
Require MetaRocq.SetModel.Nested.NestedCapturePruningTests Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Require MetaRocq.SetModel.Nested.NestedConstructorRecords MetaRocq.SetModel.Nested.NestedFamilyArity.
Require MetaRocq.SetModel.Nested.NestedGenericCompilation MetaRocq.SetModel.Nested.NestedMutualDeclarations.

(* ---- run 212: merged from NestedSharedParametersTests.v ---- *)
Module NestedSharedParametersTests.
(** Metadata/reconstruction regressions; none assumes generated typing. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.Nested.NestedConstructorRecords MetaRocq.SetModel.Nested.NestedCompiledConclusion MetaRocq.SetModel.Nested.NestedGenericHeadCapturesTests MetaRocq.SetModel.Nested.NestedMutualSyntaxTests MetaRocq.SetModel.Nested.NestedMutualDeclarationsTests MetaRocq.SetModel.Nested.NestedCapturePruningTests.
Import MetaRocq.SetModel.Nested.NestedGenericHeadCapturesTests.NestedNumberedCompilationTests MetaRocq.SetModel.Nested.NestedGenericHeadCapturesTests.NestedGenericLexicalCapturesTests.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Set Default Goal Selector "!".
Definition ncr_stale_sort := tProd nm_name Sort.type0 Sort.type1 (tRel 0)
 (tInd (mkInd nm_target 0) [] [tRel 1]).
Example ncr_reannotation_is_explicit :
 option_map (fun c => (nrecord_body c).(cstr_type))
  (nested_record_constructor "box" [] Sort.type0 ncr_stale_sort) =
 Some (tProd nm_name Sort.type0 Sort.type0 (tRel 0) (tInd (mkInd nm_target 0) [] [tRel 1])).
Proof. reflexivity. Qed.
Example ncr_canonical_unchanged :
 nested_spine_canonical Sort.type0
  (tProd nm_name Sort.type0 Sort.type0 (tRel 0) (tInd (mkInd nm_target 0) [] [tRel 1])) =
  tProd nm_name Sort.type0 Sort.type0 (tRel 0) (tInd (mkInd nm_target 0) [] [tRel 1]).
Proof. eapply (nested_spine_canonical_agrees (mkInd nm_target 0) [] []); [constructor; exact (nrs_result _ _ [] [tRel 1])|]. split; [reflexivity|exact I]. Qed.
Example ncr_nonconstructor_rejected : nested_record_constructor "box" [] Sort.type0 (tSort Sort.type0) = None.
Proof. reflexivity. Qed.
Example ncr_mismatched_constructor_names_rejected : nested_record_constructors [] Sort.type0 [] [ncr_stale_sort] = None.
Proof. reflexivity. Qed.
Section Emission.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} (wfenv : wf ngh_env.1).
Definition ncr_copies := nested_emit_recorded_forest ngh_env nm_source nm_target nmd_rose []
 (fun _ _ => false) [ngl_constructor_numbered] (nnc_plans wfenv).
Example ncr_emitted_metadata :
 option_map (map (fun copy => (copy.(nrecords_id),copy.(nrecords_erased_prefix),
   map (fun c => ((nrecord_body c).(cstr_name),(nrecord_body c).(cstr_arity),
     c.(nrecord_family).(inductive_ind),(nrecord_body c).(cstr_indices))) copy.(nrecords_constructors)))) ncr_copies =
 Some [(7,1,[("box",2,9,[tRel 1])]);(8,1,[("box",2,10,[tRel 1])]);(9,1,[("box",2,11,[tRel 1])])].
Proof. reflexivity. Qed.
Example ncr_emitted_contexts : option_map (map nrecords_captures) ncr_copies = Some [[cp_type];[cp_type];[cp_type]].
Proof. reflexivity. Qed.
Example ncr_protected_support_failure_retained :
 option_map (map nrecords_capture_supported)
 (nested_emit_recorded_forest ngh_env nm_source nm_target nmd_rose []
  (fun copy i => Nat.eqb copy 8 && Nat.eqb i 1) [ngl_constructor_numbered] (nnc_protected_plans wfenv)) = Some [false;true;true].
Proof. reflexivity. Qed.
End Emission.

(* ---- run 211: merged from NestedSharedParametersTests.v ---- *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.Nested.NestedConstructorRecords MetaRocq.SetModel.Nested.NestedConstructorRecords.NestedSharedParameters MetaRocq.SetModel.Nested.NestedFamilyArity MetaRocq.SetModel.Nested.NestedGenericCompilation MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMutualDeclarationsTests MetaRocq.SetModel.Nested.NestedMutualSyntaxTests MetaRocq.SetModel.Nested.NestedCapturePruningTests.
Import MetaRocq.SetModel.Nested.NestedCapturePruningTests.NestedOriginalConstructorRecordsTests MetaRocq.SetModel.Nested.NestedCapturePruningTests.NestedMutualCheckingTests.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Set Default Goal Selector "!".

(** This is an actual predicative-universe obstruction, not merely a failed
    certificate tactic. The parameter-free form needs a larger result sort. *)
Module SharedParameterUniverse.
Inductive box (A : Set) : Set := make_box : A -> box A.
Fail Inductive indexed_box : Set -> Set := make_indexed_box : forall A : Set, A -> indexed_box A.
Inductive larger_indexed_box : Set -> Type := make_larger_box : forall A : Set, A -> larger_indexed_box A.
Fail Check (larger_indexed_box : Set -> Set).
Inductive phantom (R : Type) (A : Set) : Set := pack : A -> phantom R A.
Inductive captures_type : Type := capture : forall A : Set, phantom captures_type A -> captures_type.
Fail Inductive flattened_main : Type := main_node : forall A : Set, flattened_copy A -> flattened_main
with flattened_copy : Set -> Set := copy_node : forall A : Set, A -> flattened_copy A.
End SharedParameterUniverse.

Section Pipeline.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 (Σ : global_env_ext) (wfΣ : wf Σ).
Definition nsp_pipeline := generic_compile_block Σ nm_target nm_target nmd_parameter_block []
 (fun _ _ => false) wfΣ nor_scoped (nor_positive Σ).
Definition nsp_source_body := nested_declaration_body nm_target [] 1 [nmd_parameter] 0 nmd_parameter_view.
Definition nsp_assembled :=
 match generic_compiled_family_arities _ _ _ _ _ _ nsp_pipeline with
 | [(_,arity)] => Some (nested_shared_block Finite Monomorphic_ctx nmd_parameter_block.(ind_params)
     [nested_shared_family nmd_parameter_block.(ind_params) nsp_source_body arity
       (gcc_recorded_originals _ _ _ _ _ _ nsp_pipeline)])
 | _ => None
 end.
Example nsp_pipeline_restores_declaration : nsp_assembled = Some nmd_parameter_block.
Proof. reflexivity. Qed.
Example nsp_parameter_is_not_a_field :
 option_map (fun md => map (fun body => map (fun ctor => map decl_type ctor.(cstr_args)) body.(ind_ctors)) md.(ind_bodies))
   nsp_assembled = Some [[[tRel 0]]].
Proof. reflexivity. Qed.
Example nsp_full_constructor_unchanged :
 option_map (fun md => map (fun body => map cstr_type body.(ind_ctors)) md.(ind_bodies)) nsp_assembled =
 Some [[nmd_parameter_ctor.(cstr_type)]].
Proof. reflexivity. Qed.
Theorem nsp_pipeline_checked :
 match nsp_assembled with
 | Some md => on_inductive (lift_typing typing) Σ nm_target md
 | None => False
 end.
Proof. rw nsp_pipeline_restores_declaration. exact (nmc_parameter_checked Σ). Qed.
End Pipeline.

Import MetaRocq.SetModel.Nested.NestedGenericHeadCapturesTests MetaRocq.SetModel.Nested.NestedCapturePruningTests.
Section Copies.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} (wfenv : wf ngh_env.1).
Example nsp_copy_common_capture_metadata :
 option_map (map (fun copy => map (fun ctor =>
   let restored := nested_restore_constructor_parameters [cp_type] ctor.(nrecord_body) in
   (restored.(cstr_arity), restored.(cstr_indices))) copy.(nrecords_constructors))) (ncr_copies wfenv) =
 Some [[(1,[])];[(1,[])];[(1,[])]].
Proof. reflexivity. Qed.
End Copies.
End NestedSharedParametersTests.

(* ---- run 212: host file ModelNestedCompilationTests.v ---- *)
(** The closed rule can hide a positive auxiliary call, but also a negative
    occurrence. Refinement exposes only justified positive spines. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedPositivityExpansion NestedGenericExpansion
 NestedGenericPositivity NestedGenericActiveRefinement NestedExpansionNumbering NestedGenericMaterialReduction.
Set Default Goal Selector "!".
Definition active_test_name x : kername := (MPfile ["ActiveRefinement"],x).
Definition active_test_owner := active_test_name "Tree".
Definition active_test_marker := mkInd (active_test_name "ListCopy") 0.
Definition active_test_head := tInd active_test_marker [] [].
Definition active_test_heads : list nesting_head := [(active_test_marker,[])].
Definition active_test_binder : aname := {|binder_name := nAnon; binder_relevance := Relevant|}.
Definition active_test_positive := tProd active_test_binder Sort.type0 Sort.type0 (tRel 0) active_test_head.
Definition active_test_negative := tProd active_test_binder Sort.type0 Sort.type0 active_test_head (tRel 0).
Definition active_test_closed_constructor := nec_field active_test_binder Sort.type0 Sort.type0
 (nef_closed active_test_head) (nec_result []).
Example active_call_recovered : refine_active_closed active_test_heads active_test_head =
 nef_active active_test_marker [] [].
Proof. reflexivity. Qed.
Example positive_spine_recovered : refine_active_closed active_test_heads active_test_positive =
 nef_product active_test_binder Sort.type0 Sort.type0 (tRel 0) (nef_active active_test_marker [] []).
Proof. reflexivity. Qed.
Example negative_spine_not_promoted : refine_active_closed active_test_heads active_test_negative =
 nef_closed active_test_negative.
Proof. reflexivity. Qed.
Example no_new_copy : nested_constructor_copy_count
 (refine_active_constructor active_test_heads active_test_closed_constructor) = 0.
Proof. reflexivity. Qed.
Example recursive_link_recovered :
 match nested_number_constructor (refine_active_constructor active_test_heads active_test_closed_constructor)
   [((active_test_marker,[]),3)] 9 with
 | Some (numbered;_) => nested_numbered_constructor_references numbered
 | None => [] end = [((active_test_marker,[]),3)].
Proof. reflexivity. Qed.
Example unrefined_link_hidden :
 match nested_number_constructor active_test_closed_constructor [((active_test_marker,[]),3)] 9 with
 | Some (numbered;_) => nested_numbered_constructor_references numbered
 | None => [] end = [].
Proof. reflexivity. Qed.
Example lexical_nearest_binding :
 match nested_number_constructor (refine_active_constructor active_test_heads active_test_closed_constructor)
   [((active_test_marker,[]),7);((active_test_marker,[]),3)] 9 with
 | Some (numbered;_) => nested_numbered_constructor_references numbered
 | None => [] end = [((active_test_marker,[]),7)].
Proof. reflexivity. Qed.
Section Certificates.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (md : mutual_inductive_body).
Example original_closed_call : generic_field_expansion Σ active_test_owner md active_test_heads []
 active_test_head (nef_closed active_test_head).
Proof. apply gfe_closed. reflexivity. Qed.
Example refined_call_certified : generic_field_expansion Σ active_test_owner md active_test_heads []
 active_test_head (nef_active active_test_marker [] []).
Proof. exact (generic_refine_active_field _ _ _ _ _ _ _ _ original_closed_call). Qed.
Example negative_is_also_owner_closed : generic_field_expansion Σ active_test_owner md active_test_heads
 [vass active_test_binder Sort.type0 (tSort Sort.type0)] active_test_negative (nef_closed active_test_negative).
Proof. apply gfe_closed. reflexivity. Qed.
End Certificates.

(** A positive ancestor occurrence can be hidden below a retained container.
    Recovering only direct active calls and product spines cannot expose it. *)
Definition active_test_box := mkInd (active_test_name "Box") 0.
Definition active_test_nested := tInd active_test_box [] [active_test_head].
Example nested_active_stays_closed : refine_active_closed active_test_heads active_test_nested =
 nef_closed active_test_nested.
Proof. reflexivity. Qed.
Section NestedCertificate.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (md : mutual_inductive_body).
Example nested_active_owner_closed : generic_field_expansion Σ active_test_owner md active_test_heads []
 active_test_nested (nef_closed active_test_nested).
Proof. apply gfe_closed. reflexivity. Qed.
End NestedCertificate.

Definition active_test_rose := mkInd (active_test_name "Rose") 0.
Definition active_test_rose_node :=
 tProd active_test_binder Sort.type0 Sort.type0
   (tInd active_test_box [] [tInd active_test_rose [] [tRel 0]])
   (tInd active_test_rose [] [tRel 1]).
Definition active_test_rose_node_abstracted :=
 tProd active_test_binder Sort.type0 Sort.type0 active_test_nested active_test_head.
Section NestedSourceAbstraction.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext).
Example nested_rose_source_abstraction :
 abstract_nested_constructor Σ active_test_rose active_test_marker [] 1 [tRel 0]
   [vass active_test_binder (Sort.super Sort.type0) (tSort Sort.type0)]
   active_test_rose_node active_test_rose_node_abstracted.
Proof.
 apply anc_product.
 - apply anc_inductive; [discriminate|].
   constructor; [apply anc_recursive; repeat constructor; try (eexists; split; [apply up_reduct_red, pos_red_refl|apply up_of_refl])|constructor].
 - apply anc_recursive; repeat constructor; try (eexists; split; [apply up_reduct_red, pos_red_refl|apply up_of_refl]).
Qed.
End NestedSourceAbstraction.
Section NestedSourceExpansion.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (md : mutual_inductive_body).
Example nested_rose_abstracted_expansion :
 generic_container_expansion Σ active_test_owner md active_test_heads [] active_test_marker []
 active_test_rose_node_abstracted
 (nec_field active_test_binder Sort.type0 Sort.type0 (nef_closed active_test_nested) (nec_result [])).
Proof.
 apply gce_field; [apply gfe_closed; reflexivity|apply gce_result; constructor].
Qed.
End NestedSourceExpansion.

(* ---- run 211: merged from ModelNestedCompilationTests.v ---- *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelNestedJointPositivity NestedGenericHeadCapturesTests NestedRepeatedSpecializationTests
 NestedRepeatedCheckingTests.
Import MetaRocq.SetModel.Nested.ModelNestedJointPositivity.ModelNestedCatalogCompilation MetaRocq.SetModel.Nested.ModelNestedJointPositivity.NestedCatalogCompilation.
Import MetaRocq.SetModel.Nested.NestedGenericHeadCapturesTests.NestedEnvironmentCatalogTests.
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

(* ---- run 211: merged from ModelNestedCheckingTests.v ---- *)
(** End-to-end model of the generated rose/list mutual declaration. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetTheory ModelNestedMutualRealization
 NestedMutualSyntaxTests NestedMutualDeclarations NestedMutualDeclarationsTests
 NestedCapturePruningTests.
Import MetaRocq.SetModel.Nested.ModelNestedMutualRealization.ModelNestedChecking.
Import MetaRocq.SetModel.Nested.NestedCapturePruningTests.NestedMutualCheckingTests.

Module ModelNestedCheckingTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedChecking.ModelNestedChecking Z C.
Set Default Goal Selector "!".

Definition rose_environment univs retro rest :=
 mk_global_env univs ((nm_target, InductiveDecl nmd_rose) :: rest) retro.

Theorem rose_environment_model {cf : checker_flags} univs retro rest :
 let base := mk_global_env univs rest retro in
 wf base -> env_model base -> fresh_global nm_target rest ->
 wf (rose_environment univs retro rest) × env_model (rose_environment univs retro rest).
Proof.
 intros base wellformed model fresh.
 destruct (on_global_env_ext_empty_ext (lift_typing typing) base wellformed) as [_ universes_wf].
 apply (nested_declaration_model univs retro rest nm_source nm_target Monomorphic_ctx [] [nmd_tree_view] [nmd_list_view]);
 [exact wellformed|exact model|exact fresh|exact (unbox universes_wf)|constructor|
 constructor; constructor|constructor; constructor|apply nmc_rose_bodies|reflexivity|reflexivity].
Qed.

(** This covers constructors, cases and guarded recursive eliminators through
    the existing soundness theorem, without assuming output well-formedness. *)
Theorem rose_environment_sound {cf : checker_flags} univs retro rest φ :
 let base := mk_global_env univs rest retro in
 let extended := rose_environment univs retro rest in
 wf base -> env_model base -> fresh_global nm_target rest ->
 (forall Γ t T, (extended, φ) ⨾ Γ ⊢ t : T ->
   Pty (extended, φ) (genv_of extended.(declarations)) Γ t T) ×
 (forall Γ  t u A, (extended, φ) ⨾ Γ ⊢ t ≡ u : A ->
   Pcm (extended, φ) (genv_of extended.(declarations)) Γ  t u A).
Proof.
 intros base extended wellformed model fresh.
 destruct (rose_environment_model univs retro rest wellformed model fresh) as [checked interpreted].
 exact (sound_in extended φ extended interpreted checked eq_refl).
Qed.
End ModelNestedCheckingTests.

(* ---- run 211: merged from ModelNestedJointCompilationTests.v ---- *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedPositivityExpansion NestedGenericActiveRefinement NestedCapturePruning NestedExpansionNumbering NestedNumberedCompilation ModelNestedJointCompilation.
Import MetaRocq.SetModel.Nested.NestedCapturePruning.NestedHeadTranslation MetaRocq.SetModel.Nested.NestedCapturePruning.NestedHeadCaptureSupport.
Import MetaRocq.SetModel.Nested.ModelNestedJointCompilation.NestedActiveCompilation.
Set Default Goal Selector "!".
Definition active_emitted_name := active_test_name "Target".
Definition active_emitted_head := mkInd active_emitted_name 1.
Definition active_emission_bindings : nested_head_bindings :=
 [((active_test_marker,[]),{|nht_inductive:=active_emitted_head; nht_instance:=[]; nht_prefix:=[tRel 0]|})].
Definition active_emit f :=
 match nested_number_field f [((active_test_marker,[]),3)] 9 with
 | Some (numbered;_) => nested_compile_numbered_field active_emitted_name [] 1 [] active_emission_bindings numbered
 | None => None end.
Example refined_prefix_lifted : active_emit (refine_active_closed active_test_heads active_test_positive) =
 Some (tProd active_test_binder Sort.type0 Sort.type0 (tRel 0) (tInd active_emitted_head [] [tRel 1])).
Proof. reflexivity. Qed.
Example refined_emission_unchanged :
 active_emit (refine_active_closed active_test_heads active_test_positive) = active_emit (nef_closed active_test_positive).
Proof. reflexivity. Qed.
Example negative_emission_unchanged :
 active_emit (refine_active_closed active_test_heads active_test_negative) = active_emit (nef_closed active_test_negative).
Proof. reflexivity. Qed.
Example nested_active_emission :
 active_emit (refine_active_closed active_test_heads active_test_nested) =
 Some (tInd active_test_box [] [tInd active_emitted_head [] [tRel 0]]).
Proof. reflexivity. Qed.
Definition nested_active_bare_emit :=
 match nested_number_field (refine_active_closed active_test_heads active_test_nested)
   [((active_test_marker,[]),3)] 9 with
 | Some (numbered;_) => nested_compile_numbered_field active_emitted_name [] 1 []
   [((active_test_marker,[]),{|nht_inductive:=active_emitted_head; nht_instance:=[]; nht_prefix:=[]|})] numbered
 | None => None end.
Example nested_active_bare_emission : nested_active_bare_emit =
 Some (tInd active_test_box [] [tInd active_emitted_head [] []]).
Proof. reflexivity. Qed.

(* ---- run 211: merged from ModelNestedJointCompilationTests.v ---- *)
From Stdlib Require Import ssreflect Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetTheory ModelNestedJointCompilation ModelNestedJointPositivityTests NestedCapturePruning NestedNumberedCompilation NestedGenericActiveRefinement.
Import MetaRocq.SetModel.Nested.NestedCapturePruning.NestedHeadTranslation MetaRocq.SetModel.Nested.NestedCapturePruning.NestedHeadCaptureSupport.
Module ModelNestedJointCompilationTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedJointCompilation.ModelNestedJointCompilation Z C.
Module F := ModelNestedJointPositivityTests.ModelNestedJointPositivityTests Z C.
Import L.
Set Default Goal Selector "!".
Definition target_name := F.joint_test_name "Mutual".
Definition target_heads : list nesting_head := [(mkInd target_name 0,[]);(mkInd target_name 1,[])].
Definition bindings : nested_head_bindings :=
 [((F.first_head,[]), {| nht_inductive := mkInd target_name 0; nht_instance := []; nht_prefix := [tRel 0] |});
  ((F.second_head,[]), {| nht_inductive := mkInd target_name 1; nht_instance := []; nht_prefix := [tRel 0] |})].
Lemma bindings_valid : joint_compilation_bindings F.joint_test_prefix F.joint_test_prefix
 F.joint_test_heads target_heads 1 bindings.
Proof.
 apply joint_compilation_bindings_of_lookup.
 - intros name absent. exact absent.
 - intros ind u target found absent. discriminate absent.
 - intros ind u target found.
   unfold nested_head_lookup, bindings in found.
   destruct (eqb (ind,u) (F.first_head,[]));
     [|destruct (eqb (ind,u) (F.second_head,[]))]; inversion found; subst.
   all: cbn; constructor; [reflexivity|constructor].
 - intros ind u [first|[second|impossible]];
     [inversion first; subst|inversion second; subst|contradiction];
     cbn; [now left|now right; left].
Qed.
Lemma two_heads_compiled : joint_constructor F.joint_test_prefix target_heads 1
 (nested_compile_term bindings F.joint_test_source).
Proof.
 apply (joint_compiled_constructor F.joint_test_prefix F.joint_test_prefix
   F.joint_test_heads target_heads 1 bindings bindings_valid).
 reflexivity.
Qed.
Example captures_follow_binders : nested_compile_term bindings F.joint_test_source =
 tProd F.joint_test_na Sort.type0 Sort.type0 (tInd (mkInd target_name 0) [] [tRel 0;tRel 0])
 (tProd F.joint_test_na Sort.type0 Sort.type0
   (tProd F.joint_test_na Sort.type0 Sort.type0 (tRel 1)
     (tInd (mkInd target_name 1) [] [tRel 2;tRel 2]))
   (tInd (mkInd target_name 0) [] [tRel 2;tRel 2])).
Proof. reflexivity. Qed.
Definition source_let := tLetIn F.joint_test_na Sort.type0 (tRel 0) (tSort Sort.type0)
 (tProd F.joint_test_na Sort.type0 Sort.type0 (tInd F.first_head [] [tRel 0])
    (tInd F.second_head [] [tRel 1])) (tSort Sort.type0).
Lemma constructor_let_compiled : joint_constructor F.joint_test_prefix target_heads 1
 (nested_compile_term bindings source_let).
Proof.
 apply (joint_compiled_constructor F.joint_test_prefix F.joint_test_prefix
   F.joint_test_heads target_heads 1 bindings bindings_valid).
 reflexivity.
Qed.
Theorem compiled_observations_grow g g' :
 genv_agree F.joint_test_prefix g g' ->
 (forall ind u, In (ind,u) target_heads -> forall v args,
   g.(g_ind) ind u v args ⊂ g'.(g_ind) ind u v args) ->
 forall v E result x,
 joint_observed_values g v E (map (nested_compile_term bindings) [F.joint_test_source;source_let]) result x ->
 joint_observed_values g' v E (map (nested_compile_term bindings) [F.joint_test_source;source_let]) result x.
Proof.
 intros agree grows. eapply joint_compiled_values_mono;
 [exact bindings_valid|reflexivity|exact agree|exact grows].
Qed.
Definition bad_bindings : nested_head_bindings :=
 [((F.first_head,[]), {| nht_inductive := mkInd target_name 0; nht_instance := [];
     nht_prefix := [tInd (mkInd target_name 1) [] []] |})].
Lemma active_capture_excluded :
 joint_compilation_bindings F.joint_test_prefix F.joint_test_prefix
 F.joint_test_heads target_heads 1 bad_bindings -> False.
Proof.
 intro valid.
 pose proof (jcb_captures _ _ _ _ _ _ valid 0 F.first_head [] _ eq_refl) as captured.
 inversion captured; subst. discriminate.
Qed.
(** This is a missing source shape, not just an incomplete boolean check.
    Even allowing the Box name as retained data cannot certify Box(active). *)
Definition nested_prefix name := negb (name == active_emitted_name).
Lemma nested_active_has_no_joint_certificate k args :
 joint_positive nested_prefix [(active_emitted_head,[])] k
   (tInd active_test_box [] [tInd active_emitted_head [] args]) -> False.
Proof.
 intro positive. inversion positive; subst.
 - discriminate.
 - cbn in *. intuition discriminate.
Qed.
Lemma refined_nested_not_joint : forall emitted,
 active_emit (refine_active_closed active_test_heads active_test_nested) = Some emitted ->
 joint_positive nested_prefix [(active_emitted_head,[])] 1 emitted -> False.
Proof.
 intros emitted computed. rw nested_active_emission in computed.
 inversion computed; subst. apply nested_active_has_no_joint_certificate.
Qed.
Lemma bare_nested_not_joint : forall emitted,
 nested_active_bare_emit = Some emitted ->
 joint_positive nested_prefix [(active_emitted_head,[])] 0 emitted -> False.
Proof.
 intros emitted computed. rw nested_active_bare_emission in computed.
 inversion computed; subst. apply nested_active_has_no_joint_certificate.
Qed.
End ModelNestedJointCompilationTests.

(* ---- run 211: merged from ModelNestedMarkerTests.v ---- *)
(** The source family number and the full actual-argument list remain visible
    in the observation, so dropping a changing suffix cannot pass these tests. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedTypedReduction NestedMutualSyntaxTests.
Import MetaRocq.SetModel.Nested.ModelNestedTypedReduction.ModelNestedMarker.
From Stdlib Require Import ssreflect.
Module ModelNestedMarkerTests (Import Z : IZFU).
Module NC := NoChoice Z.
Include ModelNestedMarker.ModelNestedMarker Z NC.
Import L.
Set Default Goal Selector "!".
Definition nmk_owner := mkInd nm_source 2.
Definition nmk_marker := mkInd nm_target 0.
Definition nmk_g : genv :=
 {| g_const := fun _ _ _ => ∅;
    g_ind := fun ind _ _ args => ⟨tag ind.(inductive_ind);enc args⟩;
    g_ctor := fun _ _ _ _ _ => ∅; g_branch := fun _ _ _ _ _ _ => [] |}.
Definition nmk_fixed := [tRel 1].
Definition nmk_reducible := tLetIn nm_name Sort.type0 (tRel 1) (tSort Sort.type0) (tRel 0) (tSort Sort.type0).
Example nmk_reduced_prefix v A B :
 interp nmk_g v (scons B (scons A (fun _ => ∅)))
   (tInd nmk_owner [] [nmk_reducible;tRel 0]) ≡
 interp (nested_marker_env nmk_g nmk_marker nmk_owner [] nmk_fixed (scons B (scons A (fun _ => ∅))))
   v (scons B (scons A (fun _ => ∅))) (tInd nmk_marker [] [tRel 0]).
Proof. apply (nested_marker_recursive_semantics _ _ _ _ _ _ _ 1); reflexivity. Qed.
Example nmk_keeps_residual v A B :
 interp (nested_marker_env nmk_g nmk_marker nmk_owner [] nmk_fixed (scons B (scons A (fun _ => ∅))))
   v (scons B (scons A (fun _ => ∅))) (tInd nmk_marker [] [tRel 0]) ≡ ⟨tag 2;enc [A;B]⟩.
Proof. reflexivity. Qed.
Example nmk_changed_residual v A B C :
 interp (nested_marker_env nmk_g nmk_marker nmk_owner [] nmk_fixed (scons B (scons A (fun _ => ∅))))
   v (scons C (fun _ => ∅)) (tInd nmk_marker [] [tRel 0]) ≡ ⟨tag 2;enc [A;C]⟩.
Proof. reflexivity. Qed.
Example nmk_matches_instance v A B :
 interp (nested_marker_env nmk_g nmk_marker nmk_owner [] nmk_fixed (scons B (scons A (fun _ => ∅))))
   v (scons B (scons A (fun _ => ∅)))
   (tInd nmk_marker (Instance.of_level_instance [Level.lzero]) [tRel 0]) ≡ ⟨tag 0;enc [B]⟩.
Proof. reflexivity. Qed.
Example nmk_matches_family v A B :
 interp (nested_marker_env nmk_g nmk_marker nmk_owner [] nmk_fixed (scons B (scons A (fun _ => ∅))))
   v (scons B (scons A (fun _ => ∅))) (tInd (mkInd nm_target 1) [] [tRel 0]) ≡ ⟨tag 1;enc [B]⟩.
Proof. reflexivity. Qed.
Example nmk_under_binder g v E local x t :
 interp (nested_marker_env g nmk_marker nmk_owner [] (map (lift0 1) nmk_fixed) (scons x E)) v local t ≡
 interp (nested_marker_env g nmk_marker nmk_owner [] nmk_fixed E) v local t.
Proof. apply nested_marker_under_binders_interpretation. intro i. reflexivity. Qed.
Example nmk_binder_keeps_capture v A B x :
 interp (nested_marker_env nmk_g nmk_marker nmk_owner [] (map (lift0 1) nmk_fixed)
   (scons x (scons B (scons A (fun _ => ∅)))))
   v (scons x (scons B (scons A (fun _ => ∅)))) (tInd nmk_marker [] [tRel 1]) ≡ ⟨tag 2;enc [A;B]⟩.
Proof. reflexivity. Qed.
End ModelNestedMarkerTests.

(* ---- run 211: merged from ModelNestedInstantiationTests.v ---- *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedTypedReduction NestedGenericHeadCapturesTests
 NestedMutualSyntaxTests NestedMutualDeclarations NestedMutualDeclarationsTests.
Import MetaRocq.SetModel.Nested.ModelNestedTypedReduction.ModelNestedInstantiation.
Import MetaRocq.SetModel.Nested.NestedGenericHeadCapturesTests.ModelNestedAbstractionTests.
Module ModelNestedInstantiationTests (Import Z : IZFU).
Module NC := NoChoice Z.
Include ModelNestedInstantiation.ModelNestedInstantiation Z NC.
Import L.
Set Default Goal Selector "!".
Section Checked.
Context {cf : checker_flags} (wfenv : wf ngh_env.1) (modeled : env_model ngh_env.1)
 (injectivity : DeepTypeCtorInjStatement ngh_env) (heads : DeclarativeNeutralInjectivity ngh_env)
 {normalization : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn ngh_env}.
Example nmi_checked_box v E : satisfies v (global_ext_constraints ngh_env) ->
 sat_ctx (genv_of ngh_env.1.(declarations)) v
   (subst_env (genv_of ngh_env.1.(declarations)) v [tRel 0] 0 E)
   [nested_binder_decl nmd_parameter]@[[]] ->
 interp (genv_of ngh_env.1.(declarations)) v E (nested_constructor_instance [] [tRel 0] nab_source) ≡
 interp (nested_marker_env (genv_of ngh_env.1.(declarations)) ngh_self (mkInd nm_target 0) [] [tRel 0]
   (subst_env (genv_of ngh_env.1.(declarations)) v [tRel 0] 0 E)) v E
   (nested_constructor_instance [] [tRel 0] ngh_abstracted).
Proof.
 destruct (nab_source_typed wfenv) as [T typed].
 apply (nested_declared_abstraction_instantiated (Σ:=ngh_env) wfenv injectivity heads _
   (sound_in ngh_env.1 ngh_env.2 ngh_env.1 modeled wfenv eq_refl).2
   nm_target (InductiveDecl nmd_parameter_block) (mkInd nm_target 0) ngh_self [] 1
   [tRel 0] [nested_binder_decl nmd_parameter] nab_source ngh_abstracted T [] [tRel 0]).
 - reflexivity.
 - constructor.
 - repeat constructor; discriminate.
 - exact nab_abstract.
 - exact typed.
 - repeat constructor.
Qed.
End Checked.
End ModelNestedInstantiationTests.

(* ---- run 211: merged from ModelSharedParametersTests.v ---- *)
(** A computed compiler output enters the model after shared-parameter
    restoration. No checking certificate for an arbitrary candidate is assumed. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetTheory ModelBlocks SupportedSpec SupportedDec NestedMutualSyntaxTests NestedMutualDeclarationsTests.
Import ModelNestedCompilationTests.NestedSharedParametersTests.
Module ModelSharedParametersTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelBlocks.ModelBlocks Z C.
Set Default Goal Selector "!".
Theorem shared_parameter_compiler_model {cf : checker_flags} univs rest retro
 (wellformed : wf (mk_global_env univs rest retro)) generated :
 nsp_assembled (mk_global_env univs rest retro,Monomorphic_ctx) wellformed = Some generated ->
 env_model (mk_global_env univs rest retro) -> fresh_global nm_target rest ->
 wf (mk_global_env univs ((nm_target,InductiveDecl generated)::rest) retro) ×
 env_model (mk_global_env univs ((nm_target,InductiveDecl generated)::rest) retro).
Proof.
 intros compiled modeled fresh.
 pose proof (nsp_pipeline_checked (mk_global_env univs rest retro,Monomorphic_ctx) wellformed) as checked.
 rewrite compiled in checked.
 rewrite nsp_pipeline_restores_declaration in compiled. inversion compiled; subst generated.
 pose proof (on_global_env_ext_empty_ext (lift_typing typing) _ wellformed).2 as universe_valid.
 assert (supported : supported_decl nm_target nmd_parameter_block).
 { apply supported_declb_spec. reflexivity. }
 assert (plain : plain_decl nm_target nmd_parameter_block).
 { apply plain_declb_spec. reflexivity. }
 split.
 - destruct wellformed as [universes declarations]. split; [exact universes|].
   constructor; [exact declarations|]. constructor; [exact fresh|exact (unbox universe_valid)|exact checked].
 - apply (env_model_cons univs retro nm_target (InductiveDecl nmd_parameter_block) rest
     (mk_global_env univs rest retro) wellformed eq_refl fresh modeled).
   split; [exact supported|].
   exact (block_ok_of univs retro nm_target nmd_parameter_block rest wellformed fresh modeled
     (unbox universe_valid) checked supported plain).
Qed.
Theorem shared_parameter_compiler_sound {cf : checker_flags} univs rest retro φ
 (wellformed : wf (mk_global_env univs rest retro)) generated :
 nsp_assembled (mk_global_env univs rest retro,Monomorphic_ctx) wellformed = Some generated ->
 env_model (mk_global_env univs rest retro) -> fresh_global nm_target rest ->
 let extended := mk_global_env univs ((nm_target,InductiveDecl generated)::rest) retro in
 (forall Γ t T, (extended,φ) ⨾ Γ ⊢ t : T -> Pty (extended,φ) (genv_of extended.(declarations)) Γ t T) ×
 (forall Γ  t u A, (extended,φ) ⨾ Γ ⊢ t ≡ u : A ->
   Pcm (extended,φ) (genv_of extended.(declarations)) Γ  t u A).
Proof.
 intros compiled modeled fresh extended.
 destruct (shared_parameter_compiler_model _ _ _ wellformed _ compiled modeled fresh) as [checked interpreted].
 exact (sound_in extended φ extended interpreted checked eq_refl).
Qed.
End ModelSharedParametersTests.

(* ---- run 211: merged from ModelNestedConstructorErasureTests.v ---- *)
(** A parameterized box supplies a nonempty erased prefix. The signature test
    discharges every bound and injectivity obligation; no PCUIC translation
    typing or global source-model correspondence is assumed by these tests. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedConstructorErasure
 NestedMutualDeclarations NestedMutualDeclarationsTests NestedMutualSyntaxTests.
From Stdlib Require Import ssreflect.
Module ModelNestedConstructorErasureTests (Import Z : IZFU).
Include ModelNestedConstructorErasure.ModelNestedConstructorErasure Z.
Import W L.
Set Default Goal Selector "!".
Definition nce_box_body := nested_declaration_body nm_target [] 1 [nmd_parameter] 0 nmd_parameter_view.
Example nce_box_source_constructor (A x : ZFSet) (v : valuation) :
 erased_constructor_value 1 0 [A;x] ≡
 ctor_sem nmd_parameter_block nce_box_body 0 [] v [A;x].
Proof.
 exact (erased_constructor_sem nmd_parameter_block nce_box_body 0 [] v [A] [A] [x] eq_refl eq_refl).
Qed.
Example nce_box_branch_values A x :
 ([A] ++ branch_bs nce_box_body 1 (erased_constructor_value 1 0 [A;x])) ≡ [A;x].
Proof. exact (erased_branch_values nce_box_body 0 [A] [x] eq_refl). Qed.
Example nce_box_branch_restores_captured_type g v env A x :
 interp g v (tenv g v [nested_binder_decl nmd_parameter; vass nm_name Sort.type0 (tRel 0)] env
   ([A] ++ branch_bs nce_box_body 1 (erased_constructor_value 1 0 [A;x]))) (tRel 1) ≡ A.
Proof.
 exact (erased_branch_interpretation g v [nested_binder_decl nmd_parameter]
   [vass nm_name Sort.type0 (tRel 0)] env nce_box_body 0 [A] [x] (tRel 1) eq_refl eq_refl).
Qed.
Example nce_box_branch_restores_field g v env A x :
 interp g v (tenv g v [nested_binder_decl nmd_parameter; vass nm_name Sort.type0 (tRel 0)] env
   ([A] ++ branch_bs nce_box_body 1 (erased_constructor_value 1 0 [A;x]))) (tRel 0) ≡ x.
Proof.
 exact (erased_branch_interpretation g v [nested_binder_decl nmd_parameter]
   [vass nm_name Sort.type0 (tRel 0)] env nce_box_body 0 [A] [x] (tRel 0) eq_refl eq_refl).
Qed.
Example nce_capture_cannot_be_ignored_by_standard_encoding A :
 ctor_val nce_box_body 0 [A] ≡ ctor_val nce_box_body 0 [] -> FalseS.
Proof. exact (retained_capture_changes_value 0 A). Qed.
Example nce_same_family_recovers_capture A B x y :
 captured_family_index [A] ∅ ≡ captured_family_index [B] ∅ ->
 erased_constructor_value 1 0 [A;x] ≡ erased_constructor_value 1 0 [B;y] -> [A;x] ≡ [B;y].
Proof.
 intros family values. exact (sndS (erased_constructor_recovers [A] [B] ∅ ∅ 0 0 [x] [y]
   (eqS_refl _) (eqS_refl _) family values)).
Qed.

Theorem nce_erased_box_set_model n A : A ∈ 𝕍 n ->
 exS ZFSet (fun B => B ∈ 𝕍 n ∧ forall x, x ∈ A -> ⟨tag 0; enc [x]⟩ ∈ B).
Proof.
 intro smallA.
 assert (kind_small : forall c, c ∈ setSingl A -> c ∈ 𝕍 n).
 { intros c hc. apply inSetSingl in hc. exact (transpS (fun c => c ∈ 𝕍 n) (sym hc) smallA). }
 pose proof (erased_specialized_signature_set_model
   (setSingl A) (fun _ => true) (fun c => captured_family_index [c] ∅) (fun c => c)
   (fun _ => 0) (fun _ _ _ => ∅) (fun _ _ _ _ => false) (fun _ _ _ _ => ∅)
   (fun _ => 0) (fun c _ => [c]) (fun _ _ => ∅) (fun _ nr _ => [nr])
   (fun _ => 1) (fun _ _ => 1) n
   ltac:(apply setSingl_sorting, smallA)
   kind_small
   ltac:(intros c p nr hc hp; cbn in hp; lia)
   ltac:(intros; reflexivity)
   ltac:(intros; reflexivity)
   ltac:(intros; reflexivity)
   ltac:(intros; reflexivity)
   ltac:(intros c nr h hc hnr hh; split; [exact (ZFuniv_trans n nr c hnr (kind_small c hc))|exact ttS])
   ltac:(intros c c' nr nr' h h' hc hc' family hnr hnr' hh hh' same;
     pose proof (sndS (pair_inj _ _ _ _ same)) as encoded;
     pose proof (enc_inj [c;nr] [c';nr'] eq_refl encoded) as values;
     split; [exact (fequal (fun xs => nth 0 xs ∅) values)|];
     split; [exact (fequal (fun xs => nth 1 xs ∅) values)|];
     intros p d impossible; cbn in impossible; lia)) as model.
 destruct model as [Main [Container [main_small [copy_small [main [container closure]]]]]].
 exists (Container (captured_family_index [A] ∅)). split; [apply copy_small|].
 intros x hx. assert (self : A ∈ setSingl A) by (apply inSetSingl; reflexivity).
 exact (closure A x (fun _ _ => ∅) self hx
   ltac:(intros p d impossible; cbn in impossible; lia)).
Qed.
Example nce_shared_parameter_erasure A B C x :
 erased_constructor_value 1 0 [C;x] ≡ erased_constructor_value 3 0 [A;B;C;x].
Proof. exact (erased_constructor_shared_parameters 2 3 0 [A;B;C;x] ltac:(lia)). Qed.
End ModelNestedConstructorErasureTests.

(* ---- run 211: merged from ModelNestedMutualGuardRepairTests.v ---- *)
(** The same constructor encoding lost by the old guarded interpretation is
    inhabited by the paper's mutual-first realization. The old counterexample
    is retained; this theorem compares two different interpretations. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelNestedMutualBoxTests
 ModelNestedUniverseGuardTests NestedMutualBoxTests NestedMutualSyntaxTests
 NestedMutualDeclarationsTests.
Module ModelNestedMutualGuardRepairTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedMutualBoxTests.ModelNestedMutualBoxTests Z C.
Module Old := ModelNestedUniverseGuardTests.ModelNestedUniverseGuardTests Z C.
Import L.
Set Default Goal Selector "!".
Section Repair.
Context {cf : checker_flags} (Σ : global_env) (wellformed : wf Σ) (modeled : env_model Σ)
 (declared : declared_minductive Σ nmb_target nmb_block) (v : valuation)
 (valid : satisfies v (global_ext_constraints (Σ,Monomorphic_ctx))).
Theorem repaired_ground_node : Old.guard_inhabited_node ∈ completed_tree Σ v.
Proof.
 pose proof (realized_node_wrap_leaf Σ wellformed modeled declared v valid (genv_of [])) as member.
 assert (same : realized_node Σ v ⟨tag 0;enc [realized_leaf Σ v]⟩ ≡ Old.guard_inhabited_node).
 { refine (trans (realized_node_code Σ modeled declared v _) _).
   exact (fequal (fun a => ⟨tag 1;enc [⟨tag 0;enc [a]⟩]⟩) (realized_leaf_code Σ modeled declared v)). }
 exact (transpS (fun x => x ∈ completed_tree Σ v) same member).
Qed.
Theorem repaired_and_old_differ
 (membership_em : forall x A : ZFSet, x ∈ A ∨ (x ∈ A -> FalseS)) :
 Old.guard_inhabited_node ∈ completed_tree Σ v ∧
 (Old.guard_inhabited_node ∈ Old.ind_of
   (Old.genv_of [(nm_target,InductiveDecl nmd_parameter_block)]) nm_source guard_tree_block
   (mkInd nm_source 0) [] v [] -> FalseS).
Proof.
 split; [exact repaired_ground_node|].
 exact (Old.actual_nested_global_loses_inhabited_node membership_em v).
Qed.
End Repair.
End ModelNestedMutualGuardRepairTests.
