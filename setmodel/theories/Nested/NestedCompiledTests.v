(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICPositivityReduction.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedCompiledArity NestedNumberedCompilation NestedGenericHeadCapturesTests NestedMutualSyntaxTests NestedMutualDeclarationsTests NestedGenericPositivity.
Import MetaRocq.SetModel.Nested.NestedGenericHeadCapturesTests.NestedNumberedCompilationTests MetaRocq.SetModel.Nested.NestedGenericHeadCapturesTests.NestedUniformInstantiationTests MetaRocq.SetModel.Nested.NestedGenericHeadCapturesTests.NestedGenericCopyCapturesTests.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

Example nca_function_field_counts_once :
 nested_telescope_arity
  (tProd nm_name Sort.type0 Sort.type0
    (tProd nm_name Sort.type0 Sort.type0 (tSort Sort.type0) (tRel 0))
    (tInd (mkInd nm_target 0) [] [])) = 1.
Proof. reflexivity. Qed.
Example nca_zeta_preserves_field_count (Σ : global_env_ext) :
 nested_telescope_arity
   (subst [tSort Sort.type0] 0 (tProd nm_name Sort.type0 Sort.type0 (tRel 0) (tInd (mkInd nm_target 0) [] []))) =
 nested_telescope_arity
   (tLetIn nm_name Sort.type1 (tSort Sort.type0) (tSort Sort.type1)
     (tProd nm_name Sort.type0 Sort.type0 (tRel 0) (tInd (mkInd nm_target 0) [] [])) (tSort Sort.type0)).
Proof.
 eapply (nested_arity_step Σ [] (mkInd nm_target 0)); [repeat constructor|constructor].
Qed.
Example nca_residual_parameter_counts_once (body : one_inductive_body) :
 nested_telescope_arity (nested_generic_constructor_instance [] 1 nui_actual ngc_container body nui_source) = 1.
Proof.
 apply (nested_generic_instance_arity (mkInd nm_target 0)); [cbn; lia|reflexivity|constructor].
Qed.
Example nca_fully_uniform_has_no_parameter_fields (body : one_inductive_body) :
 nested_telescope_arity (nested_generic_constructor_instance [] 2 nui_actual ngc_container body nui_source) = 0.
Proof.
 apply (nested_generic_instance_arity (mkInd nm_target 0)); [cbn; lia|reflexivity|constructor].
Qed.
Section Emitted.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} (wfenv : wf ngh_env.1).
Example nca_materialized_body_arities :
 option_map (map (fun copy => map nested_telescope_arity copy.(ncompiled_constructors)))
   (nested_emit_planned_copies ngh_env nm_source nm_target nmd_rose [] (fun _ _ => false) _ (nnc_plans wfenv)) =
 Some [[1];[1];[1]].
Proof. reflexivity. Qed.
Example nca_capture_wrapped_arities :
 option_map (map (fun copy => map
   (fun t => nested_telescope_arity (it_mkProd_or_LetIn copy.(ncompiled_captures) Sort.type0 t))
   copy.(ncompiled_constructors)))
   (nested_emit_planned_copies ngh_env nm_source nm_target nmd_rose [] (fun _ _ => false) _ (nnc_plans wfenv)) =
 Some [[2];[2];[2]].
Proof. reflexivity. Qed.
End Emitted.

(* ---- run 211: merged from NestedCompiledConclusionTests.v ---- *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedCompiledConclusion NestedNumberedCompilation
 NestedGenericHeadCapturesTests NestedMutualSyntaxTests
 NestedMutualDeclarationsTests NestedCapturePruningTests.
Import MetaRocq.SetModel.Nested.NestedGenericHeadCapturesTests.NestedNumberedCompilationTests.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Definition ncc_result_family := mkInd nm_target 7.
Example ncc_uniform_under_two_binders :
 nested_result_spine ncc_result_family [] [tRel 2;tRel 0]
  (tProd nm_name Sort.type0 Sort.type0 (tSort Sort.type0)
   (tProd nm_name Sort.type0 Sort.type0 (tRel 0)
    (tInd ncc_result_family [] [tRel 4;tRel 2;tRel 1]))).
Proof. constructor. constructor. exact (nrs_result _ _ _ [tRel 1]). Qed.
Example ncc_stale_capture_is_not_uniform :
 nested_result_spine ncc_result_family [] [tRel 0]
   (tProd nm_name Sort.type0 Sort.type0 (tSort Sort.type0)
      (tInd ncc_result_family [] [tRel 0])) -> False.
Proof. intro bad. inversion bad; subst. match goal with H : nested_result_spine _ _ _ (tInd _ _ _) |- _ => inversion H end. Qed.
Example ncc_different_family_is_rejected :
 nested_result_spine ncc_result_family [] [] (tInd (mkInd nm_target 8) [] []) -> False.
Proof. intro bad. inversion bad. Qed.

Section Emission.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} (wfenv : wf ngh_env.1).
Example ncc_emitted_copy_returns :
 option_map (map (fun copy => map nested_spine_conclusion copy.(ncompiled_constructors)))
  (nested_emit_planned_copies ngh_env nm_source nm_target nmd_rose [] (fun _ _ => false) _ (nnc_plans wfenv)) =
 Some [[tInd (mkInd nm_target 9) [] [tRel 1]];
       [tInd (mkInd nm_target 10) [] [tRel 1]];
       [tInd (mkInd nm_target 11) [] [tRel 1]]].
Proof. reflexivity. Qed.
Example ncc_emitted_captures_in_declaration_order :
 option_map (map (fun copy => map (fun t =>
   to_extended_list_k copy.(ncompiled_captures) (NestedCompiledArity.nested_telescope_arity t))
   copy.(ncompiled_constructors)))
  (nested_emit_planned_copies ngh_env nm_source nm_target nmd_rose [] (fun _ _ => false) _ (nnc_plans wfenv)) =
 Some [[[tRel 1]];[[tRel 1]];[[tRel 1]]].
Proof. reflexivity. Qed.
End Emission.

(* ---- run 211: merged from NestedFamilyArityTests.v ---- *)
(** Dependent residual parameters and indices, including a parameter let.
    These computations check arity construction, not generated typing. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICUnivSubst PCUICSubslet.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedFamilyArity NestedGenericHeadCapturesTests NestedCapturePruningTests NestedMutualSyntaxTests NestedMutualDeclarationsTests NestedExpansionNumbering NestedMutualDeclarations NestedGenericCompilation NestedGenericCopyCaptures NestedGenericHeadCaptures.
Import MetaRocq.SetModel.Nested.NestedGenericHeadCapturesTests.NestedUniformInstantiationTests MetaRocq.SetModel.Nested.NestedGenericHeadCapturesTests.NestedGenericCopyCapturesTests MetaRocq.SetModel.Nested.NestedCapturePruningTests.NestedMutualTypingTests MetaRocq.SetModel.Nested.NestedGenericHeadCapturesTests.NestedGenericLexicalCapturesTests MetaRocq.SetModel.Nested.NestedGenericHeadCapturesTests.NestedNumberedCompilationTests MetaRocq.SetModel.Nested.NestedCapturePruningTests.NestedOriginalConstructorRecordsTests.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Definition nfa_indices := [vass nm_name Sort.type0 (tRel 1)].
Definition nfa_body_with_parameters parameters :=
 {| ind_name := "indexed"; ind_indices := nfa_indices; ind_sort := Sort.type0;
    ind_type := it_mkProd_or_LetIn (nfa_indices ++ parameters)
      (Sort.super Sort.type0) (tSort Sort.type0);
    ind_type_sort := it_sort_of_prod (nfa_indices ++ parameters) (Sort.super Sort.type0);
    ind_kelim := Some IntoAny; ind_ctors := []; ind_projs := []; ind_relevance := Relevant |}.
Definition nfa_body := nfa_body_with_parameters nui_parameters.
Definition nfa_args := [tRel 1;tRel 0;tRel 0].
Example nfa_residual_dependencies :
 map decl_type (nested_family_generic_context [] 1 nfa_args ngc_container nfa_body) = [tRel 2;tRel 1].
Proof. reflexivity. Qed.
Example nfa_compressed_dependencies :
 map decl_type (nested_family_capture_context [false;true;false] cp_context []
   (nested_family_generic_context [] 1 nfa_args ngc_container nfa_body)) =
 [tRel 1;tRel 0;tSort Sort.type0].
Proof. reflexivity. Qed.
Example nfa_supplied_suffix_irrelevant :
 nested_family_generic_context [] 1 nfa_args ngc_container nfa_body =
 nested_family_generic_context [] 1 [tRel 1;tSort Sort.type0;tSort Sort.type0] ngc_container nfa_body.
Proof. reflexivity. Qed.
Example nfa_complete_prefix :
 map decl_type (nested_family_generic_context [] 2 nfa_args ngc_container nfa_body) = [tRel 1].
Proof. reflexivity. Qed.
Definition nfa_let_parameters :=
 [vass nm_name Sort.type0 (tRel 0); vdef nm_name Sort.type1 (tRel 0) (tSort Sort.type0);
  vass nm_name Sort.type1 (tSort Sort.type0)].
Definition nfa_let_container :=
 {| ind_finite := Finite; ind_npars := 2; ind_npars_rec := 2; ind_params := nfa_let_parameters;
    ind_bodies := [nfa_body]; ind_universes := Monomorphic_ctx; ind_variance := None |}.
Example nfa_parameter_let_expanded :
 map decl_type (nested_family_generic_context [] 1 nfa_args nfa_let_container nfa_body) = [tRel 2;tRel 1].
Proof. reflexivity. Qed.
Example nfa_residual_instantiation :
 subst_context [tRel 0] 0 (nested_family_residual_indices [] 1 nfa_args ngc_container nfa_body) =
 subst_context [tRel 0;tRel 1] 0 (expand_lets_ctx nui_parameters nfa_indices)@[[]].
Proof. exact (nested_family_indices_complete [] 1 nfa_args ngc_container nfa_body). Qed.
Example nfa_candidate_argument_count :
 context_assumptions (nested_family_capture_context [false;true;false] cp_context []
   (nested_family_generic_context [] 1 nfa_args ngc_container nfa_body)) = 3.
Proof. reflexivity. Qed.
Section CheckedOrigin.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 (wellformed : wf ngh_env.1).
Example nfa_origin_call_count :
 context_assumptions (nfamily_indices
   (generic_copy_family_arity ngh_env nm_source nmd_rose ngh_copy ngh_origin [false;true;false] ngh_external)) =
 #|(nested_capture_arguments [false;true;false] ++ skipn 1 ngh_copy.(nncopy_arguments))|.
Proof.
 apply (generic_copy_family_call_count ngh_env wellformed nm_source nmd_rose ngh_copy ngh_origin).
 reflexivity.
Qed.
End CheckedOrigin.

Section Pipeline.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 (Σ : global_env_ext) (wfΣ : wf Σ).
Example nfa_box_pipeline_arity :
 map (fun family => (family.1,context_assumptions family.2.(nfamily_indices)))
   (generic_compiled_family_arities _ _ _ _ _ _ (nor_pipeline Σ wfΣ)) = [(0,1)].
Proof. reflexivity. Qed.
Example nfa_rose_pipeline_arities :
 map (fun family => (family.1,context_assumptions family.2.(nfamily_indices)))
   (generic_compiled_family_arities _ _ _ _ _ _ (nor_rose_pipeline Σ wfΣ)) = [(0,0);(1,0)].
Proof. reflexivity. Qed.
End Pipeline.
Section Copies.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 (wfenv : wf ngh_env.1).
Example nfa_parent_child_sibling_arities :
 map (fun family => (family.1,context_assumptions family.2.(nfamily_indices)))
   (nested_planned_family_arities ngh_env nm_source nm_target nmd_rose [] (fun _ _ => false) _ (ngl_constructor_plans wfenv)) =
 [(9,1);(10,1);(11,1)].
Proof. reflexivity. Qed.
End Copies.

Definition nfa_typed_body := nfa_body_with_parameters nmt_original_parameters.
Definition nfa_typed_container :=
 {| ind_finite := Finite; ind_npars := 2; ind_npars_rec := 2; ind_params := nmt_original_parameters;
    ind_bodies := [nfa_typed_body]; ind_universes := Monomorphic_ctx; ind_variance := None |}.
Section PartialTyping.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 (Σ : global_env_ext) (wfΣ : wf Σ).
Example nfa_partial_context_typed :
 wf_local Σ ([nested_binder_decl nmt_capture] ,,,
   nested_family_generic_context [] 1 [tRel 0;tRel 0] nfa_typed_container nfa_typed_body).
Proof.
 assert (zero : subst_instance_sort [] Sort.type0 = Sort.type0).
 { apply closedu_subst_instance_univ. reflexivity. }
 assert (super : subst_instance_sort [] (Sort.super Sort.type0) = Sort.super Sort.type0).
 { apply closedu_subst_instance_univ. reflexivity. }
 apply (nested_family_generic_context_typed Σ wfΣ); [reflexivity|reflexivity| |].
 - change (subslet Σ [nested_binder_decl nmt_capture] [tRel 0]
     [vass nm_name (subst_instance_sort [] (Sort.super Sort.type0)) (tSort (subst_instance_sort [] Sort.type0))]).
   rw zero super. apply cons_let_ass; [constructor|apply nmt_capture_argument].
 - change (wf_local Σ [
     vass nm_name (subst_instance_sort [] Sort.type0) (tRel 1);
     vass nm_name (subst_instance_sort [] (Sort.super Sort.type0)) (tSort (subst_instance_sort [] Sort.type0));
     vass nm_name (subst_instance_sort [] (Sort.super Sort.type0)) (tSort (subst_instance_sort [] Sort.type0));
     nested_binder_decl nmt_capture]).
   rw zero super. exact (nmt_capture_original_context Σ).
Qed.
End PartialTyping.

(* ---- run 211: merged from NestedExpansionNumberingTests.v ---- *)
(** Regressions for lexical copy numbering. In particular, siblings may use
    identical fresh markers, while an inner opening may refer to its ancestor. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedPositivityExpansion NestedExpansionNumbering
 NestedMutualSyntaxTests NestedMutualDeclarationsTests NestedCapturePruningTests.
Import MetaRocq.SetModel.Nested.NestedCapturePruningTests.NestedMutualCheckingTests.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Definition nnn_outer := mkInd (MPfile [], "number_outer") 0.
Definition nnn_inner := mkInd (MPfile [], "number_inner") 0.
Definition nnn_field A B := nec_field nm_name Sort.type0 Sort.type0 A B.
Definition nnn_self marker := nnn_field (nef_active marker [] []) (nec_result []).
Definition nnn_open marker cs := nef_open nm_list [] [] marker cs.
Definition nnn_siblings := nnn_field (nnn_open nnn_outer [nnn_self nnn_outer])
 (nnn_field (nnn_open nnn_outer [nnn_self nnn_outer]) (nec_result [])).
Definition nnn_nested := nnn_field
 (nnn_open nnn_outer [nnn_field
   (nnn_open nnn_inner [nnn_field (nef_active nnn_outer [] []) (nnn_self nnn_inner)])
   (nnn_self nnn_outer)]) (nec_result []).

Definition nnn_inventory sources next :=
 match nested_number_constructors sources [] next with
 | Some (existT numbered _) => Some (map fst (nested_numbered_constructors_copies numbered))
 | None => None
 end.
Definition nnn_references sources next :=
 match nested_number_constructors sources [] next with
 | Some (existT numbered _) => Some (nested_numbered_constructors_references numbered)
 | None => None
 end.

Example nnn_sibling_indices : nnn_inventory [nnn_siblings] 7 = Some [7;8].
Proof. vm_compute. reflexivity. Qed.
Example nnn_sibling_references : nnn_references [nnn_siblings] 7 =
 Some [((nnn_outer,[]),7); ((nnn_outer,[]),8)].
Proof. vm_compute. reflexivity. Qed.
Example nnn_nested_indices : nnn_inventory [nnn_nested] 0 = Some [0;1].
Proof. vm_compute. reflexivity. Qed.
Example nnn_ancestor_references : nnn_references [nnn_nested] 0 =
 Some [((nnn_outer,[]),0); ((nnn_inner,[]),1); ((nnn_outer,[]),0)].
Proof. vm_compute. reflexivity. Qed.
Example nnn_constructor_counter : nnn_inventory [nnn_siblings;nnn_nested] 0 = Some [0;1;2;3].
Proof. vm_compute. reflexivity. Qed.
Example nnn_product_counter :
 nnn_inventory [nnn_field (nef_product nm_name Sort.type0 Sort.type0 (tSort Sort.type0)
   (nnn_open nnn_outer [nnn_self nnn_outer])) (nec_result [])] 3 = Some [3].
Proof. vm_compute. reflexivity. Qed.
Example nnn_unbound_rejected : nested_number_field (nef_active nnn_outer [] []) [] 0 = None.
Proof. reflexivity. Qed.
Example nnn_instance_mismatch_rejected :
 nested_number_field (nef_active nnn_outer (Instance.of_level_instance [Level.lzero]) [])
   [((nnn_outer,[]),0)] 1 = None.
Proof. vm_compute. reflexivity. Qed.

(** The production-checking interface does not require hand-selected trees. *)
Section Checked.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext).
Example nnn_checked_rose :
 ∑ expanded numbered,
 (All2 (fun source c => nested_container_expansion Σ nm_target nmd_rose [] []
    (mkInd nm_target source.1) (abstract_ind_instance nmd_rose) source.2.(cstr_type) c)
    (nested_block_constructor_sources nmd_rose) expanded *
  nested_constructors_numbering [] 0 expanded numbered)%type.
Proof. exact (nested_number_checked_block Σ nm_target nmd_rose (nmc_rose_checked Σ)). Qed.
End Checked.
