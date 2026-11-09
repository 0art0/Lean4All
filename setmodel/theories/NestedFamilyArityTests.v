(* Distributed under the terms of the MIT license. *)
(** Dependent residual parameters and indices, including a parameter let.
    These computations check arity construction, not generated typing. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICUnivSubst PCUICSubslet.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedFamilyArity NestedUniformInstantiationTests
 NestedGenericCopyCapturesTests NestedCapturePruningTests NestedMutualSyntaxTests NestedMutualDeclarationsTests NestedExpansionNumbering
 NestedMutualTypingTests NestedMutualDeclarations NestedGenericHeadCapturesTests NestedGenericLexicalCapturesTests NestedNumberedCompilationTests
 NestedOriginalConstructorRecordsTests NestedGenericCompilation NestedGenericCopyCaptures NestedGenericHeadCaptures.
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
 subst_context [tRel 0;tRel 1] 0 (subst_instance [] (expand_lets_ctx nui_parameters nfa_indices)).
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
