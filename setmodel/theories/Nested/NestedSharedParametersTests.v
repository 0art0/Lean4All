(* Distributed under the terms of the MIT license. *)
(** Metadata/reconstruction regressions; none assumes generated typing. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedConstructorRecords NestedCompiledConclusion
 NestedNumberedCompilationTests NestedGenericHeadCapturesTests NestedGenericLexicalCapturesTests
 NestedMutualSyntaxTests NestedMutualDeclarationsTests NestedCapturePruningTests.
From Stdlib Require Import ssreflect ssrbool.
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
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedSharedParameters NestedFamilyArity NestedGenericCompilation
 NestedConstructorRecords NestedMutualDeclarations NestedMutualDeclarationsTests
 NestedMutualSyntaxTests NestedOriginalConstructorRecordsTests NestedMutualCheckingTests.
From Stdlib Require Import ssreflect ssrbool.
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

From MetaRocq.SetModel Require Import NestedGenericHeadCapturesTests NestedCapturePruningTests.
Section Copies.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} (wfenv : wf ngh_env.1).
Example nsp_copy_common_capture_metadata :
 option_map (map (fun copy => map (fun ctor =>
   let restored := nested_restore_constructor_parameters [cp_type] ctor.(nrecord_body) in
   (restored.(cstr_arity), restored.(cstr_indices))) copy.(nrecords_constructors))) (ncr_copies wfenv) =
 Some [[(1,[])];[(1,[])];[(1,[])]].
Proof. reflexivity. Qed.
End Copies.
