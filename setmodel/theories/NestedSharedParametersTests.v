(* Distributed under the terms of the MIT license. *)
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

From MetaRocq.SetModel Require Import NestedConstructorRecordsTests NestedGenericHeadCapturesTests
 NestedCapturePruningTests.
Section Copies.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} (wfenv : wf ngh_env.1).
Example nsp_copy_common_capture_metadata :
 option_map (map (fun copy => map (fun ctor =>
   let restored := nested_restore_constructor_parameters [cp_type] ctor.(nrecord_body) in
   (restored.(cstr_arity), restored.(cstr_indices))) copy.(nrecords_constructors))) (ncr_copies wfenv) =
 Some [[(1,[])];[(1,[])];[(1,[])]].
Proof. reflexivity. Qed.
End Copies.
