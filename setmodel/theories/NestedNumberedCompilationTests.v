(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedNumberedCompilation NestedExpansionNumbering
 NestedGenericLexicalCaptures NestedGenericLexicalCapturesTests NestedGenericHeadCapturesTests NestedMutualDeclarationsTests
 NestedMutualSyntaxTests NestedCapturePruningTests NestedLexicalHeadBindings.
From Stdlib Require Import ssreflect ssrbool.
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
