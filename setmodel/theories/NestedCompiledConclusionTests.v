(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedCompiledConclusion NestedNumberedCompilation
 NestedNumberedCompilationTests NestedGenericHeadCapturesTests NestedMutualSyntaxTests
 NestedMutualDeclarationsTests NestedCapturePruningTests.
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
