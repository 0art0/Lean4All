(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICPositivityReduction.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedCompiledArity NestedNumberedCompilation NestedNumberedCompilationTests
 NestedGenericHeadCapturesTests NestedMutualSyntaxTests NestedMutualDeclarationsTests
 NestedUniformInstantiationTests NestedGenericCopyCapturesTests NestedGenericPositivity.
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
