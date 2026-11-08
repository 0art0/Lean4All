(* Distributed under the terms of the MIT license. *)
(** Exercise the inferred comparison entry point through finite call graphs. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  TemplateConversionTwoContexts TemplateConversionTestFixtures
  TemplateDirectCheckHeadTests TemplateDirectCheckCaseTests TemplateDirectCheckProjectionTests
  TemplateStagedEnvironment TemplateStagedEnvironmentTests TemplateStagedConversion
  TemplateStagedConversionTests TemplateStagedReductionTests
  TemplateStagedPrincipalReaderTests TemplateStagedTotality.
From MetaRocq.SafeChecker Require Import PartialFixpointGraph TemplateConversionTestFixtures.
From MetaRocq.SafeChecker Require PartialFixpoint.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.

Definition staged_inferred_test_compare := infer_template_conversion_staged staged_test_declarations
  (template_constraint_universes UnivConstraintSet.empty).

Ltac staged_inferred_exec :=
  cbv beta iota zeta delta [staged_inferred_test_compare infer_template_conversion_staged infer_template_conversion_with];
  lazymatch goal with
  | |- p_ret _ ↦ _ => apply hasdef_ret
  | |- template_join_with _ _ _ _ ↦ _ =>
      unfold template_join_with; refine (proj1 (PartialFixpoint.computational_pfix_graph_iff _ _ _) _);
      unfold graph; apply orec_returns_graph; cbn [template_join_step];
      repeat (eapply orec_returns_bind; [refine (test_o_lift_returns _ _ _ _);
        apply staged_split_graph_value; solve_partial_graph|]; cbv beta iota);
      cbn; constructor
  | |- staged_split_run _ _ _ ↦ _ =>
      apply staged_split_graph_value;
      solve_partial_graph
  | |- p_bind _ _ ↦ _ => eapply hasdef_bind; [staged_inferred_exec|staged_inferred_exec]
  end.

Example staged_inferred_pending_self :
  staged_inferred_test_compare staged_conversion_test_context
    staged_conversion_test_box staged_conversion_test_box ↦ Some true.
Proof. staged_inferred_exec. Qed.

Example staged_inferred_pending_beta :
  staged_inferred_test_compare staged_conversion_test_context staged_conversion_test_box
    (Ast.mkApps (Ast.tInd heads_box []) [staged_conversion_test_beta]) ↦ Some true.
Proof. staged_inferred_exec. Qed.

Example staged_inferred_distinct_pending_values :
  staged_inferred_test_compare staged_conversion_test_values (Ast.tRel 0) (Ast.tRel 1) ↦ Some false.
Proof. staged_inferred_exec. Qed.

Example staged_inferred_completed_constructor :
  staged_inferred_test_compare [] (Ast.tConstruct heads_unit 0 []) (Ast.tConstruct heads_unit 0 []) ↦ Some true.
Proof. staged_inferred_exec. Qed.

Example staged_inferred_pending_constructor_rejected :
  staged_inferred_test_compare [] (Ast.tConstruct heads_box 0 []) (Ast.tConstruct heads_box 0 []) ↦ None.
Proof. staged_inferred_exec. Qed.

Example staged_inferred_pending_case_rejected :
  staged_inferred_test_compare staged_conversion_test_values
    staged_conversion_test_case staged_conversion_test_case ↦ None.
Proof. staged_inferred_exec. Qed.

Example staged_inferred_completed_case :
  infer_template_conversion_staged staged_case_declarations
    (template_constraint_universes UnivConstraintSet.empty) cases_context
    (staged_case (Ast.tRel 0)) (staged_case (Ast.tRel 0)) ↦ Some true.
Proof. staged_inferred_exec. Qed.

Example staged_inferred_completed_projection :
  infer_template_conversion_staged staged_projection_declarations
    (template_constraint_universes UnivConstraintSet.empty) projection_context
    (Ast.tProj projection_first (Ast.tRel 0)) (Ast.tProj projection_first (Ast.tRel 0)) ↦ Some true.
Proof. staged_inferred_exec. Qed.

Example staged_inferred_shadowed_projection_rejected :
  infer_template_conversion_staged
    (stage_arities projection_declarations projection_pack.(inductive_mind) staged_test_box)
    (template_constraint_universes UnivConstraintSet.empty) projection_context
    (Ast.tProj projection_first (Ast.tRel 0)) (Ast.tProj projection_first (Ast.tRel 0)) ↦ None.
Proof. staged_inferred_exec. Qed.
