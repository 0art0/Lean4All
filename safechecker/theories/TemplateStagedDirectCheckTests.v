(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateStagedEnvironment
  TemplateStagedDirectCheck TemplateDirectCheck TemplateDirectCheckCasts TemplateDirectCheckProjection
  TemplateDirectDeclarationTests TemplateDirectCheckHeadTests TemplateDirectCheckCaseTests
  TemplateDirectCheckProjectionTests TemplateStagedEnvironmentTests TemplateStagedConversionTests
  TemplateStagedReductionTests TemplateStagedPrincipalReaderTests.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Definition staged_direct_test_run ds := template_direct_infer_staged ds
  (template_constraint_universes UnivConstraintSet.empty)
  declaration_test_sort declaration_test_instance (fun _ _ _ => false).
Definition staged_direct_box n := Ast.mkApps (Ast.tInd heads_box []) [Ast.tRel n].
Definition staged_direct_context :=
  [Ast.Env.vass heads_name (staged_direct_box 0); heads_parameter].

Ltac staged_direct_exec :=
  unfold staged_direct_test_run, template_direct_infer_staged;
  cbv beta iota zeta delta [staged_direct_box staged_direct_context
    cases_predicate cases_info cases_branches cases_branch cases_context cases_tt projection_context];
  cbv beta iota zeta delta [template_direct_infer_terms direct_cast_view direct_projection Ast.isApp map];
  cases_step.

Example staged_direct_reads_pending_head :
  staged_direct_test_run staged_test_declarations (Ast.tInd heads_box []) [] ↦
    Some (Ast.tProd heads_name (Ast.tSort Sort.type0) (Ast.tSort Sort.type0)).
Proof. staged_direct_exec. Qed.
Example staged_direct_checks_pending_argument :
  staged_direct_test_run staged_test_declarations (staged_direct_box 0) [heads_parameter] ↦
    Some (Ast.tSort Sort.type0).
Proof. staged_direct_exec. Qed.
Example staged_direct_rejects_bad_pending_argument :
  staged_direct_test_run staged_test_declarations
    (Ast.mkApps (Ast.tInd heads_box []) [Ast.tSort Sort.type0]) [] ↦ None.
Proof. staged_direct_exec. Qed.
Example staged_direct_rejects_unbound_pending_argument :
  staged_direct_test_run staged_test_declarations (staged_direct_box 0) [] ↦ None.
Proof. staged_direct_exec. Qed.
Example staged_direct_product :
  staged_direct_test_run staged_test_declarations
    (Ast.tProd heads_name (staged_direct_box 0) (staged_direct_box 1)) [heads_parameter] ↦
    Some (Ast.tSort Sort.type0).
Proof. staged_direct_exec. Qed.
Example staged_direct_lambda :
  staged_direct_test_run staged_test_declarations
    (Ast.tLambda heads_name (staged_direct_box 0) (Ast.tRel 0)) [heads_parameter] ↦
    Some (Ast.tProd heads_name (staged_direct_box 0) (staged_direct_box 1)).
Proof. staged_direct_exec. Qed.
Example staged_direct_application :
  staged_direct_test_run staged_test_declarations
    (Ast.mkApps (Ast.tLambda heads_name (staged_direct_box 1) (Ast.tRel 0)) [Ast.tRel 0])
    staged_direct_context ↦ Some (staged_direct_box 1).
Proof. staged_direct_exec. Qed.
Example staged_direct_cast :
  staged_direct_test_run staged_test_declarations
    (Ast.tCast (Ast.tRel 0) Cast (staged_direct_box 1)) staged_direct_context ↦ Some (staged_direct_box 1).
Proof. staged_direct_exec. Qed.
Example staged_direct_rejects_bad_cast :
  staged_direct_test_run staged_test_declarations
    (Ast.tCast (Ast.tRel 0) Cast (Ast.tSort Sort.type0)) staged_direct_context ↦ None.
Proof. staged_direct_exec. Qed.
Example staged_direct_rejects_pending_constructor :
  staged_direct_test_run staged_test_declarations (Ast.tConstruct heads_box 0 []) [] ↦ None.
Proof. staged_direct_exec. Qed.
Example staged_direct_preserves_completed_constructor :
  staged_direct_test_run staged_test_declarations (Ast.tConstruct heads_unit 0 []) [] ↦
    Some (Ast.tInd heads_unit []).
Proof. staged_direct_exec. Qed.
Example staged_direct_preserves_completed_case :
  staged_direct_test_run staged_case_declarations
    (Ast.tCase cases_info cases_predicate (Ast.tRel 0) cases_branches) cases_context ↦
    Some TemplateDirectCheckCaseTests.cases_type.
Proof. staged_direct_exec. Qed.
Example staged_direct_preserves_completed_projection :
  staged_direct_test_run staged_projection_declarations
    (Ast.tProj projection_first (Ast.tRel 0)) projection_context ↦ Some (Ast.tSort Sort.type0).
Proof. staged_direct_exec. Qed.
Example staged_direct_rejects_shadowed_case :
  staged_direct_test_run (stage_arities cases_declarations cases_bool.(inductive_mind) staged_test_box)
    (Ast.tCase cases_info cases_predicate (Ast.tRel 0) cases_branches) cases_context ↦ None.
Proof. staged_direct_exec. Qed.
Example staged_direct_rejects_shadowed_projection :
  staged_direct_test_run (stage_arities projection_declarations projection_pack.(inductive_mind) staged_test_box)
    (Ast.tProj projection_first (Ast.tRel 0)) projection_context ↦ None.
Proof. staged_direct_exec. Qed.
