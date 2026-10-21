(* Distributed under the terms of the MIT license. *)
(** Completed cases keep reducing beside pending signatures. Pending blocks
    cannot regain completed case metadata through an older declaration. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  TemplateConversionTwoContexts TemplateConversionPartialTestSuite
  TemplateDirectCheckHeadTests TemplateDirectCheckCaseTests TemplateStagedEnvironment
  TemplateStagedEnvironmentTests TemplateStagedConversion TemplateStagedConversionTests.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.

Definition staged_case_declarations :=
  stage_arities cases_declarations heads_box.(inductive_mind) staged_test_box.
Definition staged_case_run := staged_split_run staged_case_declarations
  (template_constraint_universes UnivConstraintSet.empty).
Definition staged_case scrutinee := Ast.tCase cases_info cases_predicate scrutinee cases_branches.

Example staged_completed_case_first_constructor :
  staged_case_run (split_local (request_whnf [] (staged_case (Ast.tConstruct cases_bool 0 [])))) ↦
    Some cases_tt.
Proof. staged_conversion_exec. Qed.
Example staged_completed_case_second_constructor :
  staged_case_run (split_local (request_whnf [] (staged_case (Ast.tConstruct cases_bool 1 [])))) ↦
    Some cases_tt.
Proof. staged_conversion_exec. Qed.
Example staged_completed_case_reduces_scrutinee :
  staged_case_run (split_local (request_whnf []
    (staged_case (Ast.tLetIn heads_name (Ast.tConstruct cases_bool 1 []) (Ast.tInd cases_bool [])
      (Ast.tRel 0))))) ↦ Some cases_tt.
Proof. staged_conversion_exec. Qed.
Example staged_completed_case_stops_at_variable :
  staged_case_run (split_local (request_whnf cases_context (staged_case (Ast.tRel 0)))) ↦
    Some (staged_case (Ast.tRel 0)).
Proof. staged_conversion_exec. Qed.
Example staged_shadowed_case_cannot_reduce :
  staged_split_run (stage_arities cases_declarations cases_bool.(inductive_mind) staged_test_box)
    (template_constraint_universes UnivConstraintSet.empty)
    (split_local (request_whnf [] (staged_case (Ast.tConstruct cases_bool 0 [])))) ↦ None.
Proof. staged_conversion_exec. Qed.
