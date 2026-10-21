(* Distributed under the terms of the MIT license. *)
(** Principal inference uses completed elimination metadata alongside pending
    signatures. Observation bounds below certify executions only in tests. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  TemplateConversionTwoContexts TemplateDirectCheckHeadTests TemplateDirectCheckCaseTests
  TemplateDirectCheckProjectionTests TemplateStagedEnvironment TemplateStagedEnvironmentTests
  TemplateStagedConversion TemplateStagedConversionTests TemplateStagedReductionTests
  TemplateStagedPrincipalReaders.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.

Definition staged_projection_declarations :=
  stage_arities projection_declarations heads_box.(inductive_mind) staged_test_box.
Definition staged_projection_run := staged_split_run staged_projection_declarations
  (template_constraint_universes UnivConstraintSet.empty).

Example staged_principal_case_reader_execution :
  staged_case_run (split_local (request_infer cases_context (staged_case (Ast.tRel 0)))) ↦
    Some cases_type.
Proof. staged_conversion_exec. Qed.

Example staged_principal_projection_reader_execution :
  staged_projection_run (split_local (request_infer projection_context
    (Ast.tProj projection_first (Ast.tRel 0)))) ↦ Some (Ast.tSort Sort.type0).
Proof. staged_conversion_exec. Qed.

Example staged_principal_dependent_projection_reader_execution :
  staged_projection_run (split_local (request_infer projection_context
    (Ast.tProj projection_second (Ast.tRel 0)))) ↦ Some (Ast.tProj projection_first (Ast.tRel 0)).
Proof. staged_conversion_exec. Qed.

Example staged_principal_projection_exposes_inferred_type :
  staged_projection_run (split_local (request_infer
    [Ast.Env.vass heads_name
      (Ast.tLetIn heads_name (Ast.tInd projection_pack [])
        (Ast.tSort (Sort.super Sort.type0)) (Ast.tRel 0))]
    (Ast.tProj projection_first (Ast.tRel 0)))) ↦ Some (Ast.tSort Sort.type0).
Proof. staged_conversion_exec. Qed.

Example staged_principal_shadowed_case_reader_rejected :
  staged_split_run (stage_arities cases_declarations cases_bool.(inductive_mind) staged_test_box)
    (template_constraint_universes UnivConstraintSet.empty)
    (split_local (request_infer cases_context (staged_case (Ast.tRel 0)))) ↦ None.
Proof. staged_conversion_exec. Qed.

Example staged_principal_shadowed_projection_reader_rejected :
  staged_split_run (stage_arities projection_declarations projection_pack.(inductive_mind) staged_test_box)
    (template_constraint_universes UnivConstraintSet.empty)
    (split_local (request_infer projection_context (Ast.tProj projection_first (Ast.tRel 0)))) ↦ None.
Proof. staged_conversion_exec. Qed.
