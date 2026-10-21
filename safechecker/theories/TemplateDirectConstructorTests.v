(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts
  TemplateConversionBackend TemplateSyntaxEquality TemplateConversionPartial
  TemplateConversionSplitValues PartialFixpointGraph TemplateConversionPartialTestSuite
  TemplateDirectCheckSpines TemplateDirectCheckHeads TemplateDirectCheckCaseShape TemplateDirectCheckCase
  TemplateDirectConversionModel TemplateDirectConstructorCheck TemplateConstructorReadback
  TemplateDirectCheck TemplateDirectCheckCasts TemplateDirectCheckProjection
  TemplateDirectCheckArguments TemplateDirectDeclarationCheck TemplateStagedConversion
  TemplateStagedEnvironment TemplateDirectDeclarationTests TemplateDirectCheckHeadTests
  TemplateDirectCheckCaseTests TemplateStagedEnvironmentTests.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Definition constructor_test_args := [Ast.Env.vass heads_name (Ast.tRel 0)].
Definition constructor_test_params := [heads_parameter].
Definition constructor_test_raw args values arity :=
  {| Ast.Env.cstr_name := Ast.Env.cstr_name (heads_ctor [] [] (Ast.tRel 0));
     Ast.Env.cstr_args := args; Ast.Env.cstr_indices := values;
     Ast.Env.cstr_type := TemplateConstructorReadback.template_constructor_type
       heads_box.(inductive_mind) 0 [] constructor_test_params args values;
     Ast.Env.cstr_arity := arity |}.
Definition constructor_test_run ds indices raw :=
  @direct_named_constructor (staged_completed_view ds)
    (template_constraint_universes UnivConstraintSet.empty)
    (staged_direct_signatures ds) (staged_split_backend ds (template_constraint_universes UnivConstraintSet.empty))
    declaration_test_sort declaration_test_instance (fun _ _ _ => false)
    heads_box.(inductive_mind) 0 [] constructor_test_params indices raw.
Definition constructor_test_result raw ss :=
  Some {| direct_constructor_checked := raw; direct_constructor_sorts := ss |}.

Ltac constructor_exec :=
  unfold constructor_test_run, constructor_test_raw, constructor_test_result;
  cbv beta iota zeta delta [constructor_test_params constructor_test_args heads_parameter
    Ast.Env.vass Ast.Env.vdef TemplateBasicAst.decl_name TemplateBasicAst.decl_body TemplateBasicAst.decl_type TemplateBasicAst.map_decl
    template_assumptions Ast.Env.cstr_args Ast.Env.cstr_indices Ast.Env.cstr_type Ast.Env.cstr_arity
    TemplateConstructorReadback.template_constructor_type template_products template_variables
    direct_named_constructor direct_constructor_inputs direct_lift_context
    direct_context direct_declaration direct_context_view
    template_direct_infer_terms direct_cast_view direct_projection Ast.isApp map];
  cases_step.

Example constructor_checks_pending_block :
  constructor_test_run staged_test_declarations [] (constructor_test_raw constructor_test_args [] 1) ↦
    constructor_test_result (constructor_test_raw constructor_test_args [] 1) [Sort.type0].
Proof. constructor_exec. Qed.
Example constructor_checks_empty_arguments :
  constructor_test_run staged_test_declarations [] (constructor_test_raw [] [] 0) ↦
    constructor_test_result (constructor_test_raw [] [] 0) [].
Proof. constructor_exec. Qed.
Example constructor_rejects_bad_arity :
  constructor_test_run staged_test_declarations [] (constructor_test_raw constructor_test_args [] 0) ↦ None.
Proof. constructor_exec. Qed.
Example constructor_rejects_unbound_argument :
  constructor_test_run staged_test_declarations []
    (constructor_test_raw [Ast.Env.vass heads_name (Ast.tRel 1)] [] 1) ↦ None.
Proof. constructor_exec. Qed.
Example constructor_rejects_extra_index :
  constructor_test_run staged_test_declarations []
    (constructor_test_raw constructor_test_args [Ast.tRel 0] 1) ↦ None.
Proof. constructor_exec. Qed.

Definition constructor_test_indices := [Ast.Env.vass heads_name (Ast.tRel 0)].
Definition constructor_test_indexed :=
  stage_arities heads_declarations heads_box.(inductive_mind)
    (staged_test_block constructor_test_params
      [staged_test_body constructor_test_params constructor_test_indices Sort.type0] Monomorphic_ctx).
Example constructor_checks_dependent_index :
  constructor_test_run constructor_test_indexed constructor_test_indices
    (constructor_test_raw constructor_test_args [Ast.tRel 0] 1) ↦
    constructor_test_result (constructor_test_raw constructor_test_args [Ast.tRel 0] 1) [Sort.type0].
Proof. unfold constructor_test_indexed, constructor_test_indices. constructor_exec. Qed.
Example constructor_rejects_bad_index :
  constructor_test_run constructor_test_indexed constructor_test_indices
    (constructor_test_raw constructor_test_args [Ast.tSort Sort.type0] 1) ↦ None.
Proof. unfold constructor_test_indexed, constructor_test_indices. constructor_exec. Qed.
Example constructor_rejects_unbound_index :
  constructor_test_run constructor_test_indexed constructor_test_indices
    (constructor_test_raw constructor_test_args [Ast.tRel 2] 1) ↦ None.
Proof. unfold constructor_test_indexed, constructor_test_indices. constructor_exec. Qed.

Definition constructor_test_let_args :=
  Ast.Env.vdef heads_name (Ast.tRel 0) (Ast.tRel 1) :: constructor_test_args.
Example constructor_preserves_argument_let :
  constructor_test_run constructor_test_indexed constructor_test_indices
    (constructor_test_raw constructor_test_let_args [Ast.tRel 0] 1) ↦
    constructor_test_result (constructor_test_raw constructor_test_let_args [Ast.tRel 0] 1)
      [Sort.type0; Sort.type0].
Proof. unfold constructor_test_indexed, constructor_test_indices, constructor_test_let_args. constructor_exec. Qed.
Example constructor_does_not_count_let_as_argument :
  constructor_test_run constructor_test_indexed constructor_test_indices
    (constructor_test_raw constructor_test_let_args [Ast.tRel 0] 2) ↦ None.
Proof. unfold constructor_test_indexed, constructor_test_indices, constructor_test_let_args. constructor_exec. Qed.
Example constructor_rejects_malformed_stored_type :
  constructor_test_run staged_test_declarations []
    {| Ast.Env.cstr_name := Ast.Env.cstr_name (constructor_test_raw constructor_test_args [] 1);
       Ast.Env.cstr_args := constructor_test_args; Ast.Env.cstr_indices := [];
       Ast.Env.cstr_type := Ast.tSort Sort.type0; Ast.Env.cstr_arity := 1 |} ↦ None.
Proof. constructor_exec. Qed.

Example constructor_checks_argument_cast :
  constructor_test_run staged_test_declarations []
    (constructor_test_raw [Ast.Env.vass heads_name
      (Ast.tCast (Ast.tRel 0) Cast (Ast.tSort Sort.type0))] [] 1) ↦
    constructor_test_result (constructor_test_raw constructor_test_args [] 1) [Sort.type0].
Proof. constructor_exec. Qed.
Example constructor_checks_index_cast :
  constructor_test_run constructor_test_indexed constructor_test_indices
    (constructor_test_raw constructor_test_args [Ast.tCast (Ast.tRel 0) Cast (Ast.tRel 1)] 1) ↦
    constructor_test_result (constructor_test_raw constructor_test_args [Ast.tRel 0] 1) [Sort.type0].
Proof. unfold constructor_test_indexed, constructor_test_indices. constructor_exec. Qed.
Example constructor_rejects_bad_argument_cast :
  constructor_test_run staged_test_declarations []
    (constructor_test_raw [Ast.Env.vass heads_name
      (Ast.tCast (Ast.tRel 0) Cast (Ast.tSort Sort.sProp))] [] 1) ↦ None.
Proof. constructor_exec. Qed.
Example constructor_checks_stored_type_cast :
  constructor_test_run staged_test_declarations []
    {| Ast.Env.cstr_name := Ast.Env.cstr_name (constructor_test_raw constructor_test_args [] 1);
       Ast.Env.cstr_args := constructor_test_args; Ast.Env.cstr_indices := [];
       Ast.Env.cstr_type := Ast.tCast
         (Ast.Env.cstr_type (constructor_test_raw constructor_test_args [] 1)) Cast
         (Ast.tSort (Sort.super Sort.type0)); Ast.Env.cstr_arity := 1 |} ↦
    constructor_test_result (constructor_test_raw constructor_test_args [] 1) [Sort.type0].
Proof. constructor_exec. Qed.
