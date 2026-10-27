(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts
  TemplateConversionBackend TemplateSyntaxEquality TemplateConversionPartial
  TemplateConversionSplitValues PartialFixpointGraph TemplateConversionTestFixtures
  TemplateDirectCheckSpines TemplateDirectCheckHeads TemplateDirectCheckCaseShape TemplateDirectCheckCase
  TemplateDirectBlockConstructors TemplateStagedBlockConstructors TemplateDirectConstructorTests
  TemplateDirectConversionModel TemplateDirectConstructorCheck TemplateConstructorReadback
  TemplateDirectCheck TemplateDirectCheckCasts TemplateDirectCheckProjection
  TemplateDirectCheckArguments TemplateDirectDeclarationCheck TemplateStagedConversion
  TemplateStagedEnvironment TemplateDirectDeclarationTests TemplateDirectCheckHeadTests
  TemplateDirectCheckCaseTests TemplateStagedEnvironmentTests.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Definition block_test_named i args arity :=
  {| Ast.Env.cstr_name := Ast.Env.cstr_name (constructor_test_raw [] [] 0);
     Ast.Env.cstr_args := args; Ast.Env.cstr_indices := [];
     Ast.Env.cstr_type := TemplateConstructorReadback.template_constructor_type
       heads_box.(inductive_mind) i [] constructor_test_params args [];
     Ast.Env.cstr_arity := arity |}.
Definition block_test_encoded ninds i args arity :=
  direct_abstract_constructor heads_box.(inductive_mind) ninds 1 [] (block_test_named i args arity).
Definition block_test_data ninds i args arity sorts :=
  {| direct_constructor_checked := block_test_encoded ninds i args arity; direct_constructor_sorts := sorts |}.
Definition block_test_run ds ninds i raws :=
  staged_block_constructors ds declaration_test_levels UnivConstraintSet.empty MetaRocq.Common.Environment.Retroknowledge.empty declaration_test_sort
    (fun _ _ _ => false) heads_box.(inductive_mind) ninds i [] constructor_test_params [] raws.
Definition block_test_recursive_args := [Ast.Env.vass heads_name
  (Ast.mkApps (Ast.tInd heads_box []) [Ast.tRel 0])].
Definition block_test_mutual := stage_arities heads_declarations heads_box.(inductive_mind)
  (staged_test_block constructor_test_params
    [staged_test_body constructor_test_params [] Sort.type0;
     staged_test_body constructor_test_params [] Sort.type0] Monomorphic_ctx).
Definition block_test_let_args := [Ast.Env.vdef heads_name (Ast.tRel 0) (Ast.tSort Sort.type0)].
Definition block_test_cast_args := [Ast.Env.vass heads_name
  (Ast.tCast (Ast.tRel 0) Cast (Ast.tSort Sort.type0))].

Ltac block_constructor_exec :=
  cbv beta iota zeta delta [block_test_run block_test_encoded block_test_named block_test_data
    block_test_recursive_args block_test_let_args block_test_cast_args
    constructor_test_raw constructor_test_params constructor_test_args heads_parameter
    staged_block_constructors staged_prepared_block_constructors direct_block_constructors direct_block_constructor];
  repeat match goal with
  | |- context [direct_name_constructor ?kn ?n ?p ?u ?raw] =>
      let result := eval vm_compute in (direct_name_constructor kn n p u raw) in
      change (direct_name_constructor kn n p u raw) with result
  | |- context [direct_abstract_constructor ?kn ?n ?p ?u ?raw] =>
      let result := eval vm_compute in (direct_abstract_constructor kn n p u raw) in
      change (direct_abstract_constructor kn n p u raw) with result
  end;
  constructor_exec.

Example block_constructor_empty_list : block_test_run staged_test_declarations 1 0 [] ↦ Some [].
Proof. block_constructor_exec. Qed.
Example block_constructor_roundtrip :
  block_test_run staged_test_declarations 1 0 [block_test_encoded 1 0 constructor_test_args 1] ↦
    Some [block_test_data 1 0 constructor_test_args 1 [Sort.type0]].
Proof. block_constructor_exec. Qed.
Example block_constructor_recursive_reference :
  block_test_run staged_test_declarations 1 0 [block_test_encoded 1 0 block_test_recursive_args 1] ↦
    Some [block_test_data 1 0 block_test_recursive_args 1 [Sort.type0]].
Proof. block_constructor_exec. Qed.
Example block_constructor_mutual_first :
  block_test_run block_test_mutual 2 0 [block_test_encoded 2 0 block_test_recursive_args 1] ↦
    Some [block_test_data 2 0 block_test_recursive_args 1 [Sort.type0]].
Proof. block_constructor_exec. Qed.
Example block_constructor_mutual_second :
  block_test_run block_test_mutual 2 1 [block_test_encoded 2 1 block_test_recursive_args 1] ↦
    Some [block_test_data 2 1 block_test_recursive_args 1 [Sort.type0]].
Proof. block_constructor_exec. Qed.
Example block_constructor_later_entry :
  block_test_run staged_test_declarations 1 0
    [block_test_encoded 1 0 [] 0; block_test_encoded 1 0 block_test_recursive_args 1] ↦
    Some [block_test_data 1 0 [] 0 []; block_test_data 1 0 block_test_recursive_args 1 [Sort.type0]].
Proof. block_constructor_exec. Qed.
Example block_constructor_rejects_later_entry :
  block_test_run staged_test_declarations 1 0
    [block_test_encoded 1 0 [] 0; block_test_encoded 1 0 constructor_test_args 0] ↦ None.
Proof. block_constructor_exec. Qed.
Example block_constructor_preserves_let :
  block_test_run staged_test_declarations 1 0 [block_test_encoded 1 0 block_test_let_args 0] ↦
    Some [block_test_data 1 0 block_test_let_args 0 [Sort.super Sort.type0]].
Proof. block_constructor_exec. Qed.
Example block_constructor_adapts_cast :
  block_test_run staged_test_declarations 1 0 [block_test_encoded 1 0 block_test_cast_args 1] ↦
    Some [block_test_data 1 0 constructor_test_args 1 [Sort.type0]].
Proof. block_constructor_exec. Qed.

Definition block_test_nested_args :=
  [Ast.Env.vass heads_name (Ast.mkApps (Ast.tInd heads_box []) [Ast.tRel 0]);
   Ast.Env.vdef heads_name (Ast.tRel 0) (Ast.tSort Sort.type0)].
Definition block_test_other_args := [Ast.Env.vass heads_name
  (Ast.mkApps (Ast.tInd (mkInd heads_box.(inductive_mind) 1) []) [Ast.tRel 0])].
Example block_constructor_binder_offsets :
  block_test_run staged_test_declarations 1 0 [block_test_encoded 1 0 block_test_nested_args 1] ↦
    Some [block_test_data 1 0 block_test_nested_args 1 [Sort.type0; Sort.super Sort.type0]].
Proof. unfold block_test_nested_args. block_constructor_exec. Qed.
Example block_constructor_other_mutual_reference :
  block_test_run block_test_mutual 2 0 [block_test_encoded 2 0 block_test_other_args 1] ↦
    Some [block_test_data 2 0 block_test_other_args 1 [Sort.type0]].
Proof. unfold block_test_other_args. block_constructor_exec. Qed.
Example block_constructor_unbound_reference :
  block_test_run staged_test_declarations 1 0
    [block_test_encoded 1 0 [Ast.Env.vass heads_name (Ast.tRel 99)] 1] ↦ None.
Proof. block_constructor_exec. Qed.
