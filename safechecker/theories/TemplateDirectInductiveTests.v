(* Distributed under the terms of the MIT license. *)
(** Fixtures for the concrete Template declaration and environment APIs. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.PCUIC Require Import PCUICAst PCUICCumulativitySpec.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateDirectInductiveCheck TemplateDirectInductiveCorrectness
  TemplateDirectKernelEnvironment TemplateDirectEnvCheck TemplateDirectArityTests
  TemplateDirectDeclarationTests TemplateDirectBlockConstructors TemplateConstructorReadback
  TemplateStagedEnvironment TemplateConversion TemplateDirectCheck.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Definition inductive_test_kn := declaration_test_kn "direct_inductive".
Definition inductive_test_guard : direct_staged_guard := fun _ _ _ _ _ _ _ => false.
Definition inductive_test_ref i := Ast.tInd (mkInd inductive_test_kn i) [].
Definition inductive_test_ctor ninds i args :=
  direct_abstract_constructor inductive_test_kn ninds 0 []
    {| Ast.Env.cstr_name := "make"; Ast.Env.cstr_args := args; Ast.Env.cstr_indices := [];
       Ast.Env.cstr_type := TemplateConstructorReadback.template_constructor_type inductive_test_kn i [] [] args [];
       Ast.Env.cstr_arity := template_assumptions args |}.
Definition inductive_test_body_sort s (args : Ast.Env.context) ctors projs : Ast.Env.one_inductive_body :=
  {| Ast.Env.ind_name := "direct"; Ast.Env.ind_indices := [];
     Ast.Env.ind_sort := s; Ast.Env.ind_type := Ast.tSort s;
     Ast.Env.ind_kelim := IntoAny; Ast.Env.ind_ctors := ctors; Ast.Env.ind_projs := projs;
     Ast.Env.ind_relevance := Relevant |}.
Definition inductive_test_body := inductive_test_body_sort Sort.type0.
Definition inductive_test_nullary := inductive_test_body [] [inductive_test_ctor 1 0 []] [].
Definition inductive_test_recursive_args := [Ast.Env.vass declaration_test_name (inductive_test_ref 0)].
Definition inductive_test_recursive := inductive_test_body []
  [inductive_test_ctor 1 0 []; inductive_test_ctor 1 0 inductive_test_recursive_args] [].
Definition inductive_test_negative_args := [Ast.Env.vass declaration_test_name
  (Ast.tProd declaration_test_name (inductive_test_ref 0) (inductive_test_ref 0))].
Definition inductive_test_negative := inductive_test_body [] [inductive_test_ctor 1 0 inductive_test_negative_args] [].
Definition inductive_test_mutual := [
  inductive_test_body [] [inductive_test_ctor 2 0 [Ast.Env.vass declaration_test_name (inductive_test_ref 1)]] [];
  inductive_test_body [] [inductive_test_ctor 2 1 [Ast.Env.vass declaration_test_name (inductive_test_ref 0)]] []].
Definition inductive_test_field_name := {| binder_name := nNamed "field"; binder_relevance := Relevant |}.
Definition inductive_test_record := inductive_test_body_sort (Sort.super Sort.sProp) []
  [inductive_test_ctor 1 0 [Ast.Env.vass inductive_test_field_name (Ast.tSort Sort.sProp)]]
  [{| Ast.Env.proj_name := "field"; Ast.Env.proj_relevance := Relevant; Ast.Env.proj_type := Ast.tSort Sort.sProp |}].
Definition inductive_test_block bodies := arity_test_block [] 0 bodies.
Definition inductive_test_environment declarations :=
  direct_prefix declaration_test_univs Retroknowledge.empty declarations.
Definition inductive_test_user_constant : Ast.Env.constant_body :=
  {| Ast.Env.cst_type := inductive_test_ref 0;
     Ast.Env.cst_body := Some (Ast.tConstruct (mkInd inductive_test_kn 0) 0 []);
     Ast.Env.cst_universes := Monomorphic_ctx;
     Ast.Env.cst_relevance := Relevant;
     Ast.Env.cst_quot := None |}.

Example direct_mutual_rejects_missing_raw_body ds levels constraints sort guard kn signature i body :
  direct_inductive_bodies ds levels constraints MetaRocq.Common.Environment.Retroknowledge.empty sort guard kn signature i [body] [] ↦ None.
Proof. apply hasdef_ret. Qed.
Example direct_mutual_rejects_extra_raw_body ds levels constraints sort guard kn signature i raw :
  direct_inductive_bodies ds levels constraints MetaRocq.Common.Environment.Retroknowledge.empty sort guard kn signature i [] [raw] ↦ None.
Proof. apply hasdef_ret. Qed.

(** Public entry points for extraction. The certificate remains a proof
    argument of the public checker; extraction erases it. These fixtures
    contain no recursive term blocks, so their Template guard rejects all
    such blocks. The sort flag selects ordinary Prop, used by the record
    fixture, rather than SProp. *)
Definition inductive_test_kernel_guard : GuardChecker :=
  {| PCUICGuard.guard := fun _ _ _ _ => False;
     PCUICGuard.guard_obligations := fun _ _ => nil |}.
Definition inductive_test_template_guard : TemplateGuardChecker :=
  {| TemplateGuardSpecification.template_guard := inductive_test_guard |}.
Definition inductive_test_run_environment :=
  @check_template_kernel_environment inductive_test_kernel_guard
    inductive_test_template_guard false.
Definition inductive_test_run bodies :=
  inductive_test_run_environment (inductive_test_environment
    [(inductive_test_kn, Ast.Env.InductiveDecl (inductive_test_block bodies))]).
