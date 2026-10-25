(* Distributed under the terms of the MIT license. *)
(** Native end-to-end regressions for declaration and environment checking.
    These exercise the extracted API; they do not assert global termination. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateNestedKernelEnvironment TemplateDirectInductiveTests
 TemplateDirectArityTests TemplateDirectDeclarationTests TemplateDirectBlockConstructors
 TemplateConstructorReadback TemplateConversion TemplateDirectEnvCheck.

Definition nested_env_box_kn := declaration_test_kn "nested_box".
Definition nested_env_tree_kn := declaration_test_kn "nested_tree".
Definition nested_env_box t := Ast.mkApps (Ast.tInd(mkInd nested_env_box_kn 0) []) [t].
Definition nested_env_self i := Ast.tInd(mkInd nested_env_tree_kn i) [].
Definition nested_env_ctor kn ninds i params fields :=
 direct_abstract_constructor kn ninds #|params| []
   {| Ast.Env.cstr_name:="make"; Ast.Env.cstr_args:=fields; Ast.Env.cstr_indices:=[];
      Ast.Env.cstr_type:=TemplateConstructorReadback.template_constructor_type kn i [] params fields [];
      Ast.Env.cstr_arity:=template_assumptions fields |}.
Definition nested_env_body params ctors : Ast.Env.one_inductive_body :=
 {| Ast.Env.ind_name:="nested"; Ast.Env.ind_indices:=[]; Ast.Env.ind_sort:=Sort.type0;
    Ast.Env.ind_type:=template_products params (Ast.tSort Sort.type0);
    Ast.Env.ind_kelim:=IntoAny; Ast.Env.ind_ctors:=ctors; Ast.Env.ind_projs:=[];
    Ast.Env.ind_relevance:=Relevant |}.
Definition nested_env_box_block := arity_test_block arity_test_param 1
 [nested_env_body arity_test_param [nested_env_ctor nested_env_box_kn 1 0 arity_test_param
   [Ast.Env.vass declaration_test_name (Ast.tRel 0)]]].
Definition nested_env_tree_body ninds i field := nested_env_body []
 [nested_env_ctor nested_env_tree_kn ninds i [] [Ast.Env.vass declaration_test_name field]].
Definition nested_env_with bodies := inductive_test_environment
 [(nested_env_tree_kn,Ast.Env.InductiveDecl(arity_test_block [] 0 bodies));
  (nested_env_box_kn,Ast.Env.InductiveDecl nested_env_box_block)].
Definition nested_env_positive := nested_env_with
 [nested_env_tree_body 1 0 (nested_env_box(nested_env_self 0))].
Definition nested_env_repeated := nested_env_with
 [nested_env_tree_body 1 0 (nested_env_box(nested_env_box(nested_env_self 0)))].
Definition nested_env_negative := nested_env_with
 [nested_env_tree_body 1 0 (nested_env_box(Ast.tProd declaration_test_name (nested_env_self 0) (nested_env_self 0)))].
Definition nested_env_bad_type := nested_env_with
 [nested_env_tree_body 1 0 (Ast.mkApps (Ast.tInd(mkInd nested_env_box_kn 0) []) [])].
Definition nested_env_mutual := nested_env_with
 [nested_env_tree_body 2 0 (nested_env_box(nested_env_self 1));
  nested_env_tree_body 2 1 (nested_env_box(nested_env_self 0))].
Definition nested_env_run := @check_template_nested_kernel_environment
 inductive_test_kernel_guard inductive_test_template_guard false.
