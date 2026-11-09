(** Real quoted declarations plus deliberately invalid count annotations. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Loader Ast.
From MetaRocq.SafeChecker Require Import TemplateNestedKernelTests TemplateDirectKernelEnvironment
  TemplateNestedKernel TemplateDirectInductiveTests TemplateDirectArityTests
  TemplateGuardSpecification.

Inductive uniform_phantom (A:Set):Set:=uniform_phantom_intro.
Inductive uniform_hidden (F:Set->Set):Set:=
 | uniform_hidden_intro:uniform_phantom(F(uniform_hidden F))->uniform_hidden F.
Inductive uniform_nonuniform (A B:Set):Set:=
 | uniform_stop:uniform_nonuniform A B
 | uniform_step:uniform_nonuniform A nat->uniform_nonuniform A B.
MetaRocq Quote Recursively Definition uniform_hidden_quoted:=uniform_hidden.
MetaRocq Quote Recursively Definition uniform_nonuniform_quoted:=uniform_nonuniform.
Definition uniform_hidden_environment:=uniform_hidden_quoted.1.
Definition uniform_nonuniform_environment:=uniform_nonuniform_quoted.1.
Definition uniform_annotate count (md:Ast.Env.mutual_inductive_body):Ast.Env.mutual_inductive_body:=
 {|Ast.Env.ind_finite:=md.(Ast.Env.ind_finite);Ast.Env.ind_npars:=md.(Ast.Env.ind_npars);
   Ast.Env.ind_npars_rec:=count;Ast.Env.ind_params:=md.(Ast.Env.ind_params);
   Ast.Env.ind_bodies:=md.(Ast.Env.ind_bodies);Ast.Env.ind_universes:=md.(Ast.Env.ind_universes);
   Ast.Env.ind_variance:=md.(Ast.Env.ind_variance)|}.
Definition uniform_first_count count (env:Ast.Env.global_env):Ast.Env.global_env:=
 {|Ast.Env.universes:=env.(Ast.Env.universes);Ast.Env.retroknowledge:=env.(Ast.Env.retroknowledge);
   Ast.Env.declarations:=match env.(Ast.Env.declarations)with
    |(kn,Ast.Env.InductiveDecl md)::rest=>(kn,Ast.Env.InductiveDecl(uniform_annotate count md))::rest
    |ds=>ds end|}.
Definition uniform_wrong_count:=uniform_first_count 2 uniform_nonuniform_environment.
Definition uniform_out_of_bounds:=uniform_first_count 3 uniform_nonuniform_environment.
Definition uniform_zero_count:=uniform_first_count 0 uniform_nonuniform_environment.
Definition uniform_direct_run:=@run_template_kernel_environment inductive_test_template_guard false.
Definition uniform_nested_run:=@run_template_nested_kernel_environment inductive_test_template_guard false.
Definition uniform_conservative_box:=inductive_test_environment
 [(nested_env_box_kn,Ast.Env.InductiveDecl(uniform_annotate 0 nested_env_box_block))].
Definition uniform_limited_nesting:=inductive_test_environment
 [(nested_env_tree_kn,Ast.Env.InductiveDecl(arity_test_block [] 0
   [nested_env_tree_body 1 0(nested_env_box(nested_env_self 0))]));
  (nested_env_box_kn,Ast.Env.InductiveDecl(uniform_annotate 0 nested_env_box_block))].
Definition uniform_nested_core_run:=nested_kernel_environment false
 (template_recursive_guard (tgc:=inductive_test_template_guard)) TemplateNestedPositivityLinks.template_nested_positivity_check.
Definition uniform_direct_core_run:=@TemplateDirectKernelEnvironment.direct_base_kernel_environment
 false (template_recursive_guard (tgc:=inductive_test_template_guard)).
