(* Distributed under the terms of the MIT license. *)
(** Native execution of the context-aware exhaustive entry point on the
    existing fixtures. The explicit definedness argument erases at extraction;
    these runs do not assert universal termination. Block fixtures exercise the
    Boolean API whose comparison-positivity soundness is proved separately. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import Universes.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivity
 TemplateNestedPositivityTypedExhaustive TemplateNestedPositivityExhaustiveTests
 TemplateNestedPositivityTypedCorrectness.
From Partial Require Import Util Partial PFix.
Definition nte_compute(input:ne_input):partial bool:=
 let '(declarations,(kn,(instance,(arities,request)))):=input in
 match request with
 |nt_argument heads bound rec depth t=>template_nested_typed_exhaustive declarations {| nested_global_constraints := UnivConstraintSet.empty; nested_retroknowledge := MetaRocq.Common.Environment.Retroknowledge.empty |} kn instance arities
   (nt_argument heads bound rec depth t)
 |nt_constructor heads bound rec depth head u reduce t=>template_nested_typed_exhaustive declarations {| nested_global_constraints := UnivConstraintSet.empty; nested_retroknowledge := MetaRocq.Common.Environment.Retroknowledge.empty |} kn instance arities
   (nt_constructor heads bound rec depth head u reduce t)
 |_=>p_ret false end.
Definition nte_run input(terminates:defined(nte_compute input)):bool:=value(nte_compute input)terminates.

From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateNestedKernelEnvironmentTests.
(** The older reduction-only fixture list deliberately omits some referenced
    declarations. Keep its complete list/phantom cases here; use the complete
    block fixtures below for the typed reader's remaining integration tests. *)
Definition nte_cases:=firstn 4 ne_cases.
Definition nte_block_compute(env:Ast.Env.global_env):partial bool:=
 match env.(Ast.Env.declarations)with
 |(kn,Ast.Env.InductiveDecl md)::declarations=>
   template_nested_typed_positive_block declarations {| nested_global_constraints := UnivConstraintSet.empty; nested_retroknowledge := MetaRocq.Common.Environment.Retroknowledge.empty |} kn md
 |_=>p_ret false end.
Definition nte_block_run env(terminates:defined(nte_block_compute env)):bool.
Proof.
 unfold nte_block_compute in terminates.
 destruct env.(Ast.Env.declarations)as[|[kn [constant|md]]declarations].
 - exact false.
 - exact false.
 - exact(check_template_nested_typed_positive_block declarations {| nested_global_constraints := UnivConstraintSet.empty; nested_retroknowledge := MetaRocq.Common.Environment.Retroknowledge.empty |} kn md terminates).
Defined.
Definition nte_block_cases:=[(nested_env_positive,true);(nested_env_repeated,true);
 (nested_env_negative,false);(nested_env_mutual,true)].
