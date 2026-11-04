(* Distributed under the terms of the MIT license. *)
(** Shared executable uniformity primitives. This module is below both the
    direct and nested declaration checkers; semantic reflection belongs in
    their proof modules. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.Template Require Import Ast AstUtils TemplateBasicAst.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivity
 TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts
 TemplateConversionBackend TemplateDirectConversionModel PartialFixpoint.
From Partial Require Import Util Partial PFix.
Local Open Scope type_scope.

Fixpoint nested_typed_uniform_with
 (run:forall q,partial(template_split_response q)) Γ
 (args parameters:list Ast.term):partial(option bool):=
 match args,parameters with
 | [],[]=>p_ret(Some true)
 | arg::args,expected::parameters=>
   p_bind(infer_template_conversion_with run Γ arg expected)(fun same=>
    match same with
    | Some true=>nested_typed_uniform_with run Γ args parameters
    | _=>p_ret same
    end)
 | _,_=>p_ret(Some false)
 end.


Definition nested_source_sort_with(run:forall q,partial(template_split_response q)) Γ t:=
 p_bind(run(split_local(request_infer Γ t)))(fun inferred=>
 match inferred with
 | Some A=>run(split_local(request_sort Γ A))
 | None=>p_ret None
 end).
Definition nested_typed_abstraction_request:=Ast.Env.context*(list Ast.term*Ast.term).
Definition nested_typed_abstraction_response(_:nested_typed_abstraction_request):=option Ast.term.
Definition nested_typed_abstraction_call {C} Γ parameters t
 (next:option Ast.term->orec nested_typed_abstraction_request nested_typed_abstraction_response C):=
 @o_rec nested_typed_abstraction_request nested_typed_abstraction_response C(Γ,(parameters,t))next.
Fixpoint nested_typed_abstraction_args Γ parameters args:
 orec nested_typed_abstraction_request nested_typed_abstraction_response(option(list Ast.term)):=
 match args with
 | []=>o_ret(Some [])
 | t::args=>nested_typed_abstraction_call Γ parameters t(fun result=>
   match result with
   | None=>o_ret None
   | Some t=>orec_bind(nested_typed_abstraction_args Γ parameters args)
     (fun results=>o_ret(option_map(cons t)results))
   end)
 end.

(** Expand parameter definitions in every retained assumption's type, matching
    the let expansion used to construct the original constructor source. *)
Fixpoint nested_typed_parameter_context(params:Ast.Env.context):Ast.Env.context:=
 match params with
 | []=>[]
 | d::params=>match d.(TemplateBasicAst.decl_body)with
   | Some _=>nested_typed_parameter_context params
   | None=>TemplateBasicAst.mkdecl d.(TemplateBasicAst.decl_name)None(template_expand_lets params d.(TemplateBasicAst.decl_type))::
     nested_typed_parameter_context params
   end
 end.
(** The reader needs the prefix's primitive registrations as well as its
    constraints. Quotient names are read from the translated declarations. *)
Record nested_positivity_environment := {
 nested_global_constraints : UnivConstraintSet.t;
 nested_retroknowledge : Retroknowledge.t
}.
Definition nested_positivity_environment_of (Σ : PCUICEnvironment.global_env) :=
 {| nested_global_constraints := global_constraints Σ;
    nested_retroknowledge := Σ.(PCUICEnvironment.retroknowledge) |}.
Definition nested_typed_container_reader declarations environment(md:Ast.Env.mutual_inductive_body):=
 let universes:=template_environment_universes(UnivConstraintSet.union
   (constraints_of_udecl md.(Ast.Env.ind_universes)) environment.(nested_global_constraints))
   environment.(nested_retroknowledge) (template_quot_names_of declarations) in
 @template_backend_run declarations universes(template_completed_backend declarations universes).
