(* Distributed under the terms of the MIT license. *)
(** Executable integration of typed abstraction and its typed fallback into
    exhaustive nested positivity. Container guards and inspection are shared
    with [TemplateNestedPositivityExhaustive]. Original constructor sources
    are read in the container's parameter context and abstract universes.

    The certified declaration checker uses this partial entry point. Accepted
    executions satisfy comparison-based constructor positivity; completed
    executions also preserve rejection. General definedness remains separate. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst PCUICAnnotatedSmash PCUICSigmaCalculus.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateIndCheck TemplateConversion TemplateConversionTwoContexts TemplateConversionBackend TemplateDirectConversionModel
 TemplateNestedPositivity TemplateNestedPositivityExhaustive TemplateNestedPositivityTypedCandidates
 PartialFixpoint PartialFixpointGraph TemplateConversionFoundations.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.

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
Definition nested_positivity_environment_of (Σ : global_env) :=
 {| nested_global_constraints := global_constraints Σ;
    nested_retroknowledge := Σ.(retroknowledge) |}.
Definition nested_typed_container_reader declarations environment(md:Ast.Env.mutual_inductive_body):=
 let universes:=template_environment_universes(UnivConstraintSet.union
   (constraints_of_udecl md.(Ast.Env.ind_universes)) environment.(nested_global_constraints))
   environment.(nested_retroknowledge) (template_quot_names_of declarations) in
 @template_backend_run declarations universes(template_completed_backend declarations universes).
(** Keep the same abstract universe declaration and registered primitives as
    the certified source reader. *)
Lemma nested_typed_container_reader_environment declarations (Σ:global_env) md
 (translated:trans_global_decls Σ.(PCUICEnvironment.declarations)=Some declarations):
 nested_typed_container_reader declarations(nested_positivity_environment_of Σ)md =
 template_split_run declarations(template_universes(Σ,md.(Ast.Env.ind_universes))).
Proof.
 unfold nested_typed_container_reader, nested_positivity_environment_of, template_universes.
 now rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated).
Qed.
Definition nested_typed_constructor_search declarations global_constraints:nested_constructor_search:=
 fun ind marker md nrec formal source check=>
 nested_typed_candidate_preferred declarations(nested_typed_container_reader declarations global_constraints md)
   ind marker(nested_template_instance md)nrec(nested_typed_parameter_context md.(Ast.Env.ind_params))
   formal source check.
Definition nested_typed_exhaustive_body declarations global_constraints kn instance arities:
 forall request:nested_template_request,orec nested_template_request nested_template_response(nested_template_response request):=
 let declared:=nested_declared_set declarations in fun request=>
 match request as q return orec nested_template_request nested_template_response(nested_template_response q)with
 |nt_argument heads bound rec depth t=>nested_exhaustive_argument_body_with declarations declared kn instance arities
   (nested_typed_constructor_search declarations global_constraints)heads bound rec depth t
 |nt_constructor heads bound rec depth head u reduce t=>nested_template_constructor_body declarations declared kn heads bound rec depth head u reduce t
 |nt_fresh candidate heads args sources=>nested_template_fresh_body declarations kn candidate heads args sources
 (* Typed abstraction/uniformity run through the context-aware provider; these
    obsolete, context-free request variants cannot call the raw helpers. *)
 |nt_abstract _ _ _ _ _ _=>o_ret None
 |nt_uniform _ _=>o_ret false
 end.
Definition template_nested_typed_exhaustive declarations global_constraints kn instance arities:=
 computational_pfix(nested_typed_exhaustive_body declarations global_constraints kn instance arities).
Definition template_nested_typed_exhaustive_constructor declarations global_constraints kn instance arities i t:=
 template_nested_typed_exhaustive declarations global_constraints kn instance arities
   (nt_constructor [] None [] 0(mkInd kn i)instance false t).
Fixpoint nested_typed_exhaustive_check_constructors declarations global_constraints kn md arities i
 (constructors:list Ast.Env.constructor_body):partial bool:=
 match constructors with
 |[]=>p_ret true
 |cd::constructors=>p_bind(template_nested_typed_exhaustive_constructor declarations global_constraints kn
   (nested_template_instance md)arities i(name_inductive_block kn #|md.(Ast.Env.ind_bodies)| 0
     (nested_template_instance md)cd.(Ast.Env.cstr_type)))(fun accepted=>
   if accepted then nested_typed_exhaustive_check_constructors declarations global_constraints kn md arities i constructors
   else p_ret false)
 end.
Fixpoint nested_typed_exhaustive_check_bodies declarations global_constraints kn md arities i
 (bodies:list Ast.Env.one_inductive_body):partial bool:=
 match bodies with
 |[]=>p_ret true
 |body::bodies=>p_bind(nested_typed_exhaustive_check_constructors declarations global_constraints kn md arities i
   body.(Ast.Env.ind_ctors))(fun accepted=>if accepted then
     nested_typed_exhaustive_check_bodies declarations global_constraints kn md arities(S i)bodies
   else p_ret false)
 end.
Definition template_nested_typed_positive_block declarations global_constraints kn(md:Ast.Env.mutual_inductive_body):=
 nested_typed_exhaustive_check_bodies declarations global_constraints kn md
   (map(fun body=>(md.(Ast.Env.ind_npars)+template_assumptions body.(Ast.Env.ind_indices))%nat)md.(Ast.Env.ind_bodies))0 md.(Ast.Env.ind_bodies).

Import TemplateConversionTranslation TemplateConversionContexts.
Lemma nested_typed_parameter_context_trans Γ:
 nested_typed_parameter_context(trans_local Γ)=trans_local(smash_context [] Γ).
Proof.
 induction Γ as[|[na[b|]A s]Γ ih].
 - reflexivity.
 - cbn[trans_local trans_decl nested_typed_parameter_context smash_context]. exact ih.
 - cbn[trans_local trans_decl nested_typed_parameter_context smash_context].
   rw smash_context_acc_vass.
   change(TemplateBasicAst.mkdecl na None(template_expand_lets(trans_local Γ)(trans A))::
     nested_typed_parameter_context(trans_local Γ)=
     TemplateBasicAst.mkdecl na None(trans(expand_lets Γ A))::trans_local(smash_context [] Γ)).
   rw trans_expand_lets ih. reflexivity.
Qed.
