(* Distributed under the terms of the MIT license. *)
(** Shared executable uniformity primitives. This module is below both the
    direct and nested declaration checkers; semantic reflection belongs in
    their proof modules. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.Template Require Import Ast AstUtils TemplateBasicAst.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityChecker TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts TemplateConversionBackend TemplateDirectConversionModel.
From MetaRocq.Utils Require Import PartialFixpoint.
From Partial Require Import Util Partial PFix.
From Stdlib Require Extraction.
Local Open Scope type_scope.

(** Source requests and parameter comparison have different operational
    policies. Source reads retain their backend graph; comparisons use the
    production conversion engine. *)
Record nested_typed_reader := {
 nested_source_run : forall q, partial (template_split_response q);
 nested_parameter_compare : Ast.Env.context -> Ast.term -> Ast.term -> partial (option bool)
}.
Coercion nested_source_run : nested_typed_reader >-> Funclass.

Definition nested_reference_reader (run : forall q, partial (template_split_response q)) :=
 {| nested_source_run := run;
    nested_parameter_compare := infer_template_conversion_with run |}.
Definition nested_backend_reader declarations universes
 `{backend : template_split_backend declarations universes} :=
 {| nested_source_run := @template_backend_run declarations universes backend;
    nested_parameter_compare := @infer_template_backend_conversion declarations universes backend |}.
Definition nested_completed_reader declarations universes :=
 @nested_backend_reader declarations universes (template_completed_backend declarations universes).
Definition nested_staged_reader staged universes :=
 @nested_backend_reader (TemplateStaged.staged_completed_view staged) universes
   (TemplateStaged.staged_split_backend staged universes).

Fixpoint nested_typed_uniform_with
 (run:nested_typed_reader) Γ
 (args parameters:list Ast.term):partial(option bool):=
 match args,parameters with
 | [],[]=>p_ret(Some true)
 | arg::args,expected::parameters=>
   p_bind(nested_parameter_compare run Γ arg expected)(fun same=>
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
 @nested_backend_reader declarations universes(template_completed_backend declarations universes).

(** [nested_memo f] is [f]. Extraction realises it as a pure memoisation of
    the thunk, so that a prepared universe model is computed at most once per
    checker run and only when a container read needs it. *)
Definition nested_memo {A} (f:unit->A):unit->A:=f.
Extract Constant nested_memo =>
 "(fun f -> let cell = ref None in fun u -> match !cell with Some v -> v | None -> let v = f u in cell := Some v; v)".

(** The universes a container reads with depend only on its universe
    declaration. A checker run keeps one memoised model for the monomorphic
    declaration and one for each polymorphic inductive of the environment, and
    shares this cache across every container read;
    [nested_typed_container_reader_shared_eq] shows the cached reader is the
    reader above. *)
Definition nested_typed_udecl_universes declarations environment(udecl:universes_decl):=
 template_environment_universes(UnivConstraintSet.union
   (constraints_of_udecl udecl) environment.(nested_global_constraints))
   environment.(nested_retroknowledge) (template_quot_names_of declarations).
Fixpoint nested_typed_polymorphic_udecls(declarations:Ast.Env.global_declarations):list universes_decl:=
 match declarations with
 | []=>[]
 | (_,Ast.Env.InductiveDecl md)::declarations=>
   match md.(Ast.Env.ind_universes) with
   | Monomorphic_ctx=>nested_typed_polymorphic_udecls declarations
   | Polymorphic_ctx _ as udecl=>udecl::nested_typed_polymorphic_udecls declarations end
 | _::declarations=>nested_typed_polymorphic_udecls declarations end.
Definition nested_typed_universe_cache declarations environment:=
 map(fun udecl=>(udecl,nested_memo(fun _=>nested_typed_udecl_universes declarations environment udecl)))
   (Monomorphic_ctx::nested_typed_polymorphic_udecls declarations).
Fixpoint nested_typed_universe_lookup(udecl:universes_decl)
 (cache:list(universes_decl*(unit->template_universe_comparison))):option(unit->template_universe_comparison):=
 match cache with
 | []=>None
 | (key,universes)::cache=>if eqb udecl key then Some universes else nested_typed_universe_lookup udecl cache end.
Definition nested_typed_container_reader_shared declarations environment shared
 (md:Ast.Env.mutual_inductive_body):=
 match nested_typed_universe_lookup md.(Ast.Env.ind_universes) shared with
 | Some prepared=>let universes:=prepared tt in
   @nested_backend_reader declarations universes(template_completed_backend declarations universes)
 | None=>nested_typed_container_reader declarations environment md end.
Lemma nested_typed_universe_lookup_cache declarations environment udecls udecl prepared:
 nested_typed_universe_lookup udecl
   (map(fun udecl=>(udecl,nested_memo(fun _=>nested_typed_udecl_universes declarations environment udecl)))udecls)
   = Some prepared ->
 prepared tt = nested_typed_udecl_universes declarations environment udecl.
Proof.
 induction udecls as [|key udecls ih];cbn;[discriminate|].
 destruct (eqb_spec udecl key) as [->|_];[now intros [= <-]|exact ih].
Qed.
Lemma nested_typed_container_reader_shared_eq declarations environment md:
 nested_typed_container_reader_shared declarations environment
   (nested_typed_universe_cache declarations environment) md =
 nested_typed_container_reader declarations environment md.
Proof.
 unfold nested_typed_container_reader_shared, nested_typed_universe_cache.
 destruct nested_typed_universe_lookup as [prepared|] eqn:found;[|reflexivity].
 apply nested_typed_universe_lookup_cache in found. cbv zeta. now rewrite found.
Qed.
