(* Distributed under the terms of the MIT license. *)
(** Check original constructor sources at the declaration's recorded prefix.
    The traversal admits every member of the mutual block, keeps original
    binder domains, compares parameters by typed conversion, and treats SProp
    proofs as opaque leaves. It never specializes actual container parameters. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateUniformityPrimitives TemplateNestedPositivity
 TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts
 TemplateStagedEnvironment TemplateStagedConversion TemplateIndCheck TemplateConstructorReadback TemplateDirectPositivity PartialFixpoint PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".

(** A source-only certificate can keep any owner-free term. Unlike opening,
    there is no instantiated positivity payload that requires its traversal. *)
Definition declaration_uniform_nonproof declarations
 (run:forall q,partial(template_split_response q))owner marker u members nrec Γ parameters t:
 orec nested_typed_abstraction_request nested_typed_abstraction_response(option Ast.term):=
 if template_no_ind_occ owner.(inductive_mind) t then o_ret(Some t)else
 match t with
 | Ast.tProd na A B=>
   nested_typed_abstraction_call Γ parameters A(fun a=>
   match a with None=>o_ret None|Some a=>
   nested_typed_abstraction_call(mkdecl na None A::Γ)(map(Ast.lift 1 0)parameters)B
     (fun b=>o_ret(option_map(Ast.tProd na a)b))end)
 | Ast.tLambda na A b=>
   nested_typed_abstraction_call Γ parameters A(fun a=>
   match a with None=>o_ret None|Some a=>
   nested_typed_abstraction_call(mkdecl na None A::Γ)(map(Ast.lift 1 0)parameters)b
     (fun b=>o_ret(option_map(Ast.tLambda na a)b))end)
 | _=>let '(head,args):=AstUtils.decompose_app t in
   match head with
   | Ast.tInd ind v=>
     if eqb ind.(inductive_mind)owner.(inductive_mind)then
       if Nat.ltb ind.(inductive_ind) members && eqb v u && forallb(template_no_ind_occ owner.(inductive_mind))args then
         orec_bind(o_lift(nested_typed_uniform_with run Γ(firstn nrec args)parameters))(fun uniform=>
           o_ret(match uniform with
           | Some true=>Some(Ast.mkApps(Ast.tInd marker u)(skipn nrec args))
           | _=>None end))
       else o_ret None
     else orec_bind(nested_typed_abstraction_args Γ parameters args)
       (fun args=>o_ret(option_map(Ast.mkApps(Ast.tInd ind v))args))
   | _=>match direct_positivity_reduct declarations t with
     | Some reduct=>nested_typed_abstraction_call Γ parameters reduct o_ret
     | None=>o_ret(if template_no_ind_occ owner.(inductive_mind)t then Some t else None)
     end
   end
 end.
Definition declaration_uniform_body declarations
 (run:forall q,partial(template_split_response q))owner marker u members nrec
 (request:nested_typed_abstraction_request):
 orec nested_typed_abstraction_request nested_typed_abstraction_response
   (nested_typed_abstraction_response request):=
 let '(Γ,(parameters,t)):=request in
 orec_bind(o_lift(nested_source_sort_with run Γ t))(fun sorted=>
 match sorted with
 | Some sSProp=>o_ret(if template_no_ind_occ owner.(inductive_mind)t then Some t else None)
 | Some _=>declaration_uniform_nonproof declarations run owner marker u members nrec Γ parameters t
 | None=>o_ret None
 end).
Definition declaration_uniform_abstraction declarations run owner marker u members nrec Γ parameters t:=
 computational_pfix(declaration_uniform_body declarations run owner marker u members nrec)(Γ,(parameters,t)).


(** The source helper used for nested opening is singleton-specific. Declaration
    checking must name references using the size of the entire mutual block. *)
Definition declaration_uniform_source kn md i (cd : Ast.Env.constructor_body) :=
 let u := nested_template_instance md in
 let params := md.(Ast.Env.ind_params) in
 let members := #|md.(Ast.Env.ind_bodies)| in
 let fields := name_block_context kn members #|params| u cd.(Ast.Env.cstr_args) in
 let indices := map (name_inductive_block kn members (#|params| + #|fields|) u)
   cd.(Ast.Env.cstr_indices) in
 template_expand_lets params (template_products fields
   (Ast.mkApps (Ast.tInd (mkInd kn i) u) (template_variables params #|fields| ++ indices))).

Definition declaration_uniform_constructor declarations environment kn md i cd : partial bool :=
 if Nat.leb md.(Ast.Env.ind_npars_rec) md.(Ast.Env.ind_npars) then
 let nrec := md.(Ast.Env.ind_npars_rec) in
 let staged := stage_arities declarations kn (completed_mutual_signature md) in
 let source_declarations := staged_completed_view staged in
 let universes := template_environment_universes
   (UnivConstraintSet.union (constraints_of_udecl md.(Ast.Env.ind_universes))
     environment.(nested_global_constraints)) environment.(nested_retroknowledge)
     (staged_quot_names_of staged) in
 let run := staged_split_run staged universes in
 let parameters := firstn nrec (map Ast.tRel (List.rev (seq 0 md.(Ast.Env.ind_npars)))) in
 p_bind (declaration_uniform_abstraction source_declarations run (mkInd kn i) (mkInd kn i)
   (nested_template_instance md) #|md.(Ast.Env.ind_bodies)| nrec
   (nested_typed_parameter_context md.(Ast.Env.ind_params)) parameters
   (declaration_uniform_source kn md i cd))
   (fun result => p_ret (match result with Some _ => true | None => false end))
 else p_ret false.

Fixpoint declaration_uniform_constructors declarations environment kn md i constructors : partial bool :=
 match constructors with
 | [] => p_ret (Nat.leb md.(Ast.Env.ind_npars_rec) md.(Ast.Env.ind_npars))
 | cd :: rest => p_bind (declaration_uniform_constructor declarations environment kn md i cd)
   (fun accepted => if accepted then
     declaration_uniform_constructors declarations environment kn md i rest
     else p_ret false)
 end.
