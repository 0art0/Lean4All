(* Distributed under the terms of the MIT license. *)
(** Context-aware constructor abstraction. Each visit classifies the source
    before selecting a reduction or traversing children. SProp proofs are
    opaque leaves: preserve an owner-free proof, otherwise reject it without
    reducing it. Uniform parameters use typed conversion.

    The typed exhaustive worker uses this implementation and its typed
    candidate fallback. The certified declaration API still requires migration
    of the PCUIC abstraction relation and its reflection proof.

    Recursive calls keep the ORIGINAL binder domains in their contexts:
    abstraction outputs may contain fresh symbolic markers, which are not
    declarations in the inference environment. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivity
 TemplateNestedPositivityTypedUniform TemplateNestedPositivityAbstractionCandidates
 TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts TemplateDirectPositivity
 PartialFixpoint PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".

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
Definition nested_typed_abstraction_nonproof declarations
 (run:forall q,partial(template_split_response q))owner marker u nrec Γ parameters t:
 orec nested_typed_abstraction_request nested_typed_abstraction_response(option Ast.term):=
 if nested_template_abstraction_shortcut owner parameters t then o_ret(Some t)else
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
       if eqb ind owner && eqb v u && forallb(template_no_ind_occ owner.(inductive_mind))args then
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
Definition nested_typed_abstraction_body declarations
 (run:forall q,partial(template_split_response q))owner marker u nrec
 (request:nested_typed_abstraction_request):
 orec nested_typed_abstraction_request nested_typed_abstraction_response
   (nested_typed_abstraction_response request):=
 let '(Γ,(parameters,t)):=request in
 orec_bind(o_lift(nested_source_sort_with run Γ t))(fun sorted=>
 match sorted with
 | Some sSProp=>o_ret(if template_no_ind_occ owner.(inductive_mind)t then Some t else None)
 | Some _=>nested_typed_abstraction_nonproof declarations run owner marker u nrec Γ parameters t
 | None=>o_ret None
 end).
Definition nested_typed_abstraction declarations run owner marker u nrec Γ parameters t:=
 computational_pfix(nested_typed_abstraction_body declarations run owner marker u nrec)(Γ,(parameters,t)).

(** A classified proof makes no recursive abstraction call and no selected
    reduction step, regardless of its computational behavior. *)
Theorem nested_typed_abstraction_proof_leaf declarations run owner marker u nrec Γ parameters t
 (classified:nested_source_sort_with run Γ t ↦ Some sSProp):
 nested_typed_abstraction declarations run owner marker u nrec Γ parameters t ↦
 (if template_no_ind_occ owner.(inductive_mind)t then Some t else None).
Proof.
 apply computational_pfix_graph_iff,orec_returns_graph.
 cbn[nested_typed_abstraction_body]. eapply orec_returns_bind.
 - apply nested_candidate_lift_returns. exact classified.
 - constructor.
Qed.
