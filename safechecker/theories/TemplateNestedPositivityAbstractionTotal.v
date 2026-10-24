(* Distributed under the terms of the MIT license. *)
(** Abstraction terminates on sources accessible under head reduction and the
    computational children it visits. This is a proof-only normalization
    premise; no bound is passed to the worker. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateDirectPositivity TemplateNestedPositivity
 TemplateNestedPositivityUniform PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.

Inductive nested_abstraction_descent declarations : Ast.term -> Ast.term -> Prop :=
| nad_product_domain na A B : nested_abstraction_descent declarations A (Ast.tProd na A B)
| nad_product_body na A B : nested_abstraction_descent declarations B (Ast.tProd na A B)
| nad_lambda_domain na A B : nested_abstraction_descent declarations A (Ast.tLambda na A B)
| nad_lambda_body na A B : nested_abstraction_descent declarations B (Ast.tLambda na A B)
| nad_argument t ind u args arg : AstUtils.decompose_app t=(Ast.tInd ind u,args) ->
 In arg args -> nested_abstraction_descent declarations arg t
| nad_reduction t next : direct_positivity_reduct declarations t=Some next ->
 nested_abstraction_descent declarations next t.

Lemma nested_abstraction_reduction_accessible declarations t :
 Acc(nested_abstraction_descent declarations) t ->
 Acc(fun next source=>direct_positivity_reduct declarations source=Some next) t.
Proof.
 intro accessible. induction accessible as [t children ih].
 constructor. intros next step. apply ih. now constructor.
Qed.

Section Total.
Context (declarations:Ast.Env.global_declarations) (kn:kername)
 (instance:Instance.t) (arities:list nat).
Let worker:=nested_template_body declarations kn instance arities.

Lemma nested_template_abstract_args_total owner marker u nrec parameters args :
 All (fun arg=>exists result, graph worker (nt_abstract owner marker u nrec parameters arg) result) args ->
 exists result, orec_returns worker (nested_template_abstract_args owner marker u nrec parameters args) result.
Proof.
 intro ready. induction ready as [|arg args [first checked] ready [rest tail]].
 - exists(Some []). constructor.
 - cbn[nested_template_abstract_args]. destruct first as [first|].
   + exists(option_map(cons first) rest). eapply returns_call; [exact checked|].
     eapply orec_returns_bind; [exact tail|constructor].
   + exists None. eapply returns_call; [exact checked|constructor].
Qed.

Theorem nested_template_abstraction_total owner marker u nrec source :
 Acc(nested_abstraction_descent declarations) source -> forall parameters,
 exists result, graph worker (nt_abstract owner marker u nrec parameters source) result.
Proof.
 intro accessible. induction accessible as [t children ih]. intro parameters.
 assert(body_total:exists result, orec_returns worker
   (nested_template_abstraction_body declarations owner marker u nrec parameters t) result).
 { unfold nested_template_abstraction_body.
   destruct(nested_template_abstraction_shortcut owner parameters t).
   - eexists. constructor.
   - assert(reduce:exists result, orec_returns worker
       (match direct_positivity_reduct declarations t with
        | Some next=>nested_template_call(nt_abstract owner marker u nrec parameters next) o_ret
        | None=>o_ret(if template_no_ind_occ owner.(inductive_mind) t then Some t else None) end) result).
     { destruct(direct_positivity_reduct declarations t) as [next|] eqn:step.
       - destruct(ih next (nad_reduction _ _ _ step) parameters) as [result checked].
         exists result. eapply returns_call; [exact checked|constructor].
       - eexists. constructor. }
     assert(fallback:exists result, orec_returns worker
       (let '(head,args):=AstUtils.decompose_app t in
        match head with
        | Ast.tInd ind v=>
          if eqb ind.(inductive_mind) owner.(inductive_mind) then
            if eqb ind owner && eqb v u && forallb(template_no_ind_occ owner.(inductive_mind)) args then
              nested_template_call(nt_uniform(firstn nrec args) parameters)(fun uniform=>
                o_ret(if uniform then Some(Ast.mkApps(Ast.tInd marker u)(skipn nrec args)) else None))
            else o_ret None
          else orec_bind(nested_template_abstract_args owner marker u nrec parameters args)
            (fun output=>o_ret(option_map(Ast.mkApps(Ast.tInd ind v)) output))
        | _=>match direct_positivity_reduct declarations t with
          | Some next=>nested_template_call(nt_abstract owner marker u nrec parameters next) o_ret
          | None=>o_ret(if template_no_ind_occ owner.(inductive_mind) t then Some t else None) end end) result).
     { destruct(AstUtils.decompose_app t) as [head args] eqn:shape.
       destruct head; try exact reduce.
       destruct(eqb ind.(inductive_mind) owner.(inductive_mind)).
       - destruct(eqb ind owner && eqb u0 u && forallb(template_no_ind_occ owner.(inductive_mind)) args).
         + assert(normal:All(Acc(fun next source=>direct_positivity_reduct declarations source=Some next))(firstn nrec args)).
           { apply All_firstn,In_All. intros arg member.
             apply nested_abstraction_reduction_accessible,children.
             eapply nad_argument; eassumption. }
           destruct(nested_template_uniform_total declarations kn instance arities _ parameters normal) as [accepted checked].
           eexists. eapply returns_call; [exact checked|constructor].
         + eexists. constructor.
       - assert(ready:All(fun arg=>exists result,graph worker(nt_abstract owner marker u nrec parameters arg) result) args).
         { apply In_All. intros arg member. apply ih. eapply nad_argument; eassumption. }
         destruct(nested_template_abstract_args_total _ _ _ _ _ _ ready) as [result checked].
         eexists. eapply orec_returns_bind; [exact checked|constructor]. }
     destruct t; try exact fallback.
     all: destruct(ih t1 (ltac:(constructor)) parameters) as [[left|] checked].
     all: try (exists None; eapply returns_call; [exact checked|constructor]).
     all: destruct(ih t2 (ltac:(constructor)) (map(Ast.lift 1 0) parameters)) as [right checked_right].
     all: eexists; eapply returns_call; [exact checked|]; eapply returns_call; [exact checked_right|constructor]. }
 destruct body_total as [result checked]. exists result.
 unfold graph. apply orec_returns_graph. exact checked.
Qed.
Corollary template_nested_abstraction_terminates owner marker u nrec parameters source
 (accessible:Acc(nested_abstraction_descent declarations) source) :
 exists result, template_nested_positivity declarations kn instance arities
   (nt_abstract owner marker u nrec parameters source) ↦ result.
Proof.
 destruct(nested_template_abstraction_total owner marker u nrec source accessible parameters)
   as [result execution].
 exists result. now apply template_nested_positivity_graph_value.
Qed.
End Total.
