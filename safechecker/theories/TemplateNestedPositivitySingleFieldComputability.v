(* Distributed under the terms of the MIT license. *)
(** Computability of a genuine container opening: each constructor has one
    field, whose type is the sole parameter. The parameter may itself contain
    arbitrary nested containers; its inspection accessibility is preserved by
    wrapping it in this container. This proves a declaration-computability
    case, without restricting the production positivity criterion.

    Classification and comparison evidence in typed abstraction remains
    opaque. Every possible abstraction result is covered. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations
 TemplateConversion TemplateConversionTwoContexts TemplateDirectPositivity TemplateNestedPositivity
 TemplateNestedPositivityReduction TemplateNestedPositivityTypedAbstractionSpec
 TemplateNestedPositivityTypedInspectionTotal TemplateNestedPositivityTypedExhaustive
 TemplateNestedPositivityTypedRawSoundness
 TemplateNestedPositivityParameterHeads TemplateNestedPositivityParameterComputability
 TemplateNestedPositivityParameterKripke.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Section Abstraction.
Context(declarations:Ast.Env.global_declarations)
 (run:forall q,Partial.partial(template_split_response q))
 (owner marker:inductive)(instance:Instance.t)(nrec:nat).
Let abstraction:=nested_typed_raw_abstraction declarations run owner marker instance nrec.

Lemma nested_typed_abstraction_variable_shape Γ parameters n output
 (abstracted:abstraction Γ parameters(Ast.tRel n)output):output=Ast.tRel n.
Proof.
 inversion abstracted;subst;clear abstracted;try reflexivity.
 all:try match goal with shape:AstUtils.decompose_app _=(_,_) |- _=>discriminate shape end.
 all:match goal with step:direct_positivity_reduct _ _=Some _ |- _=>discriminate step end.
Qed.

Lemma nested_typed_abstraction_inductive_shape Γ parameters ind u args output
 (abstracted:abstraction Γ parameters(Ast.mkApps(Ast.tInd ind u)args)output):
 exists ind' u' args',output=Ast.mkApps(Ast.tInd ind' u')args'.
Proof.
 destruct args;cbn[Ast.mkApps]in abstracted;inversion abstracted;subst;clear abstracted.
 all:try solve[eexists;eexists;eexists;reflexivity].
 all:try solve[match goal with
   | |- exists _ _ _,Ast.tInd ?i ?v=_ =>exists i,v,[];reflexivity
   | |- exists _ _ _,Ast.tApp(Ast.tInd ?i ?v)?a=_ =>exists i,v,a;reflexivity end].
 all:match goal with step:direct_positivity_reduct _ _=Some _ |- _=>discriminate step end.
Qed.

Lemma nested_typed_abstraction_single_field_shape Γ parameters na n ind u args output
 (abstracted:abstraction Γ parameters
   (Ast.tProd na(Ast.tRel n)(Ast.mkApps(Ast.tInd ind u)args))output):
 exists ind' u' args',output=Ast.tProd na(Ast.tRel n)(Ast.mkApps(Ast.tInd ind' u')args').
Proof.
 inversion abstracted;subst;clear abstracted.
 - eexists;eexists;eexists;reflexivity.
 - match goal with shape:AstUtils.decompose_app _=(_,_) |- _=>discriminate shape end.
 - match goal with shape:AstUtils.decompose_app _=(_,_) |- _=>discriminate shape end.
 - match goal with domain:nested_typed_raw_abstraction _ _ _ _ _ _ _ _(Ast.tRel _) _ |- _=>
     apply nested_typed_abstraction_variable_shape in domain;subst end.
   match goal with result:nested_typed_raw_abstraction _ _ _ _ _ _ _ _(Ast.mkApps _ _) _ |- _=>
     destruct(nested_typed_abstraction_inductive_shape _ _ _ _ _ _ result)as[i[v[arguments same]]];subst end.
   eexists;eexists;eexists;reflexivity.
 - match goal with step:direct_positivity_reduct _ _=Some _ |- _=>discriminate step end.
Qed.
End Abstraction.

Section Inspection.
Context(declarations:Ast.Env.global_declarations)(constraints:nested_positivity_environment)(kn:kername).
Let descent:=nested_typed_inspection_descent declarations constraints kn.

Lemma nested_typed_constructor_product_accessible heads bound rec depth head u reduce na A B
 (domain:Acc descent(nt_argument heads bound rec depth A))
 (codomain:Acc descent(nt_constructor heads bound (nested_template_recursive declarations A :: rec)(S depth)head u reduce B)):
 Acc descent(nt_constructor heads bound rec depth head u reduce(Ast.tProd na A B)).
Proof.
 constructor. intros child edge. inversion edge;subst;clear edge;try assumption.
 match goal with step:nested_inspection_reduct _ _ _ _=Some _ |- _=>apply nested_inspection_reduct_selected in step;discriminate step | step:nested_template_reduct _ _=Some _ |- _=>discriminate step end.
Qed.

Lemma nested_typed_instantiated_inductive_accessible heads bound rec depth head u reduce actual v ind w args:
 Acc descent(nt_constructor heads bound rec depth head u reduce
   (Ast.subst actual 1(subst_instance v(Ast.mkApps(Ast.tInd ind w)args)))).
Proof.
 destruct args as[|arg args].
 - exact(nested_typed_constructor_inductive_accessible declarations constraints kn heads bound rec depth head u reduce ind
     (subst_instance_instance v w)[]).
 - exact(nested_typed_constructor_inductive_accessible declarations constraints kn heads bound rec depth head u reduce ind
     (subst_instance_instance v w)(map(Ast.subst actual 1)(map(subst_instance v)(arg::args)))).
Qed.

Lemma nested_typed_instantiated_single_field_accessible heads bound rec depth head u na ind v args
 (actual:PCUICAst.term)
 (computed:Acc descent(nt_argument heads bound rec depth(trans actual))):
 Acc descent(nt_constructor heads bound rec depth head u true
   (Ast.subst0[trans actual](subst_instance u
     (Ast.tProd na(Ast.tRel 0)(Ast.mkApps(Ast.tInd ind v)args))))).
Proof.
 change(Acc descent(nt_constructor heads bound rec depth head u true
   (Ast.tProd na(Ast.lift0 0(trans actual))
     (Ast.subst[trans actual]1(subst_instance u(Ast.mkApps(Ast.tInd ind v)args)))))).
 apply nested_typed_constructor_product_accessible.
 - change(Acc descent(nt_argument heads bound rec depth(Ast.lift 0 0(trans actual)))).
   rw -trans_lift lift0_id. exact computed.
 - apply nested_typed_instantiated_inductive_accessible.
Qed.

(** This is a syntactic description of a class of declarations, not an
    accessibility premise. All runtime opening guards are still checked. *)
Definition nested_single_field_container(ind:inductive):Prop:=
 exists md body,template_inductive declarations ind=Some(md,body) /\
   md.(Ast.Env.ind_npars)=1 /\
   forall source,In source(map(nested_template_source ind md)body.(Ast.Env.ind_ctors)) ->
   exists na result v args,source=Ast.tProd na(Ast.tRel 0)(Ast.mkApps(Ast.tInd result v)args).

Theorem nested_typed_single_field_container_accessible heads bound rec depth ind u actual
 (container:nested_single_field_container ind)
 (computed:forall bound,Acc descent(nt_argument heads bound rec depth(trans actual))):
 Acc descent(nt_argument heads bound rec depth(Ast.mkApps(Ast.tInd ind u)[trans actual])).
Proof.
 destruct container as[md[body[lookup[npars fields]]]].
 constructor. intros child edge. cbn[Ast.mkApps]in edge. inversion edge;subst;clear edge. all: try match goal with r:nested_inspection_reduct _ _ _ _=Some _ |- _ => apply nested_inspection_reduct_selected in r end.
 - match goal with step:nested_inspection_reduct _ _ _ _=Some _ |- _=>apply nested_inspection_reduct_selected in step;discriminate step | step:nested_template_reduct _ _=Some _ |- _=>discriminate step end.
 - match goal with shape:AstUtils.decompose_app _=(_,_) |- _=>
     cbn[AstUtils.decompose_app]in shape;injection shape as <- <- end.
   match goal with found:template_inductive declarations ind=Some _ |- _=>
     rw lookup in found;injection found as <- <- end.
   subst args.
   match goal with member:In ?source(map(nested_template_source ind md)_) |- _=>
     destruct(fields source member)as[na[result[v[conclusion_args source_shape]]]];subst source end.
   match goal with abstracted:nested_typed_constructor_abstraction _ _ _ _ _ _ _ _ |- _=>
     destruct(nested_typed_abstraction_single_field_shape _ _ _ _ _ _ _ _ _ _ _ _ _ _ abstracted)
       as[result'[v'[args' same]]];subst end.
   rw npars. cbn[firstn List.rev].
   apply nested_typed_instantiated_single_field_accessible.
   eapply nested_typed_inspection_heads_accessible;[exact(computed (Some (nested_boundary declarations ind u [trans actual])))|].
   constructor. intros h member;now right.
Qed.

Theorem nested_single_field_container_function rec depth ind u
 (container:nested_single_field_container ind):
 forall heads,nested_parameter_holds
   (nested_head_candidate_at
     (nested_head_function_candidate trans
       (fun future arg=>nested_parameter_holds
         (nested_head_candidate_at(nested_argument_head_candidate declarations constraints kn rec depth)future)(trans arg))
       (fun _=>nested_argument_head_candidate declarations constraints kn rec depth))heads)
   (Ast.tInd ind u).
Proof.
 intros heads future extended actual computed bound.
 exact(nested_typed_single_field_container_accessible future bound rec depth ind u actual container computed).
Qed.

(** The list describes the syntax of the term; it is not a runtime bound or
    fuel for the checker. The proof permits different containers and instances
    at every level, and fresh markers accumulate in the actual descent. *)
Definition nested_single_field_wrappers(containers:list nested_template_head)(base:PCUICAst.term):=
 fold_right(fun container body=>PCUICAst.tInd container.1 container.2[body])base containers.

Theorem nested_typed_single_field_wrappers_accessible heads rec depth containers base
 (descriptors:Forall(fun container=>nested_single_field_container container.1)containers)
 (computed:forall bound,Acc descent(nt_argument heads bound rec depth(trans base))) :
 forall bound,Acc descent(nt_argument heads bound rec depth(trans(nested_single_field_wrappers containers base))).
Proof.
 induction descriptors as[|[ind u]containers container descriptors ih]; intro bound.
 - exact(computed bound).
 - apply nested_typed_single_field_container_accessible;[exact container|exact ih].
Qed.

Corollary nested_typed_single_field_recursive_wrappers_accessible
 heads bound rec depth containers ind u args
 (descriptors:Forall(fun container=>nested_single_field_container container.1)containers)
 (active:existsb(fun h:nested_template_head=>eqb h(ind,u))heads=true):
 Acc descent(nt_argument heads bound rec depth
   (trans(nested_single_field_wrappers containers(PCUICAst.tInd ind u args)))).
Proof.
 apply nested_typed_single_field_wrappers_accessible;[exact descriptors|].
 intro. apply nested_typed_argument_active_accessible. exact active.
Qed.
End Inspection.
