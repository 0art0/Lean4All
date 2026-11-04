(* Distributed under the terms of the MIT license. *)
(** Higher-order declaration computability for a two-parameter container
    whose field is [F A]. Opening supplies the actual function and argument;
    application computability, including future active heads, controls the
    resulting field. This is a declaration class, not a restriction on the
    production criterion or a general fundamental theorem for PCUIC typing. *)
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
 TemplateNestedPositivityParameterKripke TemplateNestedPositivitySingleFieldComputability
 TemplateNestedPositivityParameterReduction.
From Stdlib Require Import ssreflect ssrbool Relations.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Section Abstraction.
Context(declarations:Ast.Env.global_declarations)
 (run:forall q,Partial.partial(template_split_response q))
 (owner marker:inductive)(instance:Instance.t)(nrec:nat).
Let abstraction:=nested_typed_raw_abstraction declarations run owner marker instance nrec.

Lemma nested_typed_abstraction_parameter_application_shape Γ parameters n args output
 (abstracted:abstraction Γ parameters(Ast.mkApps(Ast.tRel n)args)output):
 output=Ast.mkApps(Ast.tRel n)args.
Proof.
 destruct args;cbn[Ast.mkApps]in abstracted |- *;inversion abstracted;subst;clear abstracted;try reflexivity.
 all:try match goal with shape:AstUtils.decompose_app _=(_,_) |- _=>discriminate shape end.
 all:match goal with step:direct_positivity_reduct _ _=Some _ |- _=>discriminate step end.
Qed.

Lemma nested_typed_abstraction_application_field_shape Γ parameters na ind u args output
 (abstracted:abstraction Γ parameters
   (Ast.tProd na(Ast.mkApps(Ast.tRel 1)[Ast.tRel 0])(Ast.mkApps(Ast.tInd ind u)args))output):
 exists ind' u' args',output=Ast.tProd na(Ast.mkApps(Ast.tRel 1)[Ast.tRel 0])
   (Ast.mkApps(Ast.tInd ind' u')args').
Proof.
 inversion abstracted;subst;clear abstracted.
 - eexists;eexists;eexists;reflexivity.
 - match goal with shape:AstUtils.decompose_app _=(_,_) |- _=>discriminate shape end.
 - match goal with shape:AstUtils.decompose_app _=(_,_) |- _=>discriminate shape end.
 - match goal with domain:nested_typed_raw_abstraction _ _ _ _ _ _ _ _(Ast.tApp(Ast.tRel ?n)?arguments) ?out |- _=>
     pose proof(nested_typed_abstraction_parameter_application_shape _ _ n arguments out domain);subst out end.
   match goal with result:nested_typed_raw_abstraction _ _ _ _ _ _ _ _(Ast.mkApps(Ast.tInd _ _)_) _ |- _=>
     destruct(nested_typed_abstraction_inductive_shape _ _ _ _ _ _ _ _ _ _ _ _ result)
       as[i[v[arguments same]]];subst end.
   eexists;eexists;eexists;reflexivity.
 - match goal with step:direct_positivity_reduct _ _=Some _ |- _=>discriminate step end.
Qed.
End Abstraction.

Section Inspection.
Context(declarations:Ast.Env.global_declarations)(constraints:nested_positivity_environment)(kn:kername).
Let descent:=nested_typed_inspection_descent declarations constraints kn.

Definition nested_inspection_function_candidate rec depth:=
 nested_head_function_candidate trans
   (fun heads arg=>nested_parameter_holds
     (nested_head_candidate_at(nested_argument_head_candidate declarations constraints kn rec depth)heads)(trans arg))
   (fun _=>nested_argument_head_candidate declarations constraints kn rec depth).

Lemma nested_typed_instantiated_application_field_accessible heads bound rec depth head u na ind v args
 (f actual:PCUICAst.term)
 (computed:Acc descent(nt_argument heads bound rec depth(Ast.mkApps(trans f)[trans actual]))):
 Acc descent(nt_constructor heads bound rec depth head u true
   (Ast.subst0[trans actual;trans f](subst_instance u
     (Ast.tProd na(Ast.mkApps(Ast.tRel 1)[Ast.tRel 0])(Ast.mkApps(Ast.tInd ind v)args))))).
Proof.
 change(Acc descent(nt_constructor heads bound rec depth head u true
   (Ast.tProd na(Ast.mkApps(Ast.lift0 0(trans f))[Ast.lift0 0(trans actual)])
     (Ast.subst[trans actual;trans f]1(subst_instance u(Ast.mkApps(Ast.tInd ind v)args)))))).
 apply nested_typed_constructor_product_accessible.
 - change(Acc descent(nt_argument heads bound rec depth(Ast.mkApps(Ast.lift 0 0(trans f))[Ast.lift 0 0(trans actual)]))).
   rw -!trans_lift !lift0_id. exact computed.
 - apply nested_typed_instantiated_inductive_accessible.
Qed.

Definition nested_application_field_container(ind:inductive):Prop:=
 exists md body,template_inductive declarations ind=Some(md,body) /\
   md.(Ast.Env.ind_npars)=2 /\
   forall source,In source(map(nested_template_source ind md)body.(Ast.Env.ind_ctors)) ->
   exists na result v args,source=Ast.tProd na(Ast.mkApps(Ast.tRel 1)[Ast.tRel 0])
     (Ast.mkApps(Ast.tInd result v)args).

Theorem nested_typed_application_field_container_accessible heads bound rec depth ind u f actual
 (container:nested_application_field_container ind)
 (function_computed:nested_parameter_holds
   (nested_head_candidate_at(nested_inspection_function_candidate rec depth)heads)(trans f))
 (computed:forall bound,Acc descent(nt_argument heads bound rec depth(trans actual))):
 Acc descent(nt_argument heads bound rec depth(Ast.mkApps(Ast.tInd ind u)[trans f;trans actual])).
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
     destruct(nested_typed_abstraction_application_field_shape _ _ _ _ _ _ _ _ _ _ _ _ _ abstracted)
       as[result'[v'[args' same]]];subst end.
   rw npars. cbn[firstn List.rev].
   apply nested_typed_instantiated_application_field_accessible.
   refine(function_computed ((mkInd marker 0,u)::heads) _ actual _ _).
   + intros h member;now right.
   + intro future_bound. eapply nested_typed_inspection_heads_accessible;[exact(computed future_bound)|].
     constructor. intros h member;now right.
Qed.
(** Partial application of this container preserves the function candidate;
    the supplied function remains computable at every future opening. *)
Theorem nested_application_field_container_function heads rec depth ind u f
 (container:nested_application_field_container ind)
 (computed:nested_parameter_holds
   (nested_head_candidate_at(nested_inspection_function_candidate rec depth)heads)(trans f)):
 nested_parameter_holds
   (nested_head_candidate_at(nested_inspection_function_candidate rec depth)heads)
   (Ast.mkApps(Ast.tInd ind u)[trans f]).
Proof.
 intros future extended actual admissible bound. rw AstUtils.mkApps_app.
 apply nested_typed_application_field_container_accessible.
 - exact container.
 - exact(nested_head_candidate_extension _ _ _ extended _ computed).
 - exact admissible.
Qed.
End Inspection.

Lemma nested_single_field_wrappers_substitution values k containers base:
 subst values k(nested_single_field_wrappers containers base)=
 nested_single_field_wrappers containers(subst values k base).
Proof.
 induction containers as[|[ind u]containers ih];[reflexivity|].
 change(PCUICAst.tInd ind u[subst values k(nested_single_field_wrappers containers base)]=
   PCUICAst.tInd ind u[nested_single_field_wrappers containers(subst values k base)]).
 now rw ih.
Qed.

(** In particular, a lambda that introduces any finite sequence of wrappers
    has the required higher-order candidate. Its application may expose more
    containers than either the supplied argument or the old normal-form size. *)
Theorem nested_wrapping_lambda_computable declarations constraints kn rec depth heads containers na sa sb A B
 (descriptors:Forall(fun container=>nested_single_field_container declarations container.1)containers):
 nested_parameter_holds
   (nested_head_candidate_at(nested_inspection_function_candidate declarations constraints kn rec depth)heads)
   (trans(PCUICAst.tLambda na sa sb A B(nested_single_field_wrappers containers(PCUICAst.tRel 0)))).
Proof.
 apply nested_head_computable_lambda. intros future extended supplied admissible.
 rw -(trans_subst (nested_single_field_wrappers containers(PCUICAst.tRel 0)) [supplied] 0)
   nested_single_field_wrappers_substitution.
 change(forall bound,Acc(nested_typed_inspection_descent declarations constraints kn)
   (nt_argument future bound rec depth(trans(nested_single_field_wrappers containers(lift0 0 supplied))))).
 rw lift0_id. now apply nested_typed_single_field_wrappers_accessible.
Qed.

(** Each layer contains its declaration head and the wrapper sequence in its
    supplied lambda. These lists describe finite input syntax, not execution
    fuel or an assumed bound on the number of checker steps. *)
Definition nested_application_field_wrappers
 (layers:list(nested_template_head * list nested_template_head)) na sa sb A B(base:PCUICAst.term):=
 fold_right(fun layer body=>PCUICAst.tInd layer.1.1 layer.1.2
   [PCUICAst.tLambda na sa sb A B(nested_single_field_wrappers layer.2(PCUICAst.tRel 0));body])base layers.

Definition nested_application_field_layer declarations
 (layer:nested_template_head * list nested_template_head):Prop:=
 nested_application_field_container declarations layer.1.1 /\
 Forall(fun container=>nested_single_field_container declarations container.1)layer.2.

Theorem nested_typed_application_field_wrappers_accessible declarations constraints kn heads rec depth
 layers na sa sb A B base
 (descriptors:Forall(nested_application_field_layer declarations)layers)
 (computed:forall bound,Acc(nested_typed_inspection_descent declarations constraints kn)
   (nt_argument heads bound rec depth(trans base))) :
 forall bound,Acc(nested_typed_inspection_descent declarations constraints kn)
   (nt_argument heads bound rec depth(trans(nested_application_field_wrappers layers na sa sb A B base))).
Proof.
 induction descriptors as[|[[ind u]wrappers]layers [container functions]descriptors ih]; intro bound.
 - exact(computed bound).
 - apply nested_typed_application_field_container_accessible.
   + exact container.
   + now apply nested_wrapping_lambda_computable.
   + exact ih.
Qed.

Corollary nested_typed_application_field_recursive_wrappers_accessible declarations constraints kn heads bound rec depth
 layers na sa sb A B ind u args
 (descriptors:Forall(nested_application_field_layer declarations)layers)
 (active:existsb(fun h:nested_template_head=>eqb h(ind,u))heads=true):
 Acc(nested_typed_inspection_descent declarations constraints kn)
   (nt_argument heads bound rec depth(trans(nested_application_field_wrappers layers na sa sb A B
     (PCUICAst.tInd ind u args)))).
Proof.
 apply nested_typed_application_field_wrappers_accessible;[exact descriptors|].
 intro. now apply nested_typed_argument_active_accessible.
Qed.

(** Computational representatives of supplied functions can be substituted
    for known computable functions. A finite selected-reduction path is
    evidence about computation, not a general conversion/computability law. *)
Lemma nested_inspection_function_reduction_closed declarations constraints kn rec depth:
 nested_head_reduction_closed declarations(nested_inspection_function_candidate declarations constraints kn rec depth).
Proof.
 apply nested_head_function_candidate_reduction_closed. intro supplied.
 apply nested_argument_head_reduction_closed.
Qed.

Theorem nested_reduced_application_field_accessible declarations constraints kn heads bound rec depth ind u source target actual
 (container:nested_application_field_container declarations ind)
 (steps:clos_refl_trans _ (nested_parameter_head_step declarations)(trans source)(trans target))
 (function_computed:nested_parameter_holds
   (nested_head_candidate_at(nested_inspection_function_candidate declarations constraints kn rec depth)heads)(trans target))
 (computed:forall bound,Acc(nested_typed_inspection_descent declarations constraints kn)(nt_argument heads bound rec depth(trans actual))):
 Acc(nested_typed_inspection_descent declarations constraints kn)
   (nt_argument heads bound rec depth(Ast.mkApps(Ast.tInd ind u)[trans source;trans actual])).
Proof.
 apply nested_typed_application_field_container_accessible;[exact container| |exact computed].
 eapply nested_head_reduction_path_computable;
   [apply nested_inspection_function_reduction_closed|exact steps|exact function_computed].
Qed.
