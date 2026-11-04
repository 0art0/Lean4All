(* Distributed under the terms of the MIT license. *)
(** Computation closure for parameter candidates. A head step is required to
    commute with every subsequent application spine. This is proved below for
    selected non-fix reductions, including constant and local-definition
    unfolding. It is a relation on executable steps, not a normalization
    assumption or a conversion principle. Proof candidates remain opaque. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateDirectPositivity
 TemplateDirectPositivityReduction TemplateNestedPositivity
 TemplateNestedPositivityReduction TemplateNestedPositivityReductionReflection
 TemplateNestedPositivityTypedInspectionTotal TemplateNestedPositivityTypedExhaustive
 TemplateNestedPositivityParameterComputability TemplateNestedPositivityParameterKripke.
From Stdlib Require Import ssreflect ssrbool Relations.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Lemma nested_reduct_inductive_head_none declarations t ind u args
 (shape:AstUtils.decompose_app t=(Ast.tInd ind u,args)):
 nested_template_reduct declarations t=None.
Proof.
 destruct t;cbn[AstUtils.decompose_app]in shape;try discriminate;
 inversion shape;subst;reflexivity.
Qed.

Lemma nested_typed_argument_reduction_accessible declarations constraints kn heads bound rec depth t next
 (reduced:nested_template_reduct declarations t=Some next)
 (normal:Acc(nested_typed_inspection_descent declarations constraints kn)
   (nt_argument heads bound rec depth next)):
 Acc(nested_typed_inspection_descent declarations constraints kn)(nt_argument heads bound rec depth t).
Proof.
 constructor. intros child edge. inversion edge;subst;clear edge. all: try match goal with r:nested_inspection_reduct _ _ _ _=Some _ |- _ => apply nested_inspection_reduct_selected in r end.
 - discriminate reduced.
 - cbn[nested_template_reduct nested_template_reduction_guard direct_positivity_reduct]in reduced.
   injection reduced as <-. exact normal.
 - congruence.
 - match goal with shape:AstUtils.decompose_app _=(_,_) |- _ =>
     rw(nested_reduct_inductive_head_none _ _ _ _ _ shape)in reduced;discriminate end.
Qed.

Lemma nested_typed_constructor_reduction_accessible declarations constraints kn heads bound rec depth head u t next
 (reduced:nested_template_reduct declarations t=Some next)
 (normal:Acc(nested_typed_inspection_descent declarations constraints kn)
   (nt_constructor heads bound rec depth head u true next)):
 Acc(nested_typed_inspection_descent declarations constraints kn)(nt_constructor heads bound rec depth head u true t).
Proof.
 constructor. intros child edge. inversion edge;subst;clear edge. all: try match goal with r:nested_inspection_reduct _ _ _ _=Some _ |- _ => apply nested_inspection_reduct_selected in r end.
 - discriminate reduced.
 - discriminate reduced.
 - cbn[nested_template_reduct nested_template_reduction_guard direct_positivity_reduct]in reduced.
   injection reduced as <-. exact normal.
 - congruence.
Qed.

Definition nested_parameter_head_step declarations source target : Prop :=
 forall args,nested_template_reduct declarations(Ast.mkApps source args)=
   Some(Ast.mkApps target args).

Lemma nested_parameter_head_step_application declarations source target args
 (step:nested_parameter_head_step declarations source target):
 nested_parameter_head_step declarations(Ast.mkApps source args)(Ast.mkApps target args).
Proof. intro rest. rw !AstUtils.mkApps_app. apply step. Qed.

Lemma nested_parameter_head_step_selected declarations source target
 (nonfix:direct_positivity_fix_head source=false)
 (shape:match source with Ast.tLambda _ _ _ | Ast.tApp _ []=>False | _=>True end)
 (step:nested_template_reduct declarations source=Some target):
 nested_parameter_head_step declarations source target.
Proof. intro args. rw(nested_reduct_app _ _ _ nonfix shape)step. reflexivity. Qed.

Lemma nested_parameter_head_step_let declarations na value A body:
 nested_parameter_head_step declarations(Ast.tLetIn na value A body)(Ast.subst0[value]body).
Proof. apply nested_parameter_head_step_selected;[reflexivity|exact I|reflexivity]. Qed.

Lemma nested_parameter_head_step_constant declarations name u cb body
 (lookup:template_lookup declarations name=Some(Ast.Env.ConstantDecl cb))
 (defined:cb.(Ast.Env.cst_body)=Some body):
 nested_parameter_head_step declarations(Ast.tConst name u)(subst_instance u body).
Proof.
 apply nested_parameter_head_step_selected;[reflexivity|exact I|].
 cbn[nested_template_reduct nested_template_reduction_guard direct_positivity_reduct].
 rw lookup defined. reflexivity.
Qed.

Definition nested_parameter_reduction_closed declarations(candidate:nested_parameter_candidate):Prop:=
 forall source target,nested_parameter_head_step declarations source target ->
 nested_parameter_holds candidate target -> nested_parameter_holds candidate source.

Lemma nested_argument_candidate_reduction_closed declarations constraints kn heads rec depth:
 nested_parameter_reduction_closed declarations(nested_argument_candidate declarations constraints kn heads rec depth).
Proof.
 intros source target step normal bound. eapply nested_typed_argument_reduction_accessible;[|exact(normal bound)].
 specialize(step []). now rw !AstUtils.mkApps_nil in step.
Qed.

Lemma nested_constructor_candidate_reduction_closed declarations constraints kn heads rec depth head u:
 nested_parameter_reduction_closed declarations(nested_constructor_candidate declarations constraints kn heads rec depth head u).
Proof.
 intros source target step normal bound. eapply nested_typed_constructor_reduction_accessible;[|exact(normal bound)].
 specialize(step []). now rw !AstUtils.mkApps_nil in step.
Qed.

Lemma nested_opaque_candidate_reduction_closed declarations:
 nested_parameter_reduction_closed declarations nested_opaque_candidate.
Proof. intros source target step normal;exact I. Qed.

Lemma nested_indexed_function_candidate_reduction_closed declarations {I} argument domain codomain
 (closed:forall supplied:I,domain supplied -> nested_parameter_reduction_closed declarations(codomain supplied)):
 nested_parameter_reduction_closed declarations(nested_indexed_function_candidate argument domain codomain).
Proof.
 intros source target step computed supplied admissible.
 eapply(closed supplied admissible);[|exact(computed supplied admissible)].
 now apply nested_parameter_head_step_application.
Qed.

Definition nested_head_reduction_closed declarations(candidate:nested_head_candidate):Prop:=
 forall heads,nested_parameter_reduction_closed declarations(nested_head_candidate_at candidate heads).

Lemma nested_head_function_candidate_reduction_closed declarations {I} argument domain codomain
 (closed:forall supplied:I,nested_head_reduction_closed declarations(codomain supplied)):
 nested_head_reduction_closed declarations(nested_head_function_candidate argument domain codomain).
Proof.
 intros heads source target step computed future extended supplied admissible.
 eapply(closed supplied future);[|exact(computed future extended supplied admissible)].
 now apply nested_parameter_head_step_application.
Qed.

Lemma nested_parameter_reduction_path_computable declarations candidate
 (closed:nested_parameter_reduction_closed declarations candidate) source target
 (steps:clos_refl_trans _ (nested_parameter_head_step declarations) source target)
 (computed:nested_parameter_holds candidate target):nested_parameter_holds candidate source.
Proof. induction steps;[eapply closed;eassumption|exact computed|auto]. Qed.

Lemma nested_computable_let declarations candidate na value A body
 (closed:nested_parameter_reduction_closed declarations candidate)
 (computed:nested_parameter_holds candidate(Ast.subst0[value]body)):
 nested_parameter_holds candidate(Ast.tLetIn na value A body).
Proof. eapply closed;[apply nested_parameter_head_step_let|exact computed]. Qed.

Lemma nested_computable_constant declarations candidate name u cb body
 (closed:nested_parameter_reduction_closed declarations candidate)
 (lookup:template_lookup declarations name=Some(Ast.Env.ConstantDecl cb))
 (defined:cb.(Ast.Env.cst_body)=Some body)
 (computed:nested_parameter_holds candidate(subst_instance u body)):
 nested_parameter_holds candidate(Ast.tConst name u).
Proof. eapply closed;[eapply nested_parameter_head_step_constant;eassumption|exact computed]. Qed.

Lemma nested_parameter_head_step_beta declarations na A body arg rest:
 nested_parameter_head_step declarations(Ast.mkApps(Ast.tLambda na A body)(arg::rest))
   (Ast.mkApps(Ast.subst0[arg]body)rest).
Proof. apply nested_parameter_head_step_selected;[reflexivity|exact I|reflexivity]. Qed.

Lemma nested_argument_head_reduction_closed declarations constraints kn rec depth:
 nested_head_reduction_closed declarations(nested_argument_head_candidate declarations constraints kn rec depth).
Proof. intro heads;apply nested_argument_candidate_reduction_closed. Qed.

Lemma nested_constructor_head_reduction_closed declarations constraints kn rec depth head u:
 nested_head_reduction_closed declarations(nested_constructor_head_candidate declarations constraints kn rec depth head u).
Proof. intro heads;apply nested_constructor_candidate_reduction_closed. Qed.

Lemma nested_opaque_head_reduction_closed declarations:
 nested_head_reduction_closed declarations nested_opaque_head_candidate.
Proof. intro heads;apply nested_opaque_candidate_reduction_closed. Qed.

Lemma nested_head_reduction_path_computable declarations candidate heads source target
 (closed:nested_head_reduction_closed declarations candidate)
 (steps:clos_refl_trans _ (nested_parameter_head_step declarations) source target)
 (computed:nested_parameter_holds(nested_head_candidate_at candidate heads)target):
 nested_parameter_holds(nested_head_candidate_at candidate heads)source.
Proof. eapply nested_parameter_reduction_path_computable;[apply closed|exact steps|exact computed]. Qed.
