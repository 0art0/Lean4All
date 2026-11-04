(* Distributed under the terms of the MIT license. *)
(** Beta-saturated parameter candidates for the production inspection relation.
    Application may increase normal-form size, so these candidates use closure
    under supplied arguments instead of a size bound. The dependent function
    candidate supports arbitrary bodies and arguments, including further
    applications after substitution.

    This is the lambda/application part of a computability argument. It does
    not interpret all PCUIC types or prove that typed substitutions inhabit
    the candidates. Those obligations, and container-opening closure, remain
    necessary before deriving repeated-opening accessibility. The opaque
    candidate places no reduction obligation on SProp proof bodies. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateDirectPositivity
 TemplateNestedPositivity TemplateNestedPositivityReduction
 TemplateNestedPositivityTypedInspectionTotal TemplateNestedPositivityTypedExhaustive.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Section Inspection.
Context (declarations:Ast.Env.global_declarations)
 (constraints:nested_positivity_environment)(kn:kername).
Let descent:=nested_typed_inspection_descent declarations constraints kn.

Lemma nested_typed_argument_beta_accessible heads bound rec depth na A body arg rest
 (normal:Acc descent(nt_argument heads bound rec depth
   (Ast.mkApps(Ast.subst0[arg]body)rest))):
 Acc descent(nt_argument heads bound rec depth
   (Ast.mkApps(Ast.tLambda na A body)(arg::rest))).
Proof.
 constructor. intros child edge. cbn[Ast.mkApps]in edge. inversion edge;subst;clear edge. all: try match goal with r:nested_inspection_reduct _ _ _ _=Some _ |- _ => apply nested_inspection_reduct_selected in r end.
 - match goal with reduced:nested_template_reduct _ _=Some _ |- _ =>
     cbn[nested_template_reduct nested_template_reduction_guard direct_positivity_reduct]in reduced;
     injection reduced as <- end. exact normal.
 - match goal with shape:AstUtils.decompose_app _=(_,_) |- _ => discriminate shape end.
Qed.

Lemma nested_typed_constructor_beta_accessible heads bound rec depth head u na A body arg rest
 (normal:Acc descent(nt_constructor heads bound rec depth head u true
   (Ast.mkApps(Ast.subst0[arg]body)rest))):
 Acc descent(nt_constructor heads bound rec depth head u true
   (Ast.mkApps(Ast.tLambda na A body)(arg::rest))).
Proof.
 constructor. intros child edge. cbn[Ast.mkApps]in edge. inversion edge;subst;clear edge. all: try match goal with r:nested_inspection_reduct _ _ _ _=Some _ |- _ => apply nested_inspection_reduct_selected in r end.
 match goal with reduced:nested_template_reduct _ _=Some _ |- _ =>
   cbn[nested_template_reduct nested_template_reduction_guard direct_positivity_reduct]in reduced;
   injection reduced as <- end. exact normal.
Qed.
End Inspection.

(** The saturation law is a field of a mathematical candidate, not a new
    kernel assumption. Below it is proved for the actual inspection relation,
    and preserved by the dependent function construction. *)
Record nested_parameter_candidate := {
 nested_parameter_holds : Ast.term -> Prop;
 nested_parameter_beta : forall na A body arg rest,
   nested_parameter_holds(Ast.mkApps(Ast.subst0[arg]body)rest) ->
   nested_parameter_holds(Ast.mkApps(Ast.tLambda na A body)(arg::rest))
}.

Definition nested_argument_candidate (declarations:Ast.Env.global_declarations)
 (constraints:nested_positivity_environment)(kn:kername)
 (heads:list nested_template_head)(rec:list bool)(depth:nat) :
 nested_parameter_candidate.
Proof.
 refine {|nested_parameter_holds:=fun t=>forall bound,
   Acc(nested_typed_inspection_descent declarations constraints kn)(nt_argument heads bound rec depth t)|}.
 intros ? ? ? ? ? computed bound. eapply nested_typed_argument_beta_accessible;exact(computed bound).
Defined.

Definition nested_constructor_candidate (declarations:Ast.Env.global_declarations)
 (constraints:nested_positivity_environment)(kn:kername)
 (heads:list nested_template_head)(rec:list bool)(depth:nat)(head:inductive)(u:Instance.t) :
 nested_parameter_candidate.
Proof.
 refine {|nested_parameter_holds:=fun t=>forall bound,
   Acc(nested_typed_inspection_descent declarations constraints kn)(nt_constructor heads bound rec depth head u true t)|}.
 intros ? ? ? ? ? computed bound. eapply nested_typed_constructor_beta_accessible;exact(computed bound).
Defined.

Definition nested_opaque_candidate : nested_parameter_candidate.
Proof. refine {|nested_parameter_holds:=fun _=>True|}. intros;exact I. Defined.

(** Dependent codomains may choose a different candidate for every actual
    argument. No claim that the application is smaller than its function is
    made or needed. *)
Definition nested_indexed_function_candidate {I} (argument:I->Ast.term)
 (domain:I->Prop)(codomain:I->nested_parameter_candidate) : nested_parameter_candidate.
Proof.
 refine {|nested_parameter_holds:=fun f=>forall supplied,domain supplied ->
   nested_parameter_holds(codomain supplied)(Ast.mkApps f[argument supplied])|}.
 intros na A body arg rest computed supplied supplied_computable.
 rw AstUtils.mkApps_app. cbn[app].
 apply nested_parameter_beta.
 rw -AstUtils.mkApps_app.
 exact(computed supplied supplied_computable).
Defined.

Definition nested_function_candidate (domain:nested_parameter_candidate)
 (codomain:Ast.term->nested_parameter_candidate) : nested_parameter_candidate :=
 nested_indexed_function_candidate (fun arg=>arg)(nested_parameter_holds domain)codomain.

Lemma nested_computable_indexed_lambda {I} argument domain codomain na A body
 (substitution:forall supplied:I,domain supplied ->
   nested_parameter_holds(codomain supplied)(Ast.subst0[argument supplied]body)):
 nested_parameter_holds(nested_indexed_function_candidate argument domain codomain)
   (Ast.tLambda na A body).
Proof.
 intros supplied admissible. change(nested_parameter_holds(codomain supplied)
   (Ast.mkApps(Ast.tLambda na A body)(argument supplied::[]))).
 apply nested_parameter_beta. exact(substitution supplied admissible).
Qed.

Lemma nested_computable_application domain codomain f arg
 (function:nested_parameter_holds(nested_function_candidate domain codomain)f)
 (argument:nested_parameter_holds domain arg):
 nested_parameter_holds(codomain arg)(Ast.mkApps f[arg]).
Proof. exact(function arg argument). Qed.

Lemma nested_computable_lambda domain codomain na A body
 (substitution:forall arg,nested_parameter_holds domain arg ->
   nested_parameter_holds(codomain arg)(Ast.subst0[arg]body)):
 nested_parameter_holds(nested_function_candidate domain codomain)(Ast.tLambda na A body).
Proof.
 intros arg computable. change(nested_parameter_holds(codomain arg)
   (Ast.mkApps(Ast.tLambda na A body)(arg::[]))).
 apply nested_parameter_beta. exact(substitution arg computable).
Qed.

(** A finite telescope of supplied arguments can itself have dependent
    function candidates as domains or results. This is a proof object, not
    an executable recursion bound. *)
Inductive nested_computable_spine :
 nested_parameter_candidate -> list Ast.term -> nested_parameter_candidate -> Type :=
| ncs_nil candidate : nested_computable_spine candidate [] candidate
| ncs_cons domain codomain arg args result :
 nested_parameter_holds domain arg ->
 nested_computable_spine(codomain arg)args result ->
 nested_computable_spine(nested_function_candidate domain codomain)(arg::args)result.

Lemma nested_computable_application_spine source args target
 (spine:nested_computable_spine source args target) f
 (computable:nested_parameter_holds source f):
 nested_parameter_holds target(Ast.mkApps f args).
Proof.
 induction spine in f,computable|-*.
 - exact computable.
 - rw -(AstUtils.mkApps_app _ [arg] args).
   apply IHspine. exact(computable arg n).
Qed.

Corollary nested_computable_lambda_spine domain codomain na A body arg args target
 (substitution:forall supplied,nested_parameter_holds domain supplied ->
   nested_parameter_holds(codomain supplied)(Ast.subst0[supplied]body))
 (argument:nested_parameter_holds domain arg)
 (spine:nested_computable_spine(codomain arg)args target):
 nested_parameter_holds target(Ast.mkApps(Ast.tLambda na A body)(arg::args)).
Proof.
 eapply nested_computable_application_spine.
 - eapply ncs_cons;[exact argument|exact spine].
 - exact(nested_computable_lambda _ _ _ _ _ substitution).
Qed.
