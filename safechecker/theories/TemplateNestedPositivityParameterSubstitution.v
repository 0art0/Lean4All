(* Distributed under the terms of the MIT license. *)
(** Substitution rules for parameter candidates on annotated PCUIC sources.
    The environment predicate can include typing and computability of actual
    parameters. The codomain candidate may depend on the complete substituted
    environment, including the newly supplied argument. These rules establish
    the variable, lambda and application cases of a substitution argument;
    they do not establish the fundamental theorem for all PCUIC typing. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations
 TemplateNestedPositivityParameterComputability TemplateNestedPositivityParameterKripke TemplateNestedPositivity
 TemplateNestedPositivityTypedInspectionTotal.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Definition nested_parameter_environment := list term -> Prop.
Definition nested_parameter_interpretation := list term -> nested_parameter_candidate.

Definition nested_computable_substitution (environment:nested_parameter_environment)
 (candidate:nested_parameter_interpretation)(source:term) : Prop :=
 forall values,environment values ->
 nested_parameter_holds(candidate values)(trans(subst values 0 source)).

Definition nested_extend_parameter_environment (environment:nested_parameter_environment)
 (domain:list term->term->Prop) : nested_parameter_environment :=
 fun values=>match values with
 | []=>False
 | arg::tail=>environment tail /\ domain tail arg
 end.

Definition nested_substituted_function_candidate (domain:list term->term->Prop)
 (codomain:nested_parameter_interpretation) : nested_parameter_interpretation :=
 fun values=>nested_indexed_function_candidate trans (domain values)
   (fun arg=>codomain(arg::values)).

Lemma nested_computable_substitution_variable environment candidate n
 (lookup:forall values,environment values -> exists arg,
   nth_error values n=Some arg /\ nested_parameter_holds(candidate values)(trans arg)):
 nested_computable_substitution environment candidate(tRel n).
Proof.
 intros values valid. destruct(lookup values valid)as[arg[found computable]].
 cbn[subst]. rw Nat.sub_0_r found lift0_id. exact computable.
Qed.

(** Unlike a fresh-variable rank lemma, this substitutes an arbitrary actual
    argument together with all previously supplied constructor parameters. *)
Lemma nested_computable_substitution_lambda environment domain codomain na sa sb A B body
 (computed:nested_computable_substitution
   (nested_extend_parameter_environment environment domain)codomain body):
 nested_computable_substitution environment
   (nested_substituted_function_candidate domain codomain)(tLambda na sa sb A B body).
Proof.
 intros values valid. cbn[subst trans].
 apply nested_computable_indexed_lambda. intros arg admissible.
 pose proof(computed(arg::values)(conj valid admissible))as result.
 change(nested_parameter_holds(codomain(arg::values))
   (trans(subst([arg]++values)0 body)))in result.
 rw subst_app_simpl in result.
 rw trans_subst in result. cbn[map]in result. exact result.
Qed.

Lemma nested_computable_substitution_application environment domain codomain
 na sa sb A B f arg
 (function:nested_computable_substitution environment
   (nested_substituted_function_candidate domain codomain)f)
 (argument:forall values,environment values -> domain values(subst values 0 arg)):
 nested_computable_substitution environment
   (fun values=>codomain(subst values 0 arg::values))(tApp na sa sb A B f arg).
Proof.
 intros values valid. cbn[subst trans].
 exact(function values valid (subst values 0 arg)(argument values valid)).
Qed.

(** Proof parameters need only satisfy the chosen environment predicate.
    Their source syntax is not reduced or inspected. *)
Lemma nested_computable_substitution_opaque environment source :
 nested_computable_substitution environment(fun _=>nested_opaque_candidate)source.
Proof. intros values valid. exact I. Qed.

(** Specialization to the same constructor requests used after a container
    opening. The body-computability premise remains explicit; the theorem
    handles the beta redex with all constructor parameters substituted. *)
Corollary nested_instantiated_lambda_constructor_accessible environment domain
 declarations constraints kn heads bound rec depth head u
 na sa sb A B body arg values
 (computed:nested_computable_substitution
   (nested_extend_parameter_environment environment domain)
   (fun _=>nested_constructor_candidate declarations constraints kn heads rec depth head u)body)
 (valid:environment values)(admissible:domain values(subst values 0 arg)):
 Acc(nested_typed_inspection_descent declarations constraints kn)
   (nt_constructor heads bound rec depth head u true
     (trans(subst values 0(tApp na sa sb A B(tLambda na sa sb A B body)arg)))).
Proof.
 pose proof(nested_computable_substitution_lambda environment domain _ na sa sb A B body computed)as function.
 exact(function values valid (subst values 0 arg)admissible bound).
Qed.

(** The head-indexed version is used beneath container openings. The
    substitution environment must remain valid when active heads are added;
    this is a premise of the substitution rule, not a kernel assumption. *)
Definition nested_head_substitution_environment :=
 list nested_template_head -> list term -> Prop.
Definition nested_head_substitution_interpretation := list term -> nested_head_candidate.
Definition nested_head_substitution_stable(environment:nested_head_substitution_environment):Prop:=
 forall small large,incl small large -> forall values,environment small values -> environment large values.
Definition nested_head_computable_substitution(environment:nested_head_substitution_environment)
 (candidate:nested_head_substitution_interpretation)(source:term):Prop:=
 forall heads values,environment heads values ->
 nested_parameter_holds(nested_head_candidate_at(candidate values)heads)(trans(subst values 0 source)).

Definition nested_head_substituted_function_candidate
 (domain:list nested_template_head->list term->term->Prop)
 (codomain:nested_head_substitution_interpretation):nested_head_substitution_interpretation:=
 fun values=>nested_head_function_candidate trans(fun heads=>domain heads values)
   (fun arg=>codomain(arg::values)).

(** Ordinary typing constraints do not depend on the active symbolic heads.
    Computability constraints are stable by the candidate extension law. *)
Lemma nested_head_constant_environment_stable(environment:list term->Prop):
 nested_head_substitution_stable(fun _=>environment).
Proof. intros small large included values valid;exact valid. Qed.

Definition nested_head_parameter_domain(typed:list term->term->Prop)
 (candidate:nested_head_substitution_interpretation)
 (heads:list nested_template_head)(values:list term)(arg:term):Prop:=
 typed values arg /\
 nested_parameter_holds(nested_head_candidate_at(candidate values)heads)(trans arg).

Lemma nested_head_extended_environment_stable environment typed candidate
 (stable:nested_head_substitution_stable environment):
 nested_head_substitution_stable(fun heads=>nested_extend_parameter_environment
   (environment heads)(nested_head_parameter_domain typed candidate heads)).
Proof.
 intros small large included values valid. destruct values as[|arg values];[exact valid|].
 destruct valid as[valid[typed_arg computed]]. split.
 - exact(stable small large included values valid).
 - split;[exact typed_arg|]. eapply nested_head_candidate_extension;[exact included|exact computed].
Qed.

Lemma nested_head_extended_variable environment typed candidate:
 nested_head_computable_substitution
   (fun heads=>nested_extend_parameter_environment(environment heads)
     (nested_head_parameter_domain typed candidate heads))
   (fun values=>candidate(tl values))(tRel 0).
Proof.
 intros heads values valid. destruct values as[|arg values];[contradiction|].
 destruct valid as[valid[typed_arg computed]]. change(nested_parameter_holds(nested_head_candidate_at(candidate values)heads)(trans(lift0 0 arg))).
 rw lift0_id. exact computed.
Qed.

Lemma nested_head_substitution_variable environment candidate n
 (lookup:forall heads values,environment heads values -> exists arg,
   nth_error values n=Some arg /\
   nested_parameter_holds(nested_head_candidate_at(candidate values)heads)(trans arg)):
 nested_head_computable_substitution environment candidate(tRel n).
Proof.
 intros heads values valid. destruct(lookup heads values valid)as[arg[found computable]].
 cbn[subst]. rw Nat.sub_0_r found lift0_id. exact computable.
Qed.

Lemma nested_head_substitution_lambda environment domain codomain na sa sb A B body
 (stable:nested_head_substitution_stable environment)
 (computed:nested_head_computable_substitution
   (fun heads=>nested_extend_parameter_environment(environment heads)(domain heads))codomain body):
 nested_head_computable_substitution environment
   (nested_head_substituted_function_candidate domain codomain)(tLambda na sa sb A B body).
Proof.
 intros heads values valid. cbn[subst trans]. apply nested_head_computable_lambda.
 intros future extended arg admissible.
 pose proof(computed future(arg::values)(conj(stable heads future extended values valid)admissible))as result.
 change(nested_parameter_holds(nested_head_candidate_at(codomain(arg::values))future)
   (trans(subst([arg]++values)0 body)))in result.
 rw subst_app_simpl in result. rw trans_subst in result. cbn[map]in result. exact result.
Qed.

Lemma nested_head_substitution_application environment domain codomain na sa sb A B f arg
 (function:nested_head_computable_substitution environment
   (nested_head_substituted_function_candidate domain codomain)f)
 (argument:forall heads values,environment heads values -> domain heads values(subst values 0 arg)):
 nested_head_computable_substitution environment
   (fun values=>codomain(subst values 0 arg::values))(tApp na sa sb A B f arg).
Proof.
 intros heads values valid. cbn[subst trans].
 exact(function heads values valid heads (fun _ member=>member)
   (subst values 0 arg)(argument heads values valid)).
Qed.

Lemma nested_head_substitution_opaque environment source:
 nested_head_computable_substitution environment(fun _=>nested_opaque_head_candidate)source.
Proof. intros heads values valid;exact I. Qed.

(** The application can be made after adding the opening's fresh marker.
    Its argument need only be admissible in that extended head list. *)
Corollary nested_instantiated_lambda_opening_accessible environment domain
 declarations constraints kn heads bound rec depth marker u na sa sb A B body arg values
 (stable:nested_head_substitution_stable environment)
 (computed:nested_head_computable_substitution
   (fun heads=>nested_extend_parameter_environment(environment heads)(domain heads))
   (fun _=>nested_constructor_head_candidate declarations constraints kn rec depth marker u)body)
 (valid:environment heads values)
 (admissible:domain((marker,u)::heads)values(subst values 0 arg)):
 Acc(nested_typed_inspection_descent declarations constraints kn)
   (nt_constructor((marker,u)::heads) bound rec depth marker u true
     (trans(subst values 0(tApp na sa sb A B(tLambda na sa sb A B body)arg)))).
Proof.
 pose proof(nested_head_substitution_lambda environment domain _ na sa sb A B body stable computed)as function.
 exact(function heads values valid ((marker,u)::heads)(fun _ member=>or_intror member)
   (subst values 0 arg)admissible bound).
Qed.
