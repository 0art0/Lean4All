(* Distributed under the terms of the MIT license. *)
(** Parameter accessibility is stable when container opening adds active
    symbolic heads. The proof simulates every inspection edge with the larger
    head list by an edge with the smaller list, including fresh-marker and
    typed-abstraction obligations. No property of proof bodies is required.

    This supplies head-extension closure for the parameter candidates. It does
    not establish computability of arbitrary typed container declarations. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateDirectPositivity
 TemplateNestedPositivity TemplateNestedPositivityReduction
 TemplateNestedPositivityTypedInspectionTotal TemplateNestedPositivityTypedExhaustive
 TemplateNestedPositivityParameterComputability.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Lemma nested_heads_inactive_incl small large head
 (included:incl small large)
 (inactive:existsb(fun h:nested_template_head=>eqb h head)large=false):
 existsb(fun h=>eqb h head)small=false.
Proof.
 destruct(existsb(fun h:nested_template_head=>eqb h head)small)eqn:present;[|reflexivity].
 apply existsb_exists in present. destruct present as[h[member same]].
 assert(active:existsb(fun h:nested_template_head=>eqb h head)large=true).
 { apply existsb_exists. exists h. split;[now apply included|exact same]. }
 congruence.
Qed.

Lemma nested_fresh_heads_incl declarations kn marker small large args sources
 (included:incl small large)
 (fresh:nested_template_freshb declarations kn marker large args sources=true):
 nested_template_freshb declarations kn marker small args sources=true.
Proof.
 unfold nested_template_freshb in *.
 apply andb_true_iff in fresh as[fresh source].
 apply andb_true_iff in fresh as[fresh actual].
 apply andb_true_iff in fresh as[fresh heads].
 apply andb_true_iff in fresh as[missing different].
 repeat match goal with |- _ && _ = true => apply andb_true_iff;split end;try assumption.
 apply forallb_forall. intros h member.
 apply (proj1(forallb_forall _ _)heads). now apply included.
Qed.

Inductive nested_inspection_heads_extension :
 nested_template_request -> nested_template_request -> Prop :=
| nihe_argument small large bound rec depth t : incl small large ->
 nested_inspection_heads_extension(nt_argument small bound rec depth t)(nt_argument large bound rec depth t)
| nihe_constructor small large bound rec depth head u reduce t : incl small large ->
 nested_inspection_heads_extension(nt_constructor small bound rec depth head u reduce t)
   (nt_constructor large bound rec depth head u reduce t).

Lemma nested_heads_incl_cons (head:nested_template_head) small large
 (included:incl small large):incl(head::small)(head::large).
Proof. intros h[<-|member];[now left|right;now apply included]. Qed.

Lemma nested_inspection_reduct_heads_incl declarations kn small large t result
 (included:incl small large)
 (reduced:nested_inspection_reduct declarations kn large t=Some result):
 nested_inspection_reduct declarations kn small t=Some result.
Proof.
 unfold nested_inspection_reduct in *.
 destruct(nested_elimination_head t);cbn in *;[|exact reduced].
 destruct(nested_opened kn large)eqn:open_large;[discriminate reduced|].
 destruct(nested_opened kn small)eqn:open_small;[|exact reduced].
 unfold nested_opened in *. apply existsb_exists in open_small as[h[member test]].
 assert(contra:existsb(fun h=>negb(eqb(fst h).(inductive_mind)kn))large=true)
   by(apply existsb_exists;exists h;split;[now apply included|exact test]).
 congruence.
Qed.

Section Transport.
Context(declarations:Ast.Env.global_declarations)(constraints:nested_positivity_environment)(kn:kername).
Let descent:=nested_typed_inspection_descent declarations constraints kn.

Lemma nested_typed_inspection_heads_step small large child
 (extended:nested_inspection_heads_extension small large)
 (edge:descent child large):
 exists original,descent original small /\ nested_inspection_heads_extension original child.
Proof.
 destruct edge;inversion extended;subst.
 all: eexists;split;[|econstructor;first[eassumption|eapply nested_heads_incl_cons;eassumption]].
 all: econstructor;eauto using nested_heads_inactive_incl,nested_fresh_heads_incl,nested_inspection_reduct_heads_incl.
Qed.

Theorem nested_typed_inspection_heads_accessible small
 (normal:Acc descent small):
 forall large,nested_inspection_heads_extension small large -> Acc descent large.
Proof.
 induction normal as[small children ih]. intros large extended.
 constructor. intros child edge.
 destruct(nested_typed_inspection_heads_step small large child extended edge)
   as[original[step child_extended]].
 exact(ih original step child child_extended).
Qed.

Corollary nested_argument_candidate_heads small large rec depth t
 (included:incl small large)
 (computed:nested_parameter_holds(nested_argument_candidate declarations constraints kn small rec depth)t):
 nested_parameter_holds(nested_argument_candidate declarations constraints kn large rec depth)t.
Proof. intro bound. eapply nested_typed_inspection_heads_accessible;[exact(computed bound)|now constructor]. Qed.

Corollary nested_constructor_candidate_heads small large rec depth head u t
 (included:incl small large)
 (computed:nested_parameter_holds(nested_constructor_candidate declarations constraints kn small rec depth head u)t):
 nested_parameter_holds(nested_constructor_candidate declarations constraints kn large rec depth head u)t.
Proof. intro bound. eapply nested_typed_inspection_heads_accessible;[exact(computed bound)|now constructor]. Qed.

(** An active recursive head is terminal for argument inspection regardless
    of its supplied arguments. This states termination, not acceptance. *)
Lemma nested_typed_argument_active_accessible (heads:list nested_template_head) (bound : nested_bound) rec depth ind u args
 (active:existsb(fun h=>eqb h(ind,u))heads=true):
 Acc descent(nt_argument heads bound rec depth(Ast.mkApps(Ast.tInd ind u)args)).
Proof.
 constructor. intros child edge. destruct args;cbn[Ast.mkApps]in edge;
 inversion edge;subst;clear edge. all: try match goal with r:nested_inspection_reduct _ _ _ _=Some _ |- _ => apply nested_inspection_reduct_selected in r end.
 all: try match goal with reduced:nested_template_reduct _ _=Some _ |- _ =>
   cbn[nested_template_reduct nested_template_reduction_guard direct_positivity_reduct]in reduced;
   discriminate reduced end.
 all: match goal with shape:AstUtils.decompose_app _=(_,_) |- _ =>
   cbn[AstUtils.decompose_app]in shape;injection shape as <- <- end.
 all: congruence.
Qed.

Lemma nested_typed_constructor_inductive_accessible heads bound rec depth head u reduce ind v args:
 Acc descent(nt_constructor heads bound rec depth head u reduce(Ast.mkApps(Ast.tInd ind v)args)).
Proof.
 constructor. intros child edge. destruct args;cbn[Ast.mkApps]in edge;
 inversion edge;subst;clear edge. all: try match goal with r:nested_inspection_reduct _ _ _ _=Some _ |- _ => apply nested_inspection_reduct_selected in r end.
 all: match goal with reduced:nested_template_reduct _ _=Some _ |- _ =>
   cbn[nested_template_reduct nested_template_reduction_guard direct_positivity_reduct]in reduced;
   discriminate reduced end.
Qed.
End Transport.
