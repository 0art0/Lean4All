(* Distributed under the terms of the MIT license. *)
(** Abstraction preserves accessibility through head computation and the source
    children inspected by the worker. Marker heads need no typing judgment.
    Substitution and recursive container opening are separate steps. *)
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateDirectPositivity TemplateNestedPositivity
 TemplateNestedPositivityAbstraction TemplateNestedPositivityAbstractionTotal
 TemplateNestedPositivityAbstractionReflection PartialFixpoint.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Lemma nested_accessible_product declarations na A B
 (dom:Acc(nested_abstraction_descent declarations) A)
 (body:Acc(nested_abstraction_descent declarations) B) :
 Acc(nested_abstraction_descent declarations)(Ast.tProd na A B).
Proof.
 constructor. intros next edge. depelim edge; try assumption; discriminate.
Qed.
Lemma nested_accessible_lambda declarations na A B
 (dom:Acc(nested_abstraction_descent declarations) A)
 (body:Acc(nested_abstraction_descent declarations) B) :
 Acc(nested_abstraction_descent declarations)(Ast.tLambda na A B).
Proof.
 constructor. intros next edge. depelim edge; try assumption; discriminate.
Qed.
Lemma nested_accessible_inductive declarations ind u args
 (children:All(Acc(nested_abstraction_descent declarations)) args) :
 Acc(nested_abstraction_descent declarations)(Ast.mkApps(Ast.tInd ind u) args).
Proof.
 constructor. intros next edge. remember(Ast.mkApps(Ast.tInd ind u) args) as source eqn:form in edge.
 destruct edge as [na A B|na A B|na A B|na A B|t ind' u' args' arg shape member|t next step].
 - destruct args;discriminate form.
 - destruct args;discriminate form.
 - destruct args;discriminate form.
 - destruct args;discriminate form.
 - subst t. rw (AstUtils.decompose_app_mkApps (Ast.tInd ind u) args ltac:(reflexivity)) in shape.
   injection shape as <- <- <-. destruct(All_In _ _ _ member children) as [accessible]. exact accessible.
 - subst t. destruct args; discriminate step.
Qed.

Lemma nested_raw_abstraction_accessible declarations owner marker u nrec :
 forall parameters source output,
 nested_raw_abstraction declarations owner marker u nrec parameters source output ->
 Acc(nested_abstraction_descent declarations) source ->
 Acc(nested_abstraction_descent declarations) output.
Proof.
 fix reflect 4. intros parameters source output abstracted accessible. destruct abstracted.
 - exact accessible.
 - apply nested_accessible_inductive,All_skipn,In_All. intros arg member.
   eapply Acc_inv; [exact accessible|]. eapply nad_argument;eassumption.
 - apply nested_accessible_inductive.
   assert(inputs:All(Acc(nested_abstraction_descent declarations)) args).
   { apply In_All. intros arg member. eapply Acc_inv;[exact accessible|].
     eapply nad_argument;eassumption. }
   clear e n accessible. revert inputs.
   induction a as [|arg out args output child children ih].
   + constructor.
   + intro inputs. destruct(nested_all_uncons inputs) as [head tail].
     constructor; [exact(reflect _ _ _ child head)|exact(ih tail)].
 - apply nested_accessible_product.
   + eapply reflect;[exact abstracted1|]. eapply Acc_inv;[exact accessible|constructor].
   + eapply reflect;[exact abstracted2|]. eapply Acc_inv;[exact accessible|constructor].
 - apply nested_accessible_lambda.
   + eapply reflect;[exact abstracted1|]. eapply Acc_inv;[exact accessible|constructor].
   + eapply reflect;[exact abstracted2|]. eapply Acc_inv;[exact accessible|constructor].
 - eapply reflect;[exact abstracted|]. eapply Acc_inv;[exact accessible|].
   now apply nad_reduction.
Qed.

Corollary template_nested_abstraction_output_accessible declarations kn instance arities
 owner marker u nrec parameters source output
 (accessible:Acc(nested_abstraction_descent declarations) source)
 (execution:template_nested_positivity declarations kn instance arities
   (nt_abstract owner marker u nrec parameters source) ↦ Some output) :
 Acc(nested_abstraction_descent declarations) output.
Proof.
 pose proof(proj2(computational_pfix_graph_iff _ _ _) execution) as checked.
 destruct(nested_template_abstraction_sound declarations kn instance arities
   _ _ _ _ _ _ _ checked) as [abstracted].
 exact(nested_raw_abstraction_accessible _ _ _ _ _ _ _ _ abstracted accessible).
Qed.
