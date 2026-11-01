(* Distributed under the terms of the MIT license. *)
(** The production opening frontier uses typed abstraction. This module proves
    the exact split between local computation and repeated openings, and
    connects that split to executions. The decreasing measure for the opening
    frontier is the boundary bound carried by each request: the checker opens
    a container only below the bound of the enclosing opening. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateIndCheck TemplateDirectPositivity TemplateNestedPositivity
 TemplateNestedPositivityReduction TemplateNestedPositivityAbstractionTotal
 TemplateNestedPositivityTotal TemplateNestedPositivityExhaustiveTotal
 TemplateNestedPositivityExhaustive TemplateNestedPositivityOpeningTermination
 TemplateNestedPositivityTypedInspectionTotal TemplateNestedPositivityTypedExhaustive PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool Program.Equality Relations Operators_Properties
 Wellfounded.Inclusion Wellfounded.Inverse_Image Wellfounded.Transitive_Closure.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Definition nested_typed_computation_descent declarations constraints kn child parent : Prop :=
 nested_typed_inspection_descent declarations constraints kn child parent /\
 nested_opens_container child parent=false.
Definition nested_typed_container_descent declarations constraints kn child parent : Prop :=
 nested_typed_inspection_descent declarations constraints kn child parent /\
 nested_opens_container child parent=true.
Definition nested_typed_opening_frontier declarations constraints kn child parent : Prop :=
 exists boundary,
 clos_refl_trans _ (nested_typed_computation_descent declarations constraints kn) boundary parent /\
 nested_typed_container_descent declarations constraints kn child boundary.
Definition nested_typed_opening_local_normalization declarations constraints kn root : Prop :=
 forall node,clos_refl_trans _ (nested_typed_opening_frontier declarations constraints kn) node root ->
 Acc(nested_typed_computation_descent declarations constraints kn)node.

Lemma nested_typed_frontier_inspection_path declarations constraints kn child parent :
 nested_typed_opening_frontier declarations constraints kn child parent ->
 clos_trans _ (nested_typed_inspection_descent declarations constraints kn)child parent.
Proof.
 intros[boundary[path[opened opening]]].
 assert(first:clos_trans _ (nested_typed_inspection_descent declarations constraints kn)child boundary)
   by(now apply t_step).
 clear opening opened. induction path.
 - eapply t_trans;[exact first|apply t_step;exact(proj1 H)].
 - exact first.
 - apply IHpath2,IHpath1;exact first.
Qed.

Lemma nested_typed_computation_inspection_accessible declarations constraints kn root
 (normal:Acc(nested_typed_computation_descent declarations constraints kn)root)
 (opened:forall child,nested_typed_opening_frontier declarations constraints kn child root ->
   Acc(nested_typed_inspection_descent declarations constraints kn)child):
 Acc(nested_typed_inspection_descent declarations constraints kn)root.
Proof.
 assert(finish:forall node,Acc(nested_typed_computation_descent declarations constraints kn)node ->
   clos_refl_trans _ (nested_typed_computation_descent declarations constraints kn)node root ->
   Acc(nested_typed_inspection_descent declarations constraints kn)node).
 { intros node accessible. induction accessible as[node smaller inner]. intro path.
   constructor. intros child edge. destruct(nested_opens_container child node)eqn:opening.
   - apply opened. exists node. split;[exact path|now split].
   - apply(inner child(conj edge opening)). eapply rt_trans;[|exact path].
     apply rt_step. now split. }
 apply finish;[exact normal|apply rt_refl].
Qed.

Theorem nested_typed_inspection_accessibility_split declarations constraints kn root :
 Acc(nested_typed_inspection_descent declarations constraints kn)root <->
 Acc(nested_typed_opening_frontier declarations constraints kn)root /\
 nested_typed_opening_local_normalization declarations constraints kn root.
Proof.
 split.
 - intro accessible. split.
   + eapply Acc_incl;[intros child parent;apply nested_typed_frontier_inspection_path|].
     now apply Acc_clos_trans.
   + intros node path. eapply Acc_incl;[intros child parent edge;exact(proj1 edge)|].
     eapply nested_path_accessible;[|exact accessible].
     clear accessible. induction path.
     * pose proof(nested_typed_frontier_inspection_path _ _ _ _ _ H)as steps.
       now apply clos_t_clos_rt.
     * apply rt_refl.
     * eapply rt_trans;eassumption.
 - intros[openings normal]. revert normal.
   induction openings as[root children outer]. intro normal.
   apply nested_typed_computation_inspection_accessible.
   + apply normal,rt_refl.
   + intros child frontier. apply(outer child frontier).
     intros descendant reachable. apply normal.
     eapply rt_trans;[exact reachable|now apply rt_step].
Qed.

Theorem nested_typed_inspection_opening_measure {A} declarations constraints kn root
 (order:A->A->Prop)(wellfounded:well_founded order)(measure:nested_template_request->A)
 (decreases:forall child parent,nested_typed_opening_frontier declarations constraints kn child parent ->
   order(measure child)(measure parent))
 (normal:nested_typed_opening_local_normalization declarations constraints kn root):
 Acc(nested_typed_inspection_descent declarations constraints kn)root.
Proof.
 apply(proj2(nested_typed_inspection_accessibility_split declarations constraints kn root)). split;[|exact normal].
 clear normal. pose proof(wellfounded(measure root))as accessible.
 remember(measure root)as value eqn:measured. revert root measured.
 induction accessible as[value children ih]. intros root measured. subst value.
 constructor. intros child edge. eapply ih;[exact(decreases _ _ edge)|reflexivity].
Qed.

Corollary nested_typed_inspection_opening_rank declarations constraints kn root (rank:nested_template_request->nat)
 (decreases:forall child parent,nested_typed_opening_frontier declarations constraints kn child parent -> rank child<rank parent)
 (normal:nested_typed_opening_local_normalization declarations constraints kn root):
 Acc(nested_typed_inspection_descent declarations constraints kn)root.
Proof.
 eapply nested_typed_inspection_opening_measure;[exact lt_wf|exact decreases|exact normal].
Qed.
Corollary nested_typed_exhaustive_opening_terminates declarations constraints kn instance arities q
 (sources:nested_typed_sources_ready declarations constraints kn)
 (openings:Acc(nested_typed_opening_frontier declarations constraints kn)q)
 (normal:nested_typed_opening_local_normalization declarations constraints kn q)
 (inspected:nested_inspection_request q):
 exists result,graph(nested_typed_exhaustive_body declarations constraints kn instance arities)q result.
Proof.
 eapply nested_typed_inspection_total;[exact sources| |exact inspected].
 apply(proj2(nested_typed_inspection_accessibility_split declarations constraints kn q)). now split.
Qed.

Lemma nested_typed_computation_bound declarations constraints kn child parent :
 nested_typed_computation_descent declarations constraints kn child parent ->
 nested_request_bound child=nested_request_bound parent.
Proof. intros[edge opening]. revert opening. destruct edge;cbn;trivial;discriminate. Qed.

Lemma nested_typed_container_bound declarations constraints kn child parent :
 nested_typed_container_descent declarations constraints kn child parent ->
 nested_bound_lt(nested_request_bound child)(nested_request_bound parent).
Proof.
 intros[edge opening]. revert opening. destruct edge;cbn;try discriminate.
 intros _. now apply nested_bound_admits_lt.
Qed.

Lemma nested_typed_frontier_bound declarations constraints kn child parent :
 nested_typed_opening_frontier declarations constraints kn child parent ->
 nested_bound_lt(nested_request_bound child)(nested_request_bound parent).
Proof.
 intros[boundary[path opening]].
 assert(same:nested_request_bound boundary=nested_request_bound parent).
 { clear opening. induction path as[x y step| |x y z _ first _ second].
   - exact(nested_typed_computation_bound _ _ _ _ _ step).
   - reflexivity.
   - now rw first. }
 rw -same. exact(nested_typed_container_bound _ _ _ _ _ opening).
Qed.

(** Repeated openings terminate for every request. *)
Theorem nested_typed_opening_frontier_wf declarations constraints kn :
 well_founded(nested_typed_opening_frontier declarations constraints kn).
Proof.
 eapply wf_incl;[|exact(wf_inverse_image _ _ _ nested_request_bound nested_bound_lt_wf)].
 intros child parent frontier. exact(nested_typed_frontier_bound _ _ _ _ _ frontier).
Qed.

(** Inspection therefore terminates wherever local computation does. *)
Corollary nested_typed_inspection_bounded_accessible declarations constraints kn root
 (normal:nested_typed_opening_local_normalization declarations constraints kn root):
 Acc(nested_typed_inspection_descent declarations constraints kn)root.
Proof.
 exact(nested_typed_inspection_opening_measure declarations constraints kn root
   nested_bound_lt nested_bound_lt_wf nested_request_bound
   (nested_typed_frontier_bound declarations constraints kn) normal).
Qed.
