(* Distributed under the terms of the MIT license. *)
(** Boundary tests for the exact accessibility split. These raw, untyped terms
    assert no PCUIC well-formedness or normalization witness. A beta loop has
    no opening edges but fails local computation accessibility. Conversely,
    inspection terminates at a lambda even if its unvisited body loops; source
    accessibility would impose an unnecessarily stronger condition there.
    Only individual steps and proofs are evaluated, never the looping worker. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateDirectPositivity TemplateNestedPositivity
 TemplateNestedPositivityReduction TemplateNestedPositivityAbstractionTotal
 TemplateNestedPositivityTotal TemplateNestedPositivityOpeningTermination.
From Stdlib Require Import ssreflect ssrbool Program.Equality Relations.

Definition phase_name : kername := (MPfile ["opening_termination"],"self").
Definition phase_binder := {|binder_name:=nAnon;binder_relevance:=Relevant|}.
Definition phase_self := Ast.tInd(mkInd phase_name 0) [].
Definition phase_lambda := Ast.tLambda phase_binder phase_self (Ast.mkApps(Ast.tRel 0)[Ast.tRel 0]).
Definition phase_omega := Ast.mkApps phase_lambda [phase_lambda].
Definition phase_loop := nt_argument [] None [] 0 phase_omega.
Definition phase_terminal := nt_argument [] None [] 0 (Ast.tLambda phase_binder phase_self phase_omega).

Lemma phase_loop_reduces : nested_template_reduct [] phase_omega=Some phase_omega.
Proof. vm_compute. reflexivity. Qed.
Lemma phase_loop_edge : nested_computation_descent [] phase_name phase_loop phase_loop.
Proof.
 split;[apply nid_argument_reduction;[exact phase_loop_reduces|vm_compute;reflexivity]|reflexivity].
Qed.
Lemma phase_loop_not_normal : ~Acc(nested_computation_descent [] phase_name)phase_loop.
Proof.
 intro accessible. remember phase_loop as root eqn:same.
 induction accessible as[root children ih]. subst root. apply(ih _ phase_loop_edge). reflexivity.
Qed.
Lemma phase_loop_step child : nested_inspection_descent [] phase_name child phase_loop -> child=phase_loop.
Proof.
 intro edge. unfold phase_loop in edge.
 dependent destruction edge;try discriminate;reflexivity.
Qed.
Lemma phase_loop_no_opening child : ~nested_opening_frontier [] phase_name child phase_loop.
Proof.
 intros[boundary[path[edge opened]]].
 assert(stable:forall x y,clos_refl_trans _ (nested_computation_descent [] phase_name)x y ->
   y=phase_loop -> x=phase_loop).
 { intros x y reach. induction reach;intro same.
   - subst y. exact(phase_loop_step _ (proj1 H)).
   - exact same.
   - now apply IHreach1,IHreach2. }
 pose proof(stable _ _ path eq_refl)as same. subst boundary.
 pose proof(phase_loop_step _ edge)as same. subst child. discriminate opened.
Qed.
Example phase_loop_opening_accessible : Acc(nested_opening_frontier [] phase_name)phase_loop.
Proof. constructor. intros child edge. exfalso. exact(phase_loop_no_opening _ edge). Qed.
Example phase_loop_not_inspection_accessible : ~Acc(nested_inspection_descent [] phase_name)phase_loop.
Proof.
 intro accessible. destruct(proj1(nested_inspection_accessibility_split _ _ _)accessible)as[_ normal].
 apply phase_loop_not_normal,normal,rt_refl.
Qed.

Example phase_terminal_inspection_accessible : Acc(nested_inspection_descent [] phase_name)phase_terminal.
Proof.
 constructor. intros child edge. unfold phase_terminal in edge.
 dependent destruction edge;discriminate.
Qed.
Example phase_terminal_source_not_accessible :
 ~Acc(nested_abstraction_descent [])(nested_inspection_term phase_terminal).
Proof.
 intro accessible. apply phase_loop_not_normal,nested_source_computation_accessible.
 eapply Acc_inv;[exact accessible|apply nad_lambda_body].
Qed.
Example phase_terminal_opening_conditions :
 Acc(nested_opening_frontier [] phase_name)phase_terminal /\
 nested_opening_local_normalization [] phase_name phase_terminal.
Proof.
 apply(proj1(nested_inspection_accessibility_split _ _ _)).
 exact phase_terminal_inspection_accessible.
Qed.
