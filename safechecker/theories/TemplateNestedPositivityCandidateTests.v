(* Distributed under the terms of the MIT license. *)
(** Extracted candidate regressions with kernel-proved termination witnesses:
    owner-free reduction alternatives, Cartesian child combinations, uniform
    recursive replacement and rejection of nonuniform replacement. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityAbstractionCandidates
 TemplateNestedPositivityAbstractionTotal TemplateNestedPositivityAbstractionPreservation
 TemplateNestedPositivityAbstractionNormal TemplateNestedPositivityNormalCheck
 TemplateDirectPositivity PartialFixpoint PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
From Equations Require Import Equations.
Local Open Scope bs_scope.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Derive Signature for nested_abstraction_descent.
Definition nc_name:aname:= {| binder_name:=nAnon; binder_relevance:=Relevant |}.
Definition nc_kn name:kername:=(MPfile ["candidate_test"],name).
Definition nc_owner:=mkInd(nc_kn "owner")0.
Definition nc_marker:=mkInd(nc_kn "marker")0.
Definition nc_foreign:=mkInd(nc_kn "other")0.
Definition nc_leaf:=Ast.tRel 0.
Definition nc_zeta:=Ast.tLetIn nc_name nc_leaf(Ast.tSort Sort.type0)(Ast.tRel 0).
Definition nc_pair:=Ast.mkApps(Ast.tInd nc_foreign []) [nc_zeta;nc_zeta].
Definition nc_uniform:=Ast.mkApps(Ast.tInd nc_owner []) [nc_leaf].
Definition nc_nonuniform:=Ast.mkApps(Ast.tInd nc_owner []) [Ast.tRel 1].
Definition nc_compute t:=nested_abstraction_candidates [] (nc_kn "current") [] []
 nc_owner nc_marker [] 1 [nc_leaf]t.
Lemma nc_leaf_accessible n:Acc(nested_abstraction_descent [])(Ast.tRel n).
Proof. apply nested_abstraction_normal_accessible,nested_abstraction_normal_rel. Qed.
Lemma nc_zeta_accessible:Acc(nested_abstraction_descent [])nc_zeta.
Proof.
 constructor. intros child descended. depelim descended; cbn[nc_zeta AstUtils.decompose_app]in *; try discriminate.
 match goal with H:direct_positivity_reduct _ _=Some _ |- _ =>
   vm_compute in H; injection H as <- end. apply nc_leaf_accessible.
Qed.
Lemma nc_pair_accessible:Acc(nested_abstraction_descent [])nc_pair.
Proof.
 apply nested_accessible_inductive. constructor; [exact nc_zeta_accessible|].
 constructor; [exact nc_zeta_accessible|constructor].
Qed.
Lemma nc_uniform_accessible:Acc(nested_abstraction_descent [])nc_uniform.
Proof. apply nested_accessible_inductive. constructor; [apply nc_leaf_accessible|constructor]. Qed.
Lemma nc_nonuniform_accessible:Acc(nested_abstraction_descent [])nc_nonuniform.
Proof. apply nested_accessible_inductive. constructor; [apply nc_leaf_accessible|constructor]. Qed.
Lemma nc_domain t:Acc(nested_abstraction_descent [])t -> defined(nc_compute t).
Proof.
 intro accessible. destruct(nested_abstraction_candidates_correct [] (nc_kn "current") [] []
   nc_owner nc_marker [] 1 [nc_leaf]t accessible) as [results [[domain result] correct]].
 exact domain.
Qed.
Definition nc_run t accessible:=value(nc_compute t)(nc_domain t accessible).
Definition nc_expected_pair:=nc_pair::nested_candidate_pairs
 (fun x y=>Ast.mkApps(Ast.tInd nc_foreign [])[x;y])[nc_zeta;nc_leaf][nc_zeta;nc_leaf].
Definition nt_candidate_examples:list(bool*bool):=
 [(eqb(nc_run nc_zeta nc_zeta_accessible)[nc_zeta;nc_leaf],true);
  (eqb(nc_run nc_pair nc_pair_accessible)nc_expected_pair,true);
  (eqb(nc_run nc_uniform nc_uniform_accessible)[Ast.tInd nc_marker []],true);
  (eqb(nc_run nc_nonuniform nc_nonuniform_accessible)[],true)].

From MetaRocq.SafeChecker Require Import TemplateNestedPositivityCandidateSearch.
Definition nc_preferred_body source target (_:unit):orec unit(fun _=>bool)bool:=
 nested_candidate_preferred [] (nc_kn "current") [] [] nc_owner nc_marker [] 1 [nc_leaf]source
   (fun output=>o_ret(eqb output target)).
Lemma nc_preferred_domain source target(accessible:Acc(nested_abstraction_descent [])source) :
 defined(computational_pfix(nc_preferred_body source target)tt).
Proof.
 destruct(nested_candidate_preferred_correct (nc_preferred_body source target)
   [] (nc_kn "current") [] [] nc_owner nc_marker [] 1 [nc_leaf]source
   (fun output=>o_ret(eqb output target))accessible
   (fun output _=>ex_intro _ (eqb output target)(returns_ret _)))
   as[accepted [execution correct]].
 assert(returned:computational_pfix(nc_preferred_body source target)tt ↦ accepted).
 { apply(proj1(computational_pfix_graph_iff (nc_preferred_body source target) tt accepted)),orec_returns_graph. exact execution. }
 exact(proj1 returned).
Qed.
Definition nc_preferred_run source target accessible:=
 value(computational_pfix(nc_preferred_body source target)tt)(nc_preferred_domain source target accessible).
Definition nt_candidate_search_examples:list(bool*bool):=
 [(nc_preferred_run nc_zeta nc_zeta nc_zeta_accessible,true);
  (nc_preferred_run nc_zeta nc_leaf nc_zeta_accessible,true);
  (nc_preferred_run nc_uniform(Ast.tInd nc_marker [])nc_uniform_accessible,true);
  (nc_preferred_run nc_nonuniform nc_nonuniform nc_nonuniform_accessible,false);
  (nc_preferred_run nc_pair(Ast.mkApps(Ast.tInd nc_foreign[])[nc_zeta;nc_leaf])nc_pair_accessible,true)].
