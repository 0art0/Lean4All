(* Distributed under the terms of the MIT license. *)
(** Candidate fallback and recursive-head uniformity must keep proofs opaque,
    including after the preferred field check rejects its result. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityTypedUniform
 TemplateNestedPositivityTypedAbstraction TemplateNestedPositivityTypedAbstractionSpec
 TemplateNestedPositivityTypedCandidates TemplateNestedPositivityTypedUniformTests
 TemplateNestedPositivityHelperDomainTests TemplateNestedPositivityAbstractionCandidates
 TemplateConversionFoundations TemplateConversion TemplateConversionTwoContexts
 TemplateConversionTestFixtures PartialFixpoint PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Import TemplateConversionTranslation.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Module ProofFallback.
Import LoopUniform.
Definition rejected_body(_:unit):orec unit(fun _=>bool)bool:=
 nested_typed_candidate_preferred loop_declarations
 (template_split_run loop_declarations typed_uniform_test_universes)
 unused_owner unused_marker [] 1 loop_proof_context[Ast.tRel 0]
 (trans PCUICNestedPositivityProofCertificateTests.NestedSPropCycle.loop_term)(fun _=>o_ret false).
Lemma rejected_proof_fallback_terminates:computational_pfix rejected_body tt ↦ false.
Proof.
 apply(proj1(@computational_pfix_graph_iff unit(fun _=>bool)rejected_body tt false)),orec_returns_graph.
 unfold rejected_body. apply nested_typed_proof_fallback_rejects.
 - exact looping_proof_classified.
 - constructor.
Qed.
End ProofFallback.

Module RecursiveProofUniformity.
Definition owner:=mkInd(MPfile [],"ProofUniformContainer")0.
Definition marker:=mkInd(MPfile [],"ProofUniformMarker")0.
Definition params:=trans_local[proof_first_decl;proof_type_decl].
Definition body:Ast.Env.one_inductive_body:={|
 Ast.Env.ind_name:="ProofUniformContainer";
 Ast.Env.ind_indices:=[];Ast.Env.ind_sort:=Sort.type0;
 Ast.Env.ind_type:=Ast.tProd proof_type_name(Ast.tSort sSProp)
   (Ast.tProd proof_value_name(Ast.tRel 0)(Ast.tSort Sort.type0));
 Ast.Env.ind_kelim:=IntoAny;
 Ast.Env.ind_ctors:=[];Ast.Env.ind_projs:=[];Ast.Env.ind_relevance:=Relevant|}.
Definition block:Ast.Env.mutual_inductive_body:={|
 Ast.Env.ind_finite:=Finite;Ast.Env.ind_npars:=2; Ast.Env.ind_npars_rec := 2;Ast.Env.ind_params:=params;
 Ast.Env.ind_bodies:=[body];Ast.Env.ind_universes:=Monomorphic_ctx;Ast.Env.ind_variance:=None|}.
Definition declarations:Ast.Env.global_declarations:=[(owner.(inductive_mind),Ast.Env.InductiveDecl block)].
Definition run:=template_split_run declarations typed_uniform_test_universes.
Definition context:=trans_local proof_variables_context.
Definition formal:=[Ast.tRel 2;Ast.tRel 1].
Definition source:=Ast.mkApps(Ast.tInd owner [])[Ast.tRel 2;Ast.tRel 0].
Definition result:=Ast.tInd marker [].
Lemma source_classified:nested_source_sort_with run context source ↦ Some(Sort.super(subst_instance_sort [] Sort.type0)).
Proof.
 unfold nested_source_sort_with. eapply hasdef_bind.
 - apply template_split_graph_value;solve_partial_graph.
 - apply template_split_graph_value;solve_partial_graph.
Qed.
Lemma proof_prefix_uniform:nested_typed_uniform_with run context[Ast.tRel 2;Ast.tRel 0]formal ↦ Some true.
Proof.
 unfold formal. cbn[nested_typed_uniform_with]. eapply hasdef_bind.
 - unfold infer_template_conversion_with.
   repeat(eapply hasdef_bind;[apply template_split_graph_value;solve_partial_graph|]).
   apply template_split_graph_value;solve_partial_graph.
 - eapply hasdef_bind.
   + unfold infer_template_conversion_with.
     repeat(eapply hasdef_bind;[apply template_split_graph_value;solve_partial_graph|]).
     apply template_split_graph_value;solve_partial_graph.
   + apply hasdef_ret.
Qed.
Lemma recursive_proof_abstracted:
 nested_typed_abstraction declarations run owner marker [] 2 context formal source ↦ Some result.
Proof.
 apply(proj1(computational_pfix_graph_iff _ _ _)),orec_returns_graph.
 cbn[nested_typed_abstraction_body]. eapply orec_returns_bind.
 - apply nested_candidate_lift_returns. exact source_classified.
 - change(orec_returns(nested_typed_abstraction_body declarations run owner marker [] 2)
   (orec_bind(o_lift(nested_typed_uniform_with run context[Ast.tRel 2;Ast.tRel 0]formal))
     (fun uniform=>o_ret(match uniform with Some true=>Some result|_=>None end)))(Some result)).
   eapply orec_returns_bind;[apply nested_candidate_lift_returns;exact proof_prefix_uniform|constructor].
Qed.
Lemma recursive_proof_candidates:
 nested_typed_candidates declarations run owner marker [] 2 context formal source ↦ [result].
Proof.
 apply(proj1(computational_pfix_graph_iff _ _ _)),orec_returns_graph.
 cbn[nested_typed_candidate_body]. eapply orec_returns_bind.
 - apply nested_candidate_lift_returns. exact source_classified.
 - change(orec_returns(nested_typed_candidate_body declarations run owner marker [] 2)
   (orec_bind(orec_bind(o_lift(nested_typed_uniform_with run context[Ast.tRel 2;Ast.tRel 0]formal))
     (fun uniform=>o_ret(match uniform with Some true=>[result]|_=>[]end)))(fun results=>o_ret results))[result]).
   eapply orec_returns_bind.
   + eapply orec_returns_bind;[apply nested_candidate_lift_returns;exact proof_prefix_uniform|constructor].
   + constructor.
Qed.
Lemma recursive_proof_specification:
 ∥nested_typed_raw_abstraction declarations run owner marker [] 2 context formal source result∥.
Proof. apply nested_typed_abstraction_sound. exact recursive_proof_abstracted. Qed.
End RecursiveProofUniformity.
