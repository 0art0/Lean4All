(* Distributed under the terms of the MIT license. *)
(** Executable checks of mutual-member bounds and proof-irrelevant parameters. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateDeclarationUniformity
 TemplateDeclarationUniformitySpec TemplateNestedPositivityTypedAbstraction
 TemplateNestedPositivityTypedCandidates TemplateNestedPositivityAbstractionCandidates TemplateNestedPositivityTypedCandidatesTests
 TemplateNestedPositivityTypedUniform TemplateNestedPositivityTypedUniformTests
 TemplateConversion TemplateConversionTwoContexts TemplateConversionFoundations
 TemplateConversionTestFixtures PartialFixpoint PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Import TemplateConversionTranslation.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Module MutualSource.
Definition kn := (MPfile [], "UniformMutual").
Definition owner := mkInd kn 0.
Definition marker := mkInd (MPfile [], "UniformMarker") 0.
Definition arity : Ast.Env.one_inductive_body :=
 {| Ast.Env.ind_name := "member"; Ast.Env.ind_indices := [];
    Ast.Env.ind_sort := Sort.type0; Ast.Env.ind_type := Ast.tSort Sort.type0;
    Ast.Env.ind_kelim := IntoAny; Ast.Env.ind_ctors := []; Ast.Env.ind_projs := [];
    Ast.Env.ind_relevance := Relevant |}.
Definition block : Ast.Env.mutual_inductive_body :=
 {| Ast.Env.ind_finite := Finite; Ast.Env.ind_npars := 0; Ast.Env.ind_npars_rec := 0;
    Ast.Env.ind_params := []; Ast.Env.ind_bodies := [arity; arity];
    Ast.Env.ind_universes := Monomorphic_ctx; Ast.Env.ind_variance := None |}.
Definition declarations : Ast.Env.global_declarations := [(kn, Ast.Env.InductiveDecl block)].
Definition run := template_split_run declarations typed_uniform_test_universes.
Definition source := Ast.tInd (mkInd kn 1) [].
Definition result := Ast.tInd marker [].
Lemma classified : nested_source_sort_with run [] source ↦ Some (Sort.super (subst_instance_sort [] Sort.type0)).
Proof.
 unfold nested_source_sort_with. eapply hasdef_bind.
 - apply template_split_graph_value; solve_partial_graph.
 - apply template_split_graph_value; solve_partial_graph.
Qed.
Lemma second_member_accepted :
 declaration_uniform_abstraction declarations run owner marker [] 2 0 [] [] source ↦ Some result.
Proof.
 apply (proj1 (computational_pfix_graph_iff _ _ _)), orec_returns_graph.
 cbn [declaration_uniform_body]. eapply orec_returns_bind.
 - apply nested_candidate_lift_returns. exact classified.
 - change (orec_returns (declaration_uniform_body declarations run owner marker [] 2 0)
     (orec_bind (o_lift (nested_typed_uniform_with run [] [] []))
      (fun uniform => o_ret (match uniform with Some true => Some result | _ => None end))) (Some result)).
   eapply orec_returns_bind.
   + apply nested_candidate_lift_returns, hasdef_ret.
   + constructor.
Qed.
Lemma member_outside_block_rejected :
 declaration_uniform_abstraction declarations run owner marker [] 1 0 [] [] source ↦ None.
Proof.
 apply (proj1 (computational_pfix_graph_iff _ _ _)), orec_returns_graph.
 cbn [declaration_uniform_body]. eapply orec_returns_bind.
 - apply nested_candidate_lift_returns. exact classified.
 - change (orec_returns (declaration_uniform_body declarations run owner marker [] 1 0) (o_ret (None : option Ast.term)) (None : option Ast.term)).
   constructor.
Qed.
End MutualSource.

Module ProofParameters.
Import RecursiveProofUniformity.
Lemma proof_parameter_values_remain_opaque :
 declaration_uniform_abstraction declarations run owner marker [] 1 2 context formal source ↦ Some result.
Proof.
 apply (proj1 (computational_pfix_graph_iff _ _ _)), orec_returns_graph.
 cbn [declaration_uniform_body]. eapply orec_returns_bind.
 - apply nested_candidate_lift_returns. exact source_classified.
 - change (orec_returns (declaration_uniform_body declarations run owner marker [] 1 2)
     (orec_bind (o_lift (nested_typed_uniform_with run context [Ast.tRel 2; Ast.tRel 0] formal))
      (fun uniform => o_ret (match uniform with Some true => Some result | _ => None end))) (Some result)).
   eapply orec_returns_bind.
   + apply nested_candidate_lift_returns. exact proof_prefix_uniform.
   + constructor.
Qed.
End ProofParameters.
