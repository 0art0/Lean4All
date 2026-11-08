(* Distributed under the terms of the MIT license. *)
(** Executable proof-irrelevant uniformity regressions. Inference must compare
    proposition types, but must not unfold either proof value. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuard.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityTypedUniform TemplateNestedPositivityTypedAbstraction
 TemplateNestedPositivityHelperDomainTests PCUICNestedPositivityTypedAbstraction PCUICNestedPositivityProofCertificateTests
 TemplateConversionTestFixtures TemplateConversionTwoContexts TemplateConversion
 TemplateConversionFoundations TemplateConversionEnvironmentModel PartialFixpointGraph.
From MetaRocq.SafeChecker Require PartialFixpoint.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Import TemplateConversionTranslation TemplateConversionEnvironment.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Definition typed_uniform_test_universes:template_universe_comparison:={|
 template_sort_compare:=fun s r=>Some(eqb s r);
 template_sort_leq:=fun s r=>Some(eqb s r);
 template_instance_compare:=fun u v=>Some(eqb u v);
 template_retroknowledge:=MetaRocq.Common.Environment.Retroknowledge.empty;
 template_quot_names:=[]|}.
Ltac uniform_join :=
 unfold template_join_with; refine (proj1 (PartialFixpoint.computational_pfix_graph_iff _ _ _) _);
 unfold graph; apply orec_returns_graph; cbn [template_join_step];
 repeat (eapply orec_returns_bind; [refine (test_o_lift_returns _ _ _ _);
   apply template_split_graph_value; solve_partial_graph|]; cbv beta iota);
 cbn; constructor.
Ltac uniform_infer :=
 unfold infer_template_conversion_with;
 repeat (eapply hasdef_bind;[first[apply template_split_graph_value;solve_partial_graph|uniform_join]|];cbv beta iota);
 first[apply hasdef_ret|apply template_split_graph_value;solve_partial_graph].
Lemma proof_variables_typed_uniform:
 nested_typed_uniform_with(template_split_run [] typed_uniform_test_universes)
 (trans_local proof_variables_context)[Ast.tRel 0][Ast.tRel 1] ↦ Some true.
Proof.
 cbn[nested_typed_uniform_with]. eapply hasdef_bind.
 - uniform_infer.
 - apply hasdef_ret.
Qed.

Definition distinct_proof_types_context:PCUICAst.PCUICEnvironment.context:=
 [vass proof_value_name sSProp(tRel 1);vass proof_value_name sSProp(tRel 1);
  proof_type_decl;proof_type_decl].
Lemma different_proof_types_rejected:
 nested_typed_uniform_with(template_split_run [] typed_uniform_test_universes)
 (trans_local distinct_proof_types_context)[Ast.tRel 0][Ast.tRel 1] ↦ Some false.
Proof.
 cbn[nested_typed_uniform_with]. eapply hasdef_bind.
 - uniform_infer.
 - apply hasdef_ret.
Qed.
Lemma unknown_proof_rejected:
 nested_typed_uniform_with(template_split_run [] typed_uniform_test_universes)
 (trans_local proof_variables_context)[Ast.tRel 100][Ast.tRel 1] ↦ None.
Proof.
 cbn[nested_typed_uniform_with]. eapply hasdef_bind.
 - unfold infer_template_conversion_with.
   eapply hasdef_bind;[apply template_split_graph_value;solve_partial_graph|apply hasdef_ret].
 - apply hasdef_ret.
Qed.

Module LoopUniform.
Import NestedSPropCycle.
Definition loop_declarations:=
 match trans_global_decls cycle_env.1.(PCUICEnvironment.declarations)with
 | Some ds=>ds|None=>[]end.
Definition loop_proof_context:Ast.Env.context:=
 [{|TemplateBasicAst.decl_name:=cycle_irrelevant_name;TemplateBasicAst.decl_body:=None;TemplateBasicAst.decl_type:=trans cycle_U|}].
Lemma looping_proof_typed_uniform:
 nested_typed_uniform_with(template_split_run loop_declarations typed_uniform_test_universes)
 loop_proof_context[trans loop_term][Ast.tRel 0] ↦ Some true.
Proof.
 cbn[nested_typed_uniform_with]. eapply hasdef_bind.
 - uniform_infer.
 - apply hasdef_ret.
Qed.
Lemma looping_proof_classified:
 nested_source_sort_with(template_split_run loop_declarations typed_uniform_test_universes)
 loop_proof_context(trans loop_term) ↦ Some sSProp.
Proof.
 unfold nested_source_sort_with. eapply hasdef_bind.
 - apply template_split_graph_value;solve_partial_graph.
 - apply template_split_graph_value;solve_partial_graph.
Qed.
Definition unused_owner:inductive:=mkInd(MPfile [],"UniformOwner")0.
Definition unused_marker:inductive:=mkInd(MPfile [],"UniformMarker")0.
Lemma looping_proof_abstraction_opaque:
 nested_typed_abstraction loop_declarations
 (template_split_run loop_declarations typed_uniform_test_universes)
 unused_owner unused_marker [] 1 loop_proof_context [Ast.tRel 0](trans loop_term) ↦ Some(trans loop_term).
Proof.
 exact(nested_typed_abstraction_proof_leaf loop_declarations
   (template_split_run loop_declarations typed_uniform_test_universes)
   unused_owner unused_marker [] 1 loop_proof_context [Ast.tRel 0](trans loop_term)
   looping_proof_classified).
Qed.
End LoopUniform.

(** The annotated specification accepts the same distinct proof variables as
    the executable typed helper. This result holds for every guard. *)
Section AnnotatedProofUniformity.
Context {gc:GuardChecker}.
#[local] Existing Instance sprop_checker_flags.
Example proof_variables_annotated_uniform {pc : PositivityCriterion} {pst : PositivityStable}:
 nested_typed_uniform_parameters
  (empty_ext {|universes:=ContextSet.empty;declarations:=[];retroknowledge:=Retroknowledge.empty|})
  proof_variables_context[tRel 0][tRel 1].
Proof.
 eapply nested_uniform_proof_parameter;
 [exact proof_variables_second|exact proof_variables_first|exact proof_variables_sorted].
Qed.
End AnnotatedProofUniformity.
