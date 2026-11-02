From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
(* Distributed under the terms of the MIT license. *)
(** The production block checker terminates. All helper and local-computation
    premises are derived from the existing kernel contract, including for
    SProp; repeated openings are accessible because each opening lowers the
    boundary bound of its request ([nested_typed_opening_frontier_wf]). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations TemplateConversionEnvironmentModel
 TemplateNestedPositivityRepresentedInspection TemplateNestedPositivityRepresentedComputation
 TemplateNestedPositivitySymbolicComputation TemplateNestedPositivityOpeningTermination
 TemplateNestedPositivityTotal TemplateNestedPositivityAbstractionReflection TemplateNestedPositivityCorrectness TemplateBlockReadback TemplateIndCheck
 TemplateNestedPositivity TemplateNestedPositivityPropNormalization TemplateNestedPositivityAPI
 TemplateNestedPositivityExhaustive TemplateNestedPositivityExhaustiveAPI TemplateDirectKernelEnvironment
 TemplateNestedPositivityOpeningCertificate TemplateNestedPositivityTypedRepresentedInspection
 TemplateNestedPositivityTypedOpeningTermination TemplateNestedPositivityTypedTotalReflection
 TemplateNestedPositivityTypedInspectionTotal TemplateNestedPositivityTypedExhaustive TemplateNestedPositivityTypedCorrectness.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool Program.Equality.
From Equations Require Import Equations.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Import TemplateConversionTranslation TemplateConversionEnvironment.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Definition nested_typed_block_openings_accessible declarations constraints kn(rawmd:Ast.Env.mutual_inductive_body):Type:=
 Alli(fun i body=>All(fun raw=>Acc(nested_typed_opening_frontier declarations constraints kn)
  (nested_constructor_request kn rawmd i raw))body.(Ast.Env.ind_ctors))0 rawmd.(Ast.Env.ind_bodies).
Lemma nested_typed_block_openings_accessible_all declarations constraints kn rawmd :
 nested_typed_block_openings_accessible declarations constraints kn rawmd.
Proof.
 unfold nested_typed_block_openings_accessible. generalize 0. induction(Ast.Env.ind_bodies rawmd)as[|body bodies ih];intro start;constructor;[|exact(ih(S start))].
 induction(Ast.Env.ind_ctors body);constructor;[apply nested_typed_opening_frontier_wf|assumption].
Qed.
Section Certificate.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ){hretroW:RetroknowledgeWellformed Σ}
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations)
 (kn:kername)(md:mutual_inductive_body)(wfAr:wf(arities_env Σ kn md))(fresh:lookup_env Σ kn=None)
 (assumptions:direct_kernel_assumptions).
Lemma nested_typed_checked_constructor_represented rawmd i raw cd
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (input:nested_typed_constructor_input(Σ:=Σ)kn md i raw cd):
 nested_represented_inspection Σ kn md(nested_constructor_request kn rawmd i raw).
Proof.
 destruct input as[[[T typed]encoded]shape].
 unfold nested_constructor_request. rw instance bodycount -encoded.
 destruct(translated_constructor_naming kn #|md.(ind_bodies)| #|md.(ind_params)|
  (abstract_ind_instance md)cd)as[args[indices erased]]. rw erased.
 eapply nested_typed_initial_inspection;
 [exact wfΣ|exact wfAr|exact fresh|reflexivity|exact typed|reflexivity|reflexivity].
Qed.
Lemma nested_typed_checked_constructor_local rawmd i raw cd
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (input:nested_typed_constructor_input(Σ:=Σ)kn md i raw cd):
 Acc(nested_typed_computation_descent declarations(nested_positivity_environment_of Σ.1)kn)(nested_constructor_request kn rawmd i raw).
Proof.
 destruct input as[[[T typed]encoded]shape].
 unfold nested_constructor_request. rw instance bodycount -encoded.
 destruct(translated_constructor_naming kn #|md.(ind_bodies)| #|md.(ind_params)|
  (abstract_ind_instance md)cd)as[args[indices erased]]. rw erased.
 eapply nested_typed_constructor_inspection_local_production;
 [exact wfΣ|exact translated|exact wfAr|exact assumptions|exact fresh|exact shape|exact typed|reflexivity|reflexivity].
Qed.
Theorem nested_typed_checked_constructor_opening_local_normalization rawmd i raw cd
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (input:nested_typed_constructor_input(Σ:=Σ)kn md i raw cd):
 nested_typed_opening_local_normalization declarations(nested_positivity_environment_of Σ.1)kn(nested_constructor_request kn rawmd i raw).
Proof.
 eapply nested_represented_typed_opening_normalization_from_root;
 [exact wfΣ|exact hretroW|exact translated|exact wfAr|exact assumptions| |].
 - exact(nested_typed_checked_constructor_represented rawmd i raw cd instance bodycount input).
 - exact(nested_typed_checked_constructor_local rawmd i raw cd instance bodycount input).
Qed.
Lemma nested_typed_checked_constructors_opening_accessibility rawmd i raws constructors
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (inputs:All2(nested_typed_constructor_input(Σ:=Σ)kn md i)raws constructors)
 (openings:All(fun raw=>Acc(nested_typed_opening_frontier declarations(nested_positivity_environment_of Σ.1)kn)(nested_constructor_request kn rawmd i raw))raws):
 All(fun raw=>Acc(nested_typed_inspection_descent declarations(nested_positivity_environment_of Σ.1)kn)(nested_constructor_request kn rawmd i raw))raws.
Proof.
 induction inputs as[|raw cd raws cds input inputs ih].
 - constructor.
 - destruct(nested_all_uncons openings)as[head tail]. constructor;[|exact(ih tail)].
   apply(proj2(nested_represented_typed_inspection_opening_iff_from_root wfΣ translated kn md wfAr assumptions
    (nested_constructor_request kn rawmd i raw)
    (nested_typed_checked_constructor_represented rawmd i raw cd instance bodycount input)
    (nested_typed_checked_constructor_local rawmd i raw cd instance bodycount input))). exact head.
Qed.
Lemma nested_typed_checked_bodies_opening_accessibility rawmd start raws bodies
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (inputs:All2i(fun i raw body=>All2(nested_typed_constructor_input(Σ:=Σ)kn md i)
  raw.(Ast.Env.ind_ctors)body.(ind_ctors))start raws bodies)
 (openings:Alli(fun i body=>All(fun raw=>Acc(nested_typed_opening_frontier declarations(nested_positivity_environment_of Σ.1)kn)
  (nested_constructor_request kn rawmd i raw))body.(Ast.Env.ind_ctors))start raws):
 Alli(fun i body=>All(fun raw=>Acc(nested_typed_inspection_descent declarations(nested_positivity_environment_of Σ.1)kn)
  (nested_constructor_request kn rawmd i raw))body.(Ast.Env.ind_ctors))start raws.
Proof.
 induction inputs as[|start raw body raws bodies head inputs ih].
 - constructor.
 - dependent destruction openings. constructor.
   + eapply nested_typed_checked_constructors_opening_accessibility;eassumption.
   + eapply ih;eassumption.
Qed.
Lemma nested_typed_checked_constructors_terminate rawmd arities i raws constructors
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (inputs:All2(nested_typed_constructor_input(Σ:=Σ)kn md i)raws constructors)
 (openings:All(fun raw=>Acc(nested_typed_opening_frontier declarations(nested_positivity_environment_of Σ.1)kn)
   (nested_constructor_request kn rawmd i raw))raws):
 exists result,nested_typed_exhaustive_check_constructors declarations(nested_positivity_environment_of Σ.1)kn rawmd arities i raws ↦ result.
Proof.
 induction inputs as[|raw cd raws cds input inputs ih].
 - exists true;apply hasdef_ret.
 - destruct(nested_all_uncons openings)as[head tail].
   assert(normal:nested_typed_opening_local_normalization declarations(nested_positivity_environment_of Σ.1)kn
     (nested_constructor_request kn rawmd i raw)).
   { eapply nested_typed_checked_constructor_opening_local_normalization;eassumption. }
   destruct(nested_kernel_opening_terminates wfΣ assumptions translated kn(nested_template_instance rawmd)arities
     (nested_constructor_request kn rawmd i raw)head normal I)as[[|] checked].
   + destruct(ih tail)as[result rest]. exists result.
     cbn[nested_typed_exhaustive_check_constructors]. eapply hasdef_bind;[exact checked|exact rest].
   + exists false. cbn[nested_typed_exhaustive_check_constructors].
     eapply hasdef_bind;[exact checked|apply hasdef_ret].
Qed.
Lemma nested_typed_checked_bodies_terminate rawmd arities start raws bodies
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (inputs:All2i(fun i raw body=>All2(nested_typed_constructor_input(Σ:=Σ)kn md i)
   raw.(Ast.Env.ind_ctors)body.(ind_ctors))start raws bodies)
 (openings:Alli(fun i body=>All(fun raw=>Acc(nested_typed_opening_frontier declarations(nested_positivity_environment_of Σ.1)kn)
   (nested_constructor_request kn rawmd i raw))body.(Ast.Env.ind_ctors))start raws):
 exists result,nested_typed_exhaustive_check_bodies declarations(nested_positivity_environment_of Σ.1)kn rawmd arities start raws ↦ result.
Proof.
 induction inputs as[|i raw body raws bodies input inputs ih].
 - exists true;apply hasdef_ret.
 - dependent destruction openings.
   destruct(nested_typed_checked_constructors_terminate rawmd arities i _ _ instance bodycount input a)as[[|] checked].
   + destruct(ih openings)as[result rest]. exists result.
     cbn[nested_typed_exhaustive_check_bodies]. eapply hasdef_bind;[exact checked|exact rest].
   + exists false. cbn[nested_typed_exhaustive_check_bodies].
     eapply hasdef_bind;[exact checked|apply hasdef_ret].
Qed.
Theorem nested_typed_checked_block_opening_domain rawmd
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (inputs:All2i(fun i raw body=>All2(nested_typed_constructor_input(Σ:=Σ)kn md i)
   raw.(Ast.Env.ind_ctors)body.(ind_ctors))0 rawmd.(Ast.Env.ind_bodies)md.(ind_bodies))
 (openings:nested_typed_block_openings_accessible declarations(nested_positivity_environment_of Σ.1)kn rawmd):
 defined(template_nested_typed_positive_block declarations(nested_positivity_environment_of Σ.1)kn rawmd).
Proof.
 destruct(nested_typed_checked_bodies_terminate rawmd
   (map(fun body=>(rawmd.(Ast.Env.ind_npars)+template_assumptions body.(Ast.Env.ind_indices))%nat)rawmd.(Ast.Env.ind_bodies))
   _ _ _ instance bodycount inputs openings)
   as[result[domain execution]]. exact domain.
Qed.
Corollary nested_typed_checked_block_domain rawmd
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (inputs:All2i(fun i raw body=>All2(nested_typed_constructor_input(Σ:=Σ)kn md i)
   raw.(Ast.Env.ind_ctors)body.(ind_ctors))0 rawmd.(Ast.Env.ind_bodies)md.(ind_bodies)):
 defined(template_nested_typed_positive_block declarations(nested_positivity_environment_of Σ.1)kn rawmd).
Proof.
 exact(nested_typed_checked_block_opening_domain rawmd instance bodycount inputs
   (nested_typed_block_openings_accessible_all _ _ _ rawmd)).
Qed.
End Certificate.
