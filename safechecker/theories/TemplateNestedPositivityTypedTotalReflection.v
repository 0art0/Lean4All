From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
(* Distributed under the terms of the MIT license. *)
(** Discharge all original helper obligations from existing kernel resources.
    The remaining hypotheses concern only the actual typed inspection graph. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGlobalEnv PCUICClosed PCUICCaseInstantiation.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations
 TemplateConversionEnvironmentModel TemplateNestedPositivity TemplateNestedPositivityRawSoundness
 TemplateNestedPositivityAbstractionTotal TemplateNestedPositivityNormalization
 TemplateNestedPositivityReductionReflection TemplateNestedPositivityInstantiation
 TemplateNestedPositivityDeclared PCUICNestedPositivitySourceTyping TemplateNestedPositivityTotal
 TemplateNestedPositivityTypedDeclaredTotal TemplateNestedPositivityTypedInspectionTotal
 TemplateNestedPositivityTypedOpeningTermination TemplateNestedPositivityTypedAbstraction
 TemplateNestedPositivityTypedCandidates TemplateNestedPositivityTypedExhaustive TemplateDirectKernelEnvironment PartialFixpoint.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Import TemplateConversionTranslation TemplateConversionEnvironment.
Local Open Scope type_scope.
Section Sources.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ){hretroW:RetroknowledgeWellformed Σ}(kernel:direct_kernel_assumptions)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations).
Lemma nested_typed_opened_sources_ready
 kn depth ind u args rawmd rawbody
 (lookup:template_inductive declarations ind=Some(rawmd,rawbody))
 (opened:nested_raw_open_valid kn depth ind u args rawmd rawbody) marker nrec :
 All(fun source=>
   (exists output,nested_typed_abstraction declarations(nested_typed_container_reader declarations(nested_positivity_environment_of Σ.1)rawmd)
     ind marker(nested_template_instance rawmd)nrec(nested_typed_parameter_context rawmd.(Ast.Env.ind_params))
     (firstn nrec(map Ast.tRel(List.rev(seq 0 rawmd.(Ast.Env.ind_npars)))))source ↦ output)/\
   (exists outputs,nested_typed_candidates declarations(nested_typed_container_reader declarations(nested_positivity_environment_of Σ.1)rawmd)
     ind marker(nested_template_instance rawmd)nrec(nested_typed_parameter_context rawmd.(Ast.Env.ind_params))
     (firstn nrec(map Ast.tRel(List.rev(seq 0 rawmd.(Ast.Env.ind_npars)))))source ↦ outputs))
 (map(nested_template_source ind rawmd)rawbody.(Ast.Env.ind_ctors)).
Proof.
 destruct(nested_inductive_lookup_reflect translated _ _ _ lookup)
   as [container [body [[declared block] body_translated]]].
 unfold nested_raw_open_valid in opened. cbn zeta in opened.
 apply andb_and in opened as [opened _]. apply andb_and in opened as [opened _].
 apply andb_and in opened as [opened _]. apply andb_and in opened as [opened _].
 apply andb_and in opened as [opened _]. apply andb_and in opened as [opened _].
 apply andb_and in opened as [single index]. apply Nat.eqb_eq in index.
 destruct ind as [name idx]; cbn in index; subst idx.
 assert(single_source:container.(ind_bodies)=[body]).
 { pose proof(template_translated_block_length _ _ _ block) as dimensions.
   assert(raw_length:#|rawmd.(Ast.Env.ind_bodies)|=1).
   { destruct rawmd.(Ast.Env.ind_bodies) as [|a [|b rest]]; cbn in single |- *; try discriminate; reflexivity. }
   rw raw_length in dimensions. pose proof(proj2 declared) as present.
   change(nth_error container.(ind_bodies) 0=Some body) in present.
   destruct container.(ind_bodies) as [|a [|b rest]]; cbn in dimensions,present |- *; try lia.
   now injection present as <-. }
 pose proof(nested_declared_body_sources_typed (wfΣ:=wfΣ) name container body declared) as typed_sources.
 rw(template_translated_inductive_constructors _ _ _ _ _ _ body_translated)map_map single_source.
 apply All_map. eapply All_impl;[exact typed_sources|]. intros cd[T typed].
 eapply nested_original_typed_helpers_total;[exact wfΣ|exact hretroW|exact kernel|exact translated|exact block| |exact declared|reflexivity|exact typed].
 symmetry. exact(declared_minductive_ind_npars(wfΣ:=wfΣ)(proj1 declared)).
Qed.

Lemma nested_kernel_sources_ready kn : nested_typed_sources_ready declarations(nested_positivity_environment_of Σ.1)kn.
Proof. intros depth ind u args md body lookup opened marker nrec.
 exact(nested_typed_opened_sources_ready kn depth ind u args md body lookup opened marker nrec). Qed.

Theorem nested_kernel_inspection_terminates kn instance arities q
 (accessible:Acc(nested_typed_inspection_descent declarations(nested_positivity_environment_of Σ.1)kn)q)
 (inspected:nested_inspection_request q):
 exists result,template_nested_typed_exhaustive declarations(nested_positivity_environment_of Σ.1)kn instance arities q ↦ result.
Proof.
 destruct(nested_typed_inspection_total declarations(nested_positivity_environment_of Σ.1)kn instance arities
   (nested_kernel_sources_ready kn)q accessible inspected)as[result executed].
 exists result. now apply computational_pfix_graph_iff.
Qed.
Theorem nested_kernel_opening_terminates kn instance arities q
 (openings:Acc(nested_typed_opening_frontier declarations(nested_positivity_environment_of Σ.1)kn)q)
 (normal:nested_typed_opening_local_normalization declarations(nested_positivity_environment_of Σ.1)kn q)
 (inspected:nested_inspection_request q):
 exists result,template_nested_typed_exhaustive declarations(nested_positivity_environment_of Σ.1)kn instance arities q ↦ result.
Proof.
 apply nested_kernel_inspection_terminates;[|exact inspected].
 apply(proj2(nested_typed_inspection_accessibility_split _ _ _ _)). now split.
Qed.
End Sources.
