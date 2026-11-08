(* Distributed under the terms of the MIT license. *)
(** Every enumerated abstraction of a typed source has a typed restoration.
    Existing Prop-mode normalization applies to that representative and to its
    universe/actual-parameter instances in arbitrary caller contexts. Computational
    substitution and all selected reduction chains preserve source accessibility
    across differing caches. Accessibility reflects from a restored source to
    its symbolic input, including finite stacks of fresh restorations. Propagation
    through subsequent openings and a decreasing opening measure remain separate. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICSubslet PCUICGlobalEnv PCUICSigmaCalculus.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate
 PCUICNormalComparisonInduction PCUICUnivSubstitutionConv.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivityRestorationReduction PCUICNestedPositivityRestorationAccessibility
 PCUICNestedPositivitySourceAnnotations PCUICNestedPositivityRestorationComputation PCUICPositivitySkeleton
 PCUICNestedPositivityMarkerRestoration PCUICNestedPositivityRestorationUniverses PCUICNestedPositivityRestorationSubstitution
 PCUICNestedPositivityFreshness
 PCUICNestedPositivitySourceNormalization TemplateNestedPositivityNormalization
 TemplateNestedPositivityAbstractionCandidates TemplateNestedPositivityCandidateReflection
 TemplateNestedPositivityAbstractionTotal TemplateNestedPositivityInstantiatedNormalization
 TemplateConversionFoundations TemplateConversionEnvironmentModel.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Import TemplateConversionTranslation TemplateConversionEnvironment.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Lemma nested_restoration_subslet_absent {pc : PositivityCriterion} {pst : PositivityStable} {cf:checker_flags}{gc:GuardChecker}
 {Σ:global_env_ext}(wfΣ:wf Σ)name Γ values Δ
 (fresh:lookup_env Σ name=None)(valid:subslet Σ Γ values Δ):
 All(no_ind_occ name)values.
Proof.
 induction valid;constructor;try assumption;eapply typing_undeclared_inductive_absent;eassumption.
Qed.
Section Source.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(hInj:Property1 Σ)(hHeads:DeclarativeNeutralInjectivity Σ)
 (hNorm:TypingCertificates.DeepNormalizationIn Σ)
 {declarations:Ast.Env.global_declarations}(view:template_environment_view Σ declarations).
Theorem nested_candidate_restoration kn instance arities owner marker u nrec variables Γ source T results raw
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (param_instance:nested_parameter_instance(Σ:=Σ)owner u Γ(map tRel variables))
 (typed:typing Σ Γ source T)
 (execution:nested_abstraction_candidates declarations kn instance arities owner marker u nrec
   (map Ast.tRel variables)(trans source) ↦ results)
 (member:In raw results):
 ∥∑ output,abstract_nested_constructor Σ owner marker u nrec(map tRel variables)Γ source output *
   (trans output=raw) *
   cumulSpec0 typing Σ Γ Conv source(nested_restore_marker marker owner(map tRel variables)output)T *
   typing Σ Γ(nested_restore_marker marker owner(map tRel variables)output)T∥.
Proof.
 destruct(proj1(nested_typed_candidates_iff wfΣ hInj hHeads hNorm view kn instance arities owner marker u nrec
   variables Γ source T results typed execution raw)member)as[[output[abstraction erased]]].
 apply sq;exists output;repeat split;try assumption.
 - eapply nested_fresh_abstraction_restoration;eassumption.
 - eapply nested_fresh_abstraction_restoration_typing;eassumption.
Qed.
Context(hCompare:DeclarativeComparisonInjectivity Σ)
 (prop_mode:use_sprop=false).
Theorem nested_restored_source_accessible owner marker u nrec parameters Γ source output T
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (abstraction:abstract_nested_constructor Σ owner marker u nrec parameters Γ source output)
 (param_instance:nested_parameter_instance(Σ:=Σ)owner u Γ parameters)
 (typed:typing Σ Γ source T):
 Acc(nested_abstraction_descent declarations)(trans(nested_restore_marker marker owner parameters output)).
Proof.
 pose proof(nested_fresh_abstraction_restoration_typing wfΣ hInj hHeads hNorm _ _ _ _ _ _ _ _ _ fresh abstraction param_instance typed)as restored.
 eapply nested_source_accessibility_trans;[exact wfΣ|exact hInj|exact hHeads|exact hNorm|exact view| |exact restored].
 exact(nested_typed_prop_source_accessible wfΣ hInj hHeads hNorm hCompare prop_mode _ _ _ restored).
Qed.
Theorem nested_candidate_normalizable_restoration kn instance arities owner marker u nrec variables Γ source T results raw
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (param_instance:nested_parameter_instance(Σ:=Σ)owner u Γ(map tRel variables))
 (typed:typing Σ Γ source T)
 (execution:nested_abstraction_candidates declarations kn instance arities owner marker u nrec
   (map Ast.tRel variables)(trans source) ↦ results)
 (member:In raw results):
 ∥∑ output,abstract_nested_constructor Σ owner marker u nrec(map tRel variables)Γ source output *
   (trans output=raw) *
   typing Σ Γ(nested_restore_marker marker owner(map tRel variables)output)T *
   Acc(nested_abstraction_descent declarations)(trans(nested_restore_marker marker owner(map tRel variables)output))∥.
Proof.
 destruct(nested_candidate_restoration _ _ _ _ _ _ _ _ _ _ _ _ _ fresh param_instance typed execution member)
   as[[output[[[abstraction erased]comparison]restored]]].
 apply sq;exists output;split;[split;[now split|exact restored]|].
 eapply nested_restored_source_accessible;eassumption.
Qed.
End Source.
Section Instantiation.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(source_wf:wf_ext_wk Σ)(hInj:Property1 Σ)(hHeads:DeclarativeNeutralInjectivity Σ)
 (source_norm:TypingCertificates.DeepNormalizationIn Σ)
 (universes:universes_decl)(v:Instance.t)
 (consistent:consistent_instance_ext (Σ.1,universes)Σ.2 v)
 (target_injectivity:Property1(Σ.1,universes))
 (hNorm:TypingCertificates.DeepNormalizationIn(Σ.1,universes))
 (hCompare:DeclarativeComparisonInjectivity(Σ.1,universes))(prop_mode:use_sprop=false)
 {declarations:Ast.Env.global_declarations}(view:template_environment_view (Σ.1,universes) declarations).
Theorem nested_instantiated_restoration_accessible owner marker u nrec parameters Γ Γ' Δ σ source output T
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (abstraction:abstract_nested_constructor Σ owner marker u nrec parameters (Γ' ,,, Δ) source output)
 (param_instance:nested_parameter_instance(Σ:=Σ)owner u(Γ' ,,, Δ)parameters)
 (typed:typing Σ (Γ' ,,, Δ)source T)
 (local:wf_local (Σ.1,universes)Γ)
 (valid:subslet (Σ.1,universes)Γ σ(subst_instance v Γ')):
 Acc(nested_abstraction_descent declarations)
   (trans(subst σ #|Δ|(subst_instance v(nested_restore_marker marker owner parameters output)))).
Proof.
 eapply nested_typed_instance_substitution_accessible;
   [exact source_wf|exact consistent|exact target_injectivity|exact hNorm|exact hCompare|
    exact prop_mode|exact view|exact local|exact valid|].
 eapply nested_fresh_abstraction_restoration_typing;
   [exact(wf_ext_wk_wf _ source_wf)|exact hInj|exact hHeads|exact source_norm|exact fresh|exact abstraction|exact param_instance|exact typed].
Qed.
Corollary nested_universe_restored_field_accessible owner marker u nrec parameters Γ Γ' Δ σ source output T
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (abstraction:abstract_nested_constructor Σ owner marker u nrec parameters (Γ' ,,, Δ) source output)
 (param_instance:nested_parameter_instance(Σ:=Σ)owner u(Γ' ,,, Δ)parameters)
 (typed:typing Σ (Γ' ,,, Δ)source T)
 (local:wf_local (Σ.1,universes)Γ)
 (valid:subslet (Σ.1,universes)Γ σ(subst_instance v Γ')):
 Acc(nested_abstraction_descent declarations)
   (trans(subst σ #|Δ|(nested_restore_marker marker owner(map(subst_instance v)parameters)(subst_instance v output)))).
Proof.
 rw nested_restore_marker_instance. eapply nested_instantiated_restoration_accessible;eassumption.
Qed.
Theorem nested_actual_restored_field_accessible owner marker owner_instance nrec parameters Γ actual source output T
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (abstraction:abstract_nested_constructor Σ owner marker owner_instance nrec
   (firstn nrec(to_extended_list(smash_context [] parameters)))
   (smash_context [] parameters)source output)
 (param_instance:nested_parameter_instance(Σ:=Σ)owner owner_instance(smash_context [] parameters)
   (firstn nrec(to_extended_list(smash_context [] parameters))))
 (typed:typing Σ (smash_context [] parameters)source T)
 (local:wf_local (Σ.1,universes)Γ)
 (valid:subslet (Σ.1,universes)Γ(List.rev actual)(subst_instance v(smash_context [] parameters))):
 Acc(nested_abstraction_descent declarations)
   (trans(nested_restore_marker marker owner(firstn nrec actual)(nested_constructor_instance v actual output))).
Proof.
 assert(count:#|actual|=context_assumptions parameters).
 { pose proof(subslet_length valid)as lengths.
   rw List.length_rev subst_instance_length smash_context_length in lengths. exact lengths. }
 assert(free:All(no_ind_occ marker.(inductive_mind))actual).
 { apply All_rev_inv. eapply (nested_restoration_subslet_absent (Σ:=(Σ.1,universes)));
   [exact(wf_ext_wk_wf _ source_wf)|exact fresh|exact valid]. }
 rw (nested_restore_marker_actual_instance marker owner parameters output v actual nrec count free).
 unfold nested_constructor_instance.
 eapply nested_instantiated_restoration_accessible with(Γ':=smash_context [] parameters)(Δ:=[]);
 eassumption.
Qed.
End Instantiation.

(** Computational substitution and simulated residuals preserve source
    normalization even when retained caches differ. *)
Section Accessibility.
Context {cf:checker_flags}(Σ:global_env_ext).
Lemma nested_restoration_substitution_accessible marker owner parameters values k t Γ
 (normal:Acc(nested_source_descent Σ)
   (Γ,subst(map(nested_restore_marker marker owner parameters)values)k
     (nested_restore_marker marker owner(map(lift(k+#|values|)0)parameters)t))):
 Acc(nested_source_descent Σ)
   (Γ,nested_restore_marker marker owner(map(lift k 0)parameters)(subst values k t)).
Proof.
 eapply nested_source_accessibility_erasure;[exact normal|].
 apply nested_restore_marker_substitution_erasure.
Qed.
Lemma nested_restoration_reduct_accessible marker owner parameters Γ source target actual
 (normal:Acc(nested_source_descent Σ)(Γ,nested_restore_marker marker owner parameters source))
 (step:positivity_step Σ Γ(nested_restore_marker marker owner parameters source)actual)
 (same:lift_erasure(nested_restore_marker marker owner parameters target)actual):
 Acc(nested_source_descent Σ)(Γ,nested_restore_marker marker owner parameters target).
Proof.
 eapply nested_source_accessibility_erasure;[|exact same].
 eapply Acc_inv;[exact normal|]. now apply nsd_reduction.
Qed.
Context {gc:GuardChecker}{gcc:GuardCheckerCorrect}(wfΣ:wf Σ)(hInj:Property1 Σ)(hHeads:DeclarativeNeutralInjectivity Σ)
 (hNorm:TypingCertificates.DeepNormalizationIn Σ)(hCompare:DeclarativeComparisonInjectivity Σ)
 (prop:use_sprop=false).
Theorem nested_typed_restoration_substitution_accessible marker owner parameters values k t Γ T
 (typed:typing Σ Γ
   (subst(map(nested_restore_marker marker owner parameters)values)k
     (nested_restore_marker marker owner(map(lift(k+#|values|)0)parameters)t))T):
 Acc(nested_source_descent Σ)
   (Γ,nested_restore_marker marker owner(map(lift k 0)parameters)(subst values k t)).
Proof.
 apply nested_restoration_substitution_accessible.
 exact(nested_typed_prop_source_accessible wfΣ hInj hHeads hNorm hCompare prop _ _ _ typed).
Qed.
Theorem nested_typed_restoration_non_iota_accessible marker owner parameters Γ source target T
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (typed:typing Σ Γ(nested_restore_marker marker owner parameters source)T)
 (reduced:positivity_reduction Σ Γ source target)
 (supported:nested_reduction_without_iota Σ _ _ _ reduced):
 Acc(nested_source_descent Σ)(Γ,nested_restore_marker marker owner parameters target).
Proof.
 destruct(nested_restoration_non_iota_reduction_erasure wfΣ marker owner parameters fresh _ _ _ reduced supported)
   as[actual[steps same]].
 eapply nested_source_accessibility_erasure;[|exact same].
 eapply nested_source_accessibility_reduction;[|exact steps].
 exact(nested_typed_prop_source_accessible wfΣ hInj hHeads hNorm hCompare prop _ _ _ typed).
Qed.
Theorem nested_typed_restoration_accessible marker owner parameters Γ source target T
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (typed:typing Σ Γ(nested_restore_marker marker owner parameters source)T)
 (reduced:positivity_reduction Σ Γ source target):
 Acc(nested_source_descent Σ)(Γ,nested_restore_marker marker owner parameters target).
Proof.
 destruct(nested_restoration_reduction_erasure wfΣ marker owner parameters fresh _ _ _ reduced)
   as[actual[steps same]].
 eapply nested_source_accessibility_erasure;[|exact same].
 eapply nested_source_accessibility_reduction;[|exact steps].
 exact(nested_typed_prop_source_accessible wfΣ hInj hHeads hNorm hCompare prop _ _ _ typed).
Qed.
Theorem nested_typed_symbolic_source_accessible marker owner parameters Γ source T
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (typed:typing Σ Γ(nested_restore_marker marker owner parameters source)T):
 Acc(nested_source_descent Σ)(Γ,source).
Proof.
 eapply nested_restoration_accessibility with(marker:=marker)(owner:=owner)(parameters:=parameters);
 [exact wfΣ|exact fresh|].
 exact(nested_typed_prop_source_accessible wfΣ hInj hHeads hNorm hCompare prop _ _ _ typed).
Qed.
Theorem nested_typed_symbolic_reduct_accessible marker owner parameters Γ source target T
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (typed:typing Σ Γ(nested_restore_marker marker owner parameters source)T)
 (reduced:positivity_reduction Σ Γ source target):
 Acc(nested_source_descent Σ)(Γ,target).
Proof.
 eapply nested_source_accessibility_reduction;[|exact reduced].
 eapply nested_typed_symbolic_source_accessible;eassumption.
Qed.
Theorem nested_typed_abstraction_source_accessible marker owner u nrec parameters Γ source output T
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (abstraction:abstract_nested_constructor Σ owner marker u nrec parameters Γ source output)
 (param_instance:nested_parameter_instance(Σ:=Σ)owner u Γ parameters)
 (typed:typing Σ Γ source T):
 Acc(nested_source_descent Σ)(Γ,output).
Proof.
 eapply nested_typed_symbolic_source_accessible with(marker:=marker)(owner:=owner)(parameters:=parameters);
 [exact fresh|].
 eapply nested_fresh_abstraction_restoration_typing;eassumption.
Qed.
Theorem nested_typed_restorations_source_accessible entries Γ source T
 (fresh:All(fun entry=>lookup_env Σ entry.(restoration_marker_head).(inductive_mind)=None)entries)
 (typed:typing Σ Γ(nested_restore_markers entries source)T):
 Acc(nested_source_descent Σ)(Γ,source).
Proof.
 eapply nested_restorations_accessibility;[exact wfΣ|exact fresh|].
 exact(nested_typed_prop_source_accessible wfΣ hInj hHeads hNorm hCompare prop _ _ _ typed).
Qed.
End Accessibility.
