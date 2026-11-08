(* Distributed under the terms of the MIT license. *)
(** Discharge original-source normalization in Prop mode using the unchanged
    kernel assumptions. Source and uniformity recursion terminate; the separate
    instantiated-field accessibility obligation is retained explicitly. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICGlobalEnv PCUICCaseInstantiation.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations TemplateConversionEnvironmentModel
 TemplateNestedPositivity TemplateNestedPositivityNormalization TemplateNestedPositivityTotal
 TemplateNestedPositivityTotalReflection TemplateNestedPositivityAPI PCUICNestedPositivitySourceTyping
 PCUICNestedPositivitySourceNormalization TemplateDirectKernelEnvironment.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Import TemplateConversionTranslation TemplateConversionEnvironment.
Local Open Scope type_scope.
Section Abstraction.
Context {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(hInj:Property1 Σ)(hHeads:DeclarativeNeutralInjectivity Σ)
 (hNorm:TypingCertificates.DeepNormalizationIn Σ)(hCompare:DeclarativeComparisonInjectivity Σ)
 (prop_mode:use_sprop=false)
 {declarations:Ast.Env.global_declarations}(view:template_environment_view Σ declarations).
Corollary nested_template_prop_abstraction_terminates kn instance arities
 owner marker u nrec parameters Γ t T (typed:typing Σ Γ t T) :
 exists result, template_nested_positivity declarations kn instance arities
   (nt_abstract owner marker u nrec parameters(trans t)) ↦ result.
Proof.
 eapply nested_template_typed_abstraction_terminates; [exact wfΣ|exact hInj|exact hHeads|exact hNorm|exact view|exact typed|].
 exact(nested_typed_prop_source_accessible wfΣ hInj hHeads hNorm hCompare prop_mode _ _ _ typed).
Qed.
End Abstraction.
Section DeclaredSources.
Context {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect}
 (assumptions:direct_kernel_assumptions)(prop_mode:use_sprop=false)
 {Σ:global_env_ext}(wfΣ:wf Σ).
Lemma nested_prop_declared_sources_normal : nested_declared_sources_normal (Σ:=Σ).
Proof.
 intros name md body declared single. apply In_All. intros cd member.
 destruct(All_In _ _ _ member
   (nested_declared_body_sources_typed (wfΣ:=wfΣ) name md body declared)) as [[T typed]].
 destruct(kernel_injectivity assumptions (Σ.1,md.(ind_universes)) wfΣ) as [injectivity].
 destruct(kernel_normalization assumptions (Σ.1,md.(ind_universes)) wfΣ) as [normalization].
 destruct(kernel_comparison assumptions (Σ.1,md.(ind_universes)) wfΣ) as [comparison].
 exact(nested_typed_prop_source_accessible (Σ:=(Σ.1,md.(ind_universes)))
   wfΣ injectivity (comparison_neutral_injectivity comparison) normalization comparison prop_mode _ _ _ typed).
Qed.
Context {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations).
Corollary template_nested_prop_block_terminates kn rawmd
 (fields:nested_block_accessible declarations kn rawmd) :
 exists result, template_nested_positive_block declarations kn rawmd ↦ result.
Proof.
 assert(heads:forall universes,∥DeclarativeNeutralInjectivity(Σ.1,universes)∥).
 { intro universes. destruct(kernel_comparison assumptions (Σ.1,universes) wfΣ) as [comparison].
   exact(sq(comparison_neutral_injectivity comparison)). }
 exact(template_nested_block_source_terminates wfΣ
   (fun universes=>kernel_injectivity assumptions (Σ.1,universes) wfΣ)
   heads
   (fun universes=>kernel_normalization assumptions (Σ.1,universes) wfΣ)
   translated nested_prop_declared_sources_normal kn rawmd fields).
Qed.
Corollary nested_prop_block_certificate kn rawmd
 (fields:nested_block_accessible declarations kn rawmd) :
 nested_block_termination_certificate declarations kn rawmd.
Proof.
 assert(heads:forall universes,∥DeclarativeNeutralInjectivity(Σ.1,universes)∥).
 { intro universes. destruct(kernel_comparison assumptions (Σ.1,universes) wfΣ) as [comparison].
   exact(sq(comparison_neutral_injectivity comparison)). }
 exact(nested_block_source_certificate wfΣ
   (fun universes=>kernel_injectivity assumptions (Σ.1,universes) wfΣ)
   heads
   (fun universes=>kernel_normalization assumptions (Σ.1,universes) wfΣ)
   translated kn rawmd nested_prop_declared_sources_normal fields).
Qed.
End DeclaredSources.
