From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
(* Distributed under the terms of the MIT license. *)
(** Typed readers reflect declaration checking into marker-independent
    uniformity certificates, including every mutual member. SProp proofs
    remain opaque. Reader contracts support pending arities as well as
    completed environments. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICAnnotatedTypingBoundary
 PCUICClosedTyp PCUICAnnotatedSpine PCUICTelescopeWf PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations TemplateConversionTwoContexts
 TemplateConversionSimulations TemplateConversionEnvironmentModel TemplateDirectKernelEnvironment TemplateConversionBackend TemplateConversionSplitTotality TemplateDirectConversionModel
 TemplateNestedPositivityTypedUniform TemplateNestedPositivityTypedAbstractionSpec
 TemplateNestedPositivityTypedAbstraction TemplateNestedPositivityTypedCandidates PartialFixpointGraph TemplateNestedPositivityAbstractionReflection
 PCUICNestedPositivityMarkerRestoration PCUICNestedPositivityTypedAbstraction TemplateDirectPositivityReflection TemplateDirectPositivityReduction
 PCUICPositivityTypedReduction.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Import TemplateConversionTranslation TemplateConversionSimulation TemplateConversionEnvironment
 TemplateConversionTwoContextsReaderTotal.
Local Open Scope type_scope.
Set Default Goal Selector "!".
From MetaRocq.SafeChecker Require Import TemplateDeclarationUniformityReflection
 TemplateNestedPositivityTypedReflection TemplateNestedPositivityTypedUniform
 TemplateStagedEnvironment TemplateStagedTotality TemplateStagedReaders TemplateStagedConversion
 TemplateDirectConversionModel PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Readers.
Context {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ){hretroW:RetroknowledgeWellformed Σ}
 (hInj:Property1 Σ)(hNorm:TypingCertificates.DeepNormalizationIn Σ)
 (hComparison:DeclarativeComparisonInjectivity Σ).

Lemma declaration_completed_reader declarations
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations):
 declaration_uniform_reader_contract Σ
   (template_split_run declarations (template_universes Σ)).
Proof.
 constructor.
 - intros Γ t T typed. exact(nested_source_sort_total wfΣ hInj hNorm hComparison translated Γ t T typed).
 - intros Γ args parameters left right.
   exact(nested_typed_uniform_total wfΣ
     (completed_direct_conversion_contract wfΣ hInj (comparison_neutral_injectivity hComparison)
       hNorm hComparison declarations translated) Γ args parameters left right).
Qed.

Lemma declaration_staged_reader ds
 (translated:staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) ds):
 declaration_uniform_reader_contract Σ (staged_split_run ds (template_universes Σ)).
Proof.
 constructor.
 - intros Γ t T typed.
   destruct(staged_structural_reader_total wfΣ hInj (comparison_neutral_injectivity hComparison)
     hNorm hComparison ds translated t Γ T typed)as[A[inferred read]].
   destruct(annotated_typing_boundary (wfΣ:=wfΣ) inferred)as[s sorted].
   destruct(staged_structural_sort_total wfΣ hInj (comparison_neutral_injectivity hComparison)
     hNorm hComparison ds translated sorted)as[r[sortedA sortread]].
   apply sq. exists A,r. split;[split;assumption|].
   unfold nested_source_sort_with. eapply hasdef_bind.
   + exact(staged_split_graph_value ds (template_universes Σ) _ _ read).
   + exact(staged_split_graph_value ds (template_universes Σ) _ _ sortread).
 - intros Γ args parameters left right.
   exact(nested_typed_uniform_total wfΣ
     (staged_direct_conversion_contract wfΣ hInj (comparison_neutral_injectivity hComparison)
       hNorm hComparison ds translated) Γ args parameters left right).
Qed.
End Readers.
