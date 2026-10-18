(* Distributed under the terms of the MIT license. *)
(** Irrelevant case shape from logical head normalization. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique
  PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution
  PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv
  PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
  TemplateConversionContexts TemplateConversionInference TemplateConversionInferenceSoundness
  TemplateConversionTelescope TemplateConversionGlobalSoundness TemplateConversionEnvironment
  TemplateConversionCase TemplateConversionCaseTransport TemplateConversionProjection
  TemplateConversionSpine TemplateConversionSyntactic TemplateMetadataCompleteness
  TemplateConversionVariables TemplateConversionBlock TemplateConversionHeadReduction.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

From MetaRocq.SafeChecker Require Import TemplateConversionSimulation TemplateConversionComparison TemplateConversionCorrectness TemplateElaborationCompleteness.

From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal.
From MetaRocq.SafeChecker Require Import TemplateConversionOpaqueHeads.

From MetaRocq.SafeChecker Require Import TemplateConversionSingleton
 PCUICCertifiedNormalComputation PCUICCertifiedTypeComputation.
From MetaRocq.PCUIC.Conversion Require Import PCUICComputationalNormalCertification PCUICNormalComparisonInduction PCUICNormalComparisonEquivalence.
Module D := PCUICDeepNormal.
Module C := TypingCertificates.

From MetaRocq.SafeChecker Require Import PCUICSafeConversionView PCUICCertifiedHeadComputation.

Section IrrelevantCaseShape.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hNorm : C.DeepNormalizationIn Σ).

Theorem template_relevant_irrelevant_case_shape {Γ ci p c brs T source_sort md id}
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (sorted : typing Σ Γ T (tSort source_sort)) (nonproof : Sort.is_sprop source_sort = false)
 (declared : declared_inductive Σ ci.(ci_ind) md id) (irrelevant : id.(ind_relevance) = Irrelevant) :
 (id.(ind_ctors) = [] /\ brs = []) \/ ∥ D.irrelevant_case_data Σ Γ ci p c brs ∥.
Proof.
 destruct (@C.deep_type_normalization_in cf Σ hNorm _ _ _ _ typed sorted) as [nT [nt normalized]].
 destruct (certified_deep_normal_head normalized nonproof) as [target [reduction normal]].
 unfold C.whred in reduction. depelim reduction.
 - depelim normal; try head_absurd. depelim normal; try head_absurd.
   + exfalso. exact (PCUICNormalComplete.relevance_absurd wfΣ d declared e irrelevant).
   + right. sq. exact (computational_case_data wfΣ _ _ _ _ _ d).
   + left. split; [|exact e1].
     destruct (declared_inductive_inj
       (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
       (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d)) as [same_md same_id].
     now rw -same_id.
 - match goal with step : C.certified_derivation Σ (C.nj_step _ _ _) |- _ => depelim step end.
   all: try head_absurd.
   all: try solve [exfalso; match goal with
     found : declared_inductive Σ ?ind ?md' ?id', relevant : ?id'.(ind_relevance) = Relevant |- _ =>
     exact (PCUICNormalComplete.relevance_absurd wfΣ found declared relevant irrelevant) end].
   all: try solve [right; sq; match goal with data : C.irrelevant_case_data _ _ _ _ _ _ |- _ =>
     exact (computational_case_data wfΣ _ _ _ _ _ data) end].
   all: exfalso; exact (PCUICNormalComplete.relevance_absurd wfΣ d declared e irrelevant).
Qed.
End IrrelevantCaseShape.

From MetaRocq.SafeChecker Require Import PCUICConversionCongruence.
Section RelevantCaseShape.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hInj : Property1 Σ) (hComparison : DeclarativeComparisonInjectivity Σ).

Theorem template_relevant_case_scrutinee_shape {Γ ci p c brs T source_sort md id}
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (sorted : typing Σ Γ T (tSort source_sort)) (nonproof : Sort.is_sprop source_sort = false)
 (declared : declared_inductive Σ ci.(ci_ind) md id) (relevant : id.(ind_relevance) = Relevant)
 (normal_c : D.whnf Σ Γ c) :
 ∥ D.whne Σ Γ c ∥ \/ ∥ ∑ k inst args, c = tConstruct ci.(ci_ind) k inst args ∥.
Proof.
 destruct (case_node_data (sq wfΣ) declared (sq typed)) as [[returned [scrutinee [side branches]]]].
 pose proof (certified_c := ComputationalCertification.computational_derivation_certification wfΣ hInj normal_c _ scrutinee).
 destruct (@C.deep_type_normalization_in cf Σ hNorm _ _ _ _ typed sorted) as [nT [nt normalized]].
 destruct (certified_deep_normal_head normalized nonproof) as [target [reduction normal]].
 unfold C.whred in reduction. depelim reduction.
 - depelim normal; try head_absurd. depelim normal; try head_absurd.
   + left. sq. exact (certified_whne_computation wfΣ hNorm hInj
       (certified_type_computation wfΣ hNorm hInj hComparison) _ _ _ normal scrutinee).
   + exfalso. exact (PCUICNormalComplete.relevance_absurd wfΣ declared d.(C.ic_declared) relevant d.(C.ic_relevance)).
   + exfalso. exact (PCUICNormalComplete.relevance_absurd wfΣ declared d relevant e).
 - match goal with step : C.certified_derivation Σ (C.nj_step _ _ _) |- _ => depelim step end.
   all: try head_absurd.
   + right. sq. exists k, u0, args. reflexivity.
   + exfalso. exact (PCUICNormalComplete.relevance_absurd wfΣ declared d.(C.ic_declared) relevant d.(C.ic_relevance)).
   + exfalso. exact (PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj certified_c reduction1).
Qed.
End RelevantCaseShape.
