(* Distributed under the terms of the MIT license. *)
(** One fuel step of weak-head certification for every source term. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
  TemplateConversionContexts TemplateConversionSimulation TemplateConversionApplication
  TemplateConversionCaseSimulation.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

From MetaRocq.PCUIC Require Import PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
From MetaRocq.PCUIC.Conversion Require Import PCUICComputationalNormalSound.
From MetaRocq.SafeChecker Require Import TemplateConversionWhnfSimulation TemplateConversionWhnfSingleton
 TemplateConversionWhnfRelevantCase TemplateConversionWhnfProjection TemplateConversionWhnfApplication
 TemplateConversionWhnfCases.

Section WhnfStep.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison) (n : nat).
Hypothesis heads : forall Γ t A raw, typing Σ Γ t A ->
 template_whnf declarations universes n (trans_local Γ) (trans t) = Some raw ->
 ∥ template_head_origin Σ Γ t A raw ∥.
Hypothesis readers : forall Γ t A raw, typing Σ Γ t A ->
 template_infer declarations universes n (trans_local Γ) (trans t) = Some raw ->
 ∥ template_reader_origin Σ Γ t raw ∥.
Hypothesis sorts : forall Γ t A s, typing Σ Γ t A ->
 template_sort declarations universes n (trans_local Γ) (trans t) = Some s ->
 ∥ typing Σ Γ t (tSort s) ∥.
Hypothesis comparisons : forall Γ A s t u,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 template_compare_with n (template_compare_worker declarations universes n)
   (trans_local Γ) (trans A) s (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Hypothesis complete : forall Γ A s t u answer,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 cumulSpec0 typing Σ Γ Conv t u A ->
 template_compare_with n (template_compare_worker declarations universes n)
   (trans_local Γ) (trans A) s (trans t) (trans u) = Some answer -> answer = true.
Hypothesis strong_heads : forall Γ t A s raw, typing Σ Γ t A -> typing Σ Γ A (tSort s) ->
 Sort.is_sprop s = false ->
 template_whnf declarations universes n (trans_local Γ) (trans t) = Some raw ->
 ∥ template_whnf_origin Σ Γ t A raw ∥.

Theorem template_whnf_origin_step {Γ t A s raw}
 (typed : typing Σ Γ t A) (sorted : typing Σ Γ A (tSort s)) (nonproof : Sort.is_sprop s = false)
 (read : template_whnf declarations universes (S n) (trans_local Γ) (trans t) = Some raw) :
 ∥ template_whnf_origin Σ Γ t A raw ∥.
Proof.
 destruct t; try solve [eapply template_whnf_origin_simple_step;
   [exact wfΣ|exact translated|exact strong_heads|exact typed|exact sorted|exact nonproof|exact I|exact read]].
 - exact (template_application_whnf_origin_step wfΣ hInj hNorm hComparison declarations universes n
     readers sorts strong_heads typed sorted nonproof read).
 - exact (template_case_whnf_origin_step wfΣ hInj hNorm hComparison translated universes n
     heads readers sorts comparisons complete strong_heads typed sorted nonproof read).
 - exact (template_projection_whnf_origin_step wfΣ hInj hNorm hComparison universes n
     strong_heads typed sorted nonproof read).
Qed.
End WhnfStep.
