(* Distributed under the terms of the MIT license. *)
(** Mutual evaluator and reader soundness, conditional on singleton guard comparison soundness. *)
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

Section EvaluationStep.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ)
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

(** Every recursive operation in this clause has strictly smaller fuel. *)
Theorem template_head_origin_step {Γ t A raw}
 (typed : typing Σ Γ t A)
 (read : template_whnf declarations universes (S n) (trans_local Γ) (trans t) = Some raw) :
 ∥ template_head_origin Σ Γ t A raw ∥.
Proof.
 destruct t;
 try solve [exact (template_head_origin_simple_step wfΣ translated universes n heads typed I read)].
 - exact (template_application_head_origin_step wfΣ hInj declarations universes n heads readers sorts typed read).
 - exact (template_case_head_origin_step wfΣ hInj hNorm translated universes n heads readers sorts comparisons typed read).
 - exact (template_projection_head_origin_step wfΣ hInj declarations universes n heads typed read).
Qed.
End EvaluationStep.

Section EvaluationSoundness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).

(** The remaining recursive dependency is positive comparison soundness for
    singleton guards. Reader and evaluator recursion is discharged here. *)
Theorem template_evaluation_sound_of_comparisons
 (comparisons : forall fuel Γ A s t u,
   typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
   template_compare_with fuel (template_compare_worker declarations universes fuel)
     (trans_local Γ) (trans A) s (trans t) (trans u) = Some true ->
   ∥ cumulSpec0 typing Σ Γ Conv t u A ∥) :
 forall fuel,
 (forall Γ t A raw, typing Σ Γ t A ->
   template_whnf declarations universes fuel (trans_local Γ) (trans t) = Some raw ->
   ∥ template_head_origin Σ Γ t A raw ∥) /\
 (forall Γ t A raw, typing Σ Γ t A ->
   template_infer declarations universes fuel (trans_local Γ) (trans t) = Some raw ->
   ∥ template_reader_origin Σ Γ t raw ∥) /\
 (forall Γ t A s, typing Σ Γ t A ->
   template_sort declarations universes fuel (trans_local Γ) (trans t) = Some s ->
   ∥ typing Σ Γ t (tSort s) ∥).
Proof.
 intro fuel. induction fuel as [|n [heads [readers sorts]]].
 - split.
   + intros Γ t A raw typed read. discriminate read.
   + split; intros Γ t A raw typed read; discriminate read.
 - split.
   + intros Γ t A raw typed read.
     exact (template_head_origin_step wfΣ hInj hNorm translated universes n
       heads readers sorts (comparisons n) typed read).
   + split.
     * intros Γ t A raw typed read.
       exact (template_reader_origin_step wfΣ hInj hNorm translated universes n
         heads readers sorts typed read).
     * intros Γ t A s typed read.
       exact (template_sort_origin_step wfΣ universes n heads readers typed read).
Qed.
End EvaluationSoundness.
