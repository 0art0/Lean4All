(* Distributed under the terms of the MIT license. *)
(** Strict demand filtering retains the generic focus's source witnesses. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionDeltaHeights TemplateConversionDeltaFocusStrict
 TemplateConversionDeltaFocusSoundness TemplateConversionDeltaHeightSoundness.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity.
From MetaRocq.Common Require Import config.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
Import TemplateConversionFoundations.TemplateConversionTranslation
 TemplateConversionFoundations.TemplateConversionEnvironment.
Local Open Scope type_scope.
Module TemplateDeltaStrictFocusSource.
Section Source.
Context {pc : PositivityCriterion} {pst : PositivityStable}
 {cf : checker_flags} {gc : GuardChecker}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations}
 (constants : template_constants_translated Σ declarations).
Theorem unfold_sound universes t Γ A : typing Σ Γ t A -> forall raw,
 TemplateDeltaStrictFocus.unfold declarations universes (trans t) = Some raw ->
 ∑ target, trans target = raw × typing Σ Γ target A × convSpec0 typing Σ Γ t target A.
Proof.
 intros typed raw computed.
 exact (TemplateDeltaFocusSource.unfold_focus_sound wfΣ constants _ _ _ typed _
   (TemplateDeltaStrictFocus.unfold_forget _ _ _ _ computed)).
Qed.
Context (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ).
Lemma unfold_prepared_sound universes t Γ A : typing Σ Γ t A -> forall raw,
 TemplateDeltaStrictFocus.unfold declarations universes (trans t) = Some raw ->
 TemplateDeltaFocusSource.rewrites (Σ := Σ) Γ A t (TemplateDeltaHeights.prepare_head raw).
Proof.
 intros typed raw computed.
 eapply (TemplateDeltaFocusSource.unfold_focused_prepared_sound wfΣ hNorm hInj hHeads constants);
 [exact typed|]. exact (TemplateDeltaStrictFocus.unfold_forget _ _ _ _ computed).
Qed.
Theorem next_sound universes t u Γ A B : typing Σ Γ t A -> typing Σ Γ u B -> forall q,
 TemplateDeltaStrictFocus.next declarations universes (trans t, trans u) = Some q ->
 TemplateDeltaFocusSource.rewrites (Σ := Σ) Γ A t q.1 × TemplateDeltaFocusSource.rewrites (Σ := Σ) Γ B u q.2.
Proof.
 intros left right. unfold TemplateDeltaStrictFocus.next.
 apply TemplateDeltaHeights.next_with_preserves.
 - now apply TemplateDeltaFocusSource.rewrites_refl.
 - now apply TemplateDeltaFocusSource.rewrites_refl.
 - now apply unfold_prepared_sound.
 - now apply unfold_prepared_sound.
Qed.
End Source.
End TemplateDeltaStrictFocusSource.
