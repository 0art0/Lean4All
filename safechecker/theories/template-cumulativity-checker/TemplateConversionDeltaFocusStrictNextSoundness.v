(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.SafeChecker Require Import TemplateConversion
 TemplateConversionDeltaFocusStrictNext TemplateConversionDeltaFocusStrictSoundness
 TemplateConversionDeltaFocusSoundness.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity.
From MetaRocq.Common Require Import config.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
Import TemplateConversionFoundations.TemplateConversionTranslation
 TemplateConversionFoundations.TemplateConversionEnvironment.
Local Open Scope type_scope.
Module TemplateDeltaStrictNextSource.
Section Source.
Context {pc : PositivityCriterion} {pst : PositivityStable}
 {cf : checker_flags} {gc : GuardChecker}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations}
 (constants : template_constants_translated Σ declarations).
Theorem next_sound universes t u Γ A B : typing Σ Γ t A -> typing Σ Γ u B -> forall pair,
 TemplateDeltaStrictNext.next_after_probe declarations universes (trans t, trans u) = Some pair ->
 TemplateDeltaFocusSource.rewrites (Σ := Σ) Γ A t pair.1 ×
 TemplateDeltaFocusSource.rewrites (Σ := Σ) Γ B u pair.2.
Proof.
 intros left right pair computed. unfold TemplateDeltaStrictNext.next_after_probe in computed.
 eapply TemplateDeltaStrictNext.next_with_preserves; [| | | |exact computed].
 - now apply TemplateDeltaFocusSource.rewrites_refl.
 - now apply TemplateDeltaFocusSource.rewrites_refl.
 - now apply (TemplateDeltaStrictFocusSource.unfold_sound wfΣ constants).
 - now apply (TemplateDeltaStrictFocusSource.unfold_sound wfΣ constants).
Qed.
End Source.
End TemplateDeltaStrictNextSource.
