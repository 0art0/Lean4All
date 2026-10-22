(* Distributed under the terms of the MIT license. *)
(** Conversion can be transported independently of a typing induction once
    the target endpoints are typed and both environments have the same exact
    Template view. The inferred Template comparison does not take their PCUIC
    assigned types as an input. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICConversionBoundary PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity
  PCUICNormalCertificate PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion
  TemplateConversionSplitTotality TemplateEnvUniverses.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Transport.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σs Σt : global_env_ext}
  (source_wf : wf Σs) (target_wf : wf Σt)
  (source_injective : Property1 Σs) (target_injective : Property1 Σt)
  (source_normalizes : TypingCertificates.DeepNormalizationIn Σs)
  (target_normalizes : TypingCertificates.DeepNormalizationIn Σt)
  (source_comparison : DeclarativeComparisonInjectivity Σs)
  (target_comparison : DeclarativeComparisonInjectivity Σt)
  {declarations}
  (source_declarations : trans_global_decls Σs.1.(PCUICEnvironment.declarations) = Some declarations)
  (target_declarations : trans_global_decls Σt.1.(PCUICEnvironment.declarations) = Some declarations)
  (universes : template_constraint_universes Σs = template_constraint_universes Σt).

Theorem equal_erasure_environment_conversion {Γs Γt t u t' u' A A' B'}
    (contexts : trans_local Γs = trans_local Γt)
    (left_erased : trans t = trans t') (right_erased : trans u = trans u')
    (converted : cumulSpec0 typing Σs Γs Conv t u A)
    (left_target : typing Σt Γt t' A') (right_target : typing Σt Γt u' B') :
  ∥ cumulSpec0 typing Σt Γt Conv t' u' A' ∥.
Proof.
  destruct (cumul_typing source_wf _ _ _ _ _ converted) as [left_source right_source].
  destruct (annotated_typing_boundary (wfΣ := source_wf) left_source) as [s sorted_source].
  destruct (annotated_typing_boundary (wfΣ := target_wf) left_target) as [s' sorted_target].
  pose proof (accepted := proj2
    (infer_template_conversion_split_iff source_wf source_injective source_normalizes
      source_comparison source_declarations (sq left_source) (sq right_source) (sq sorted_source))
    (sq converted)).
  rw universes contexts left_erased right_erased in accepted.
  exact (proj1 (infer_template_conversion_split_iff target_wf target_injective target_normalizes
    target_comparison target_declarations (sq left_target) (sq right_target) (sq sorted_target)) accepted).
Qed.
End Transport.

Section EqualErasure.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  {declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).

Lemma typed_equal_erasure_conversion {Γ t u A B}
    (left : typing Σ Γ t A) (right : typing Σ Γ u B)
    (erased : trans t = trans u) :
  ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
  eapply (equal_erasure_environment_conversion wfΣ wfΣ hInj hInj hNorm hNorm
    hComparison hComparison translated translated eq_refl
    (t := t) (u := t)); try reflexivity; try eassumption.
  exact (cumul_Refl typing Σ Γ Conv t A left).
Qed.

Lemma typed_equal_erasure_retyping {Γ t u A B}
    (left : typing Σ Γ t A) (right : typing Σ Γ u B)
    (erased : trans t = trans u) :
  ∥ typing Σ Γ u A ∥.
Proof.
  destruct (typed_equal_erasure_conversion left right erased) as [converted].
  apply sq. exact (cumul_typing wfΣ _ Conv _ _ _ converted).2.
Qed.

Lemma typing_retarget_equal_erasure_type {Γ t A B s}
    (typed : typing Σ Γ t A) (sorted : typing Σ Γ B (tSort s))
    (erased : trans A = trans B) :
  ∥ typing Σ Γ t B ∥.
Proof.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [sA sortedA].
  destruct (typed_equal_erasure_retyping sorted sortedA (eq_sym erased)) as [resortedA].
  destruct (typed_equal_erasure_conversion resortedA sorted erased) as [converted].
  apply sq. exact (type_Cumul Σ Γ t A B s typed sorted converted).
Qed.
End EqualErasure.
