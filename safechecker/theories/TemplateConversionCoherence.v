(* Distributed under the terms of the MIT license. *)
(** Erasing annotations does not identify nonconvertible well-typed terms.

    Recovery is used only in the proofs: its determinism provides a common
    intermediate term. The direct Template comparison does not call recovery.
    The hypotheses below are the existing annotation-recovery hypotheses,
    including compatibility of the abstract guard and recursive-block checks. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICConversionChain.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalSound.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateAnnotationRecovery
  TemplateFixpointCompleteness TemplateMetadataCompleteness
  PCUICSafeConversionComplete TemplateConversion TemplateSyntaxEquality
  TemplateConversionCorrectness TemplateConversionReduction.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Coherence.
Context {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
  (compatible : annotation_recursive_compatibility (Σ := Σ)).

(** A common successful inference run provides the same subject even
    when the two sources were assigned different types. This is a proof-only
    reconstruction: the executable direct comparator does not call it. *)
Theorem typed_erasure_common_reconstruction {Γ t u A B}
  (ht : typing Σ Γ t A) (hu : typing Σ Γ u B) (erased : trans t = trans u) :
  ∥ {v : term & cumulSpec0 typing Σ Γ Conv t v A * cumulSpec0 typing Σ Γ Conv u v B} ∥.
Proof.
  pose (hwΓ := sq (typing_wf_local ht)).
  destruct (infer_typed_template_annotations_complete wfΣ hInj hNorm hComparison
    guards compatible ht hwΓ) as [nt complete_t].
  destruct (infer_typed_template_annotations_complete wfΣ hInj hNorm hComparison
    guards compatible hu hwΓ) as [nu complete_u].
  destruct (complete_t (Nat.max nt nu) (Nat.le_max_l nt nu))
    as [left [found_left conv_left]].
  destruct (complete_u (Nat.max nt nu) (Nat.le_max_r nt nu))
    as [right [found_right conv_right]].
  pose (subject := fun raw => option_map (fun r => r.π1)
    (infer_template_annotations wfΣ hInj hNorm hComparison guards
      (Nat.max nt nu) Γ hwΓ raw)).
  assert (left_subject : subject (trans t) = Some left.π1).
  { unfold subject. now rw found_left. }
  assert (right_subject : subject (trans u) = Some right.π1).
  { unfold subject. now rw found_right. }
  pose proof (eq_trans (eq_sym left_subject)
    (eq_trans (f_equal subject erased) right_subject)) as common.
  injection common as same. rw -same in conv_right.
  destruct conv_left as [conv_left], conv_right as [conv_right].
  apply sq. exists left.π1. exact (conv_left, conv_right).
Qed.

(** Exact erasure also gives conversion when the sources initially have
    different assigned types. The common reconstruction can be retyped at
    the left source's type before joining the two conversions. *)
Theorem typed_erasure_heterogeneous_conversion {Γ t u A B}
  (ht : typing Σ Γ t A) (hu : typing Σ Γ u B) (erased : trans t = trans u) :
  ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
  destruct (typed_erasure_common_reconstruction ht hu erased) as [[v [left right]]].
  pose proof (at_A := (cumul_typing wfΣ _ Conv _ _ _ left).2).
  pose proof (back := conversion_retype wfΣ (cumul_Sym typing Σ Γ Conv u v B right) at_A).
  apply sq. eapply cumul_Trans.
  - exact (typing_closed_context (wfΣ := wfΣ) ht).
  - exact left.
  - exact back.
Qed.

(** Any type assigned to one well-typed annotation of a raw term can be
    assigned to every other well-typed annotation of that same raw term. *)
Theorem typed_erasure_retyping {Γ t u A B}
  (ht : typing Σ Γ t A) (hu : typing Σ Γ u B) (erased : trans t = trans u) :
  ∥ typing Σ Γ t B ∥.
Proof.
  destruct (typed_erasure_heterogeneous_conversion hu ht (eq_sym erased)) as [converted].
  exact (sq (cumul_typing wfΣ _ Conv _ _ _ converted).2).
Qed.

Theorem typed_erasure_conversion {Γ t u A s}
  (ht : typing Σ Γ t A) (hu : typing Σ Γ u A)
  (hAs : typing Σ Γ A (tSort s)) (erased : trans t = trans u) :
  ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof. exact (typed_erasure_heterogeneous_conversion ht hu erased).
Qed.

(** The certified checker must accept equal erasures when the source typing
    premises are established. This rules out the synthetic regression's
    erased-annotation rejection in the well-typed domain. *)
Theorem certified_view_equal_erasure {Γ t u A s}
  (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
  (hAs : ∥ typing Σ Γ A (tSort s) ∥) (erased : trans t = trans u) :
  conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm)
    (sq hComparison) ht hu hAs) = true.
Proof.
  apply isconv_term_view_iff.
  destruct ht as [ht], hu as [hu], hAs as [hAs].
  exact (typed_erasure_conversion ht hu hAs erased).
Qed.

(** Conversion itself is independent of the chosen well-typed annotation
    sources on both sides, not only when the two compared erasures are equal. *)
Theorem typed_erasure_conversion_invariant {Γ t t' u u' A s}
  (ht : typing Σ Γ t A) (ht' : typing Σ Γ t' A)
  (hu : typing Σ Γ u A) (hu' : typing Σ Γ u' A)
  (hAs : typing Σ Γ A (tSort s))
  (left_erased : trans t = trans t') (right_erased : trans u = trans u') :
  (∥ cumulSpec0 typing Σ Γ Conv t u A ∥ <->
   ∥ cumulSpec0 typing Σ Γ Conv t' u' A ∥).
Proof.
  destruct (typed_erasure_conversion ht ht' hAs left_erased) as [left].
  destruct (typed_erasure_conversion hu hu' hAs right_erased) as [right].
  pose proof (closed := typing_closed_context (wfΣ := wfΣ) ht).
  split; intros [converted]; apply sq.
  - eapply cumul_Trans; [exact closed|apply cumul_Sym; exact left|].
    eapply cumul_Trans; [exact closed|exact converted|exact right].
  - eapply cumul_Trans; [exact closed|exact left|].
    eapply cumul_Trans; [exact closed|exact converted|now apply cumul_Sym].
Qed.

Theorem certified_view_erasure_invariant {Γ t t' u u' A s}
  (ht : ∥ typing Σ Γ t A ∥) (ht' : ∥ typing Σ Γ t' A ∥)
  (hu : ∥ typing Σ Γ u A ∥) (hu' : ∥ typing Σ Γ u' A ∥)
  (hAs : ∥ typing Σ Γ A (tSort s) ∥)
  (left_erased : trans t = trans t') (right_erased : trans u = trans u') :
  conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm)
    (sq hComparison) ht hu hAs) =
  conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm)
    (sq hComparison) ht' hu' hAs).
Proof.
  assert (invariant : ∥ cumulSpec0 typing Σ Γ Conv t u A ∥ <->
    ∥ cumulSpec0 typing Σ Γ Conv t' u' A ∥).
  { destruct ht as [ht0], ht' as [ht0'], hu as [hu0], hu' as [hu0'], hAs as [hAs0].
    exact (typed_erasure_conversion_invariant ht0 ht0' hu0 hu0' hAs0 left_erased right_erased). }
  destruct invariant as [forward backward].
  destruct (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm)
      (sq hComparison) ht hu hAs) as [converted|error rejected];
    destruct (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm)
      (sq hComparison) ht' hu' hAs) as [converted'|error' rejected'];
    cbn; try reflexivity.
  - exfalso. exact (rejected' (forward converted)).
  - exfalso. exact (rejected (backward converted')).
Qed.

(** Direct reflexivity is sound even when the annotated sources differ.
    No budget is needed, and recovery is absent from the executable side. *)
Theorem template_equal_erasure_agrees declarations universes fuel {Γ t u A s}
  (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
  (hAs : ∥ typing Σ Γ A (tSort s) ∥) (erased : trans t = trans u) :
  isconv_template_direct declarations universes fuel (trans_local Γ)
    (trans A) s (trans t) (trans u) =
  Some (conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm)
    (sq hComparison) ht hu hAs)).
Proof.
  rw (certified_view_equal_erasure ht hu hAs erased).
  rw -erased. apply template_compare_reflexive.
Qed.

(** Both sources may take different numbers of contractions and reach
    different annotations of the same raw endpoint. *)
Theorem template_surface_join_conversion {Γ t u A s raw}
  (ht : typing Σ Γ t A) (hu : typing Σ Γ u A)
  (hAs : typing Σ Γ A (tSort s))
  (left : template_surface_steps (trans t) raw)
  (right : template_surface_steps (trans u) raw) :
  ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
  destruct (template_surface_steps_sound wfΣ hInj _ _ left _ _ _ ht eq_refl)
    as [t' [erased_t converted_t]].
  destruct (template_surface_steps_sound wfΣ hInj _ _ right _ _ _ hu eq_refl)
    as [u' [erased_u converted_u]].
  destruct (typed_erasure_conversion
    (cumul_typing wfΣ _ Conv _ _ _ converted_t).2
    (cumul_typing wfΣ _ Conv _ _ _ converted_u).2 hAs
    (eq_trans erased_t (eq_sym erased_u))) as [middle].
  pose proof (closed := typing_closed_context (wfΣ := wfΣ) ht).
  apply sq. eapply cumul_Trans; [exact closed|exact converted_t|].
  eapply cumul_Trans; [exact closed|exact middle|now apply cumul_Sym].
Qed.

Theorem template_surface_join_agrees declarations universes {Γ t u A s raw}
  (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
  (hAs : ∥ typing Σ Γ A (tSort s) ∥)
  (left : template_surface_steps (trans t) raw)
  (right : template_surface_steps (trans u) raw)
  (stopped : template_surface_step raw = None) :
  eventually (fun fuel =>
    isconv_template_direct declarations universes fuel (trans_local Γ)
      (trans A) s (trans t) (trans u) =
    Some (conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm)
      (sq hComparison) ht hu hAs))).
Proof.
  assert (certified : conversion_answer (isconv_term_view (sq wfΣ) (sq hInj)
      (sq hNorm) (sq hComparison) ht hu hAs) = true).
  { apply isconv_term_view_iff.
    destruct ht as [ht], hu as [hu], hAs as [hAs].
    exact (template_surface_join_conversion ht hu hAs left right). }
  destruct (template_surface_join_accepted _ _ _ left right stopped) as [bound complete].
  exists bound. intros fuel enough. rw certified.
  unfold isconv_template_direct, template_compare, template_compare_with.
  now rw (complete fuel enough).
Qed.

End Coherence.
