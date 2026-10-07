(* Distributed under the terms of the MIT license. *)
(** * Safe conversion of typed translations

    Template terms carry their typed PCUIC annotation source. Normalization
    computes comparison forms according to [normal_derivation]; these forms
    retain the relevance and type information needed for proof erasure and eta.
    The verdict decides [cumulSpec0] for the retained sources. It is not a
    decision procedure for arbitrary unannotated Template syntax.

    As in MetaRocq's safe conversion interface, success carries conversion
    evidence and failure carries a refutation. The normalization procedure is
    an explicit argument, not an axiom or an implementation of normalization. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedTypingBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICNormalCertificate PCUICNormalForms PCUICNormalInjectivity
  PCUICNormalComparisonEquivalence PCUICComputationalNormalComparison.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Template Require Ast.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section SafeConversion.
Context {cf : checker_flags} {Σ : global_env_ext}.

(** An unannotated term together with its checked annotation source. *)
Record typed_translation (Γ : context) (A : term) (v : Ast.term) : Type := {
  translation_source : term;
  translation_typing : typing Σ Γ translation_source A;
  translation_erasure : trans translation_source = v
}.
Arguments translation_source {Γ A v} _.
Arguments translation_typing {Γ A v} _.
Arguments translation_erasure {Γ A v} _.

Definition translate_typed {Γ t A} (ht : typing Σ Γ t A) :
    typed_translation Γ A (trans t) :=
  {| translation_source := t;
     translation_typing := ht;
     translation_erasure := eq_refl |}.

(** Conversion of certified translations retains the chosen annotations.
    There is presently no independent Template typing/conversion theory. *)
Definition translated_conversion {Γ A v w}
    (left : typed_translation Γ A v) (right : typed_translation Γ A w) : Type :=
  cumulSpec0 typing Σ Γ Conv left.(translation_source) right.(translation_source) A.

Record normalization_result (Γ : context) (t A : term) (s : sort) : Type := {
  normalized_term : normal_form;
  normalized_type : normal_form;
  normalization_derivation : normal_derivation Σ
    (nj_normal Γ t normalized_term A normalized_type s)
}.
Arguments normalized_term {Γ t A s} _.
Arguments normalized_type {Γ t A s} _.
Arguments normalization_derivation {Γ t A s} _.

(** A supplied constructive normalization procedure. Its outputs are checked
    by the computational inductive relation, which has no typing premises.
    A closed executable requires a concrete implementation of this function. *)
Definition normalization_function : Type :=
  forall Γ t A s, typing Σ Γ t A -> typing Σ Γ A (tSort s) ->
    normalization_result Γ t A s.

Definition compare_normalizations {Γ t u A s s'}
    (left : normalization_result Γ t A s)
    (right : normalization_result Γ u A s') : bool :=
  normal_form_eqb Σ left.(normalized_term) right.(normalized_term).

(** Failed comparison reports both translated terms and comparison forms. *)
Record conversion_error : Type := {
  error_left : Ast.term;
  error_right : Ast.term;
  error_left_normal : normal_form;
  error_right_normal : normal_form
}.

Inductive conversion_result (P : Type) : Type :=
| ConvSuccess : P -> conversion_result P
| ConvError : conversion_error -> (P -> False) -> conversion_result P.
Arguments ConvSuccess {P} _.
Arguments ConvError {P} _ _.

Definition conversion_answer {P} (r : conversion_result P) : bool :=
  match r with ConvSuccess _ => true | ConvError _ _ => false end.

Context (wfΣ : wf Σ) (hInj : Property1 Σ).

(** Acceptance only needs well-formedness and constructor injectivity. *)
Theorem compare_normalizations_sound {Γ t u A s s'}
    (ht : typing Σ Γ t A) (hu : typing Σ Γ u A)
    (hAs : typing Σ Γ A (tSort s)) (hAs' : typing Σ Γ A (tSort s'))
    (left : normalization_result Γ t A s)
    (right : normalization_result Γ u A s') :
  compare_normalizations left right = true ->
  cumulSpec0 typing Σ Γ Conv t u A.
Proof.
  intro e. eapply (ComputationalComparison.comp_deep_normal_comparison_sound
    wfΣ hInj left.(normalization_derivation) right.(normalization_derivation) e).
  - exact (ComputationalComparison.comp_sorted_at_here hAs).
  - exact (ComputationalComparison.comp_sorted_at_here hAs').
  - exact ht.
  - exact hu.
Qed.

Context (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hApp : CertifiedNeutralAppComparison Σ).

Theorem compare_normalizations_complete {Γ t u A s s'}
    (ht : typing Σ Γ t A) (hu : typing Σ Γ u A)
    (hAs : typing Σ Γ A (tSort s)) (hAs' : typing Σ Γ A (tSort s'))
    (left : normalization_result Γ t A s)
    (right : normalization_result Γ u A s') :
  cumulSpec0 typing Σ Γ Conv t u A -> compare_normalizations left right = true.
Proof.
  exact (normal_derivation_comparison_iff wfΣ hNorm hInj hApp
    ht hu hAs hAs' left.(normalization_derivation) right.(normalization_derivation)).2.
Qed.

(** Witness entry point: no normalization procedure is required here. *)
Definition isconv_normalized {Γ A v w s s'}
    (left : typed_translation Γ A v) (right : typed_translation Γ A w)
    (hAs : typing Σ Γ A (tSort s)) (hAs' : typing Σ Γ A (tSort s'))
    (nl : normalization_result Γ left.(translation_source) A s)
    (nr : normalization_result Γ right.(translation_source) A s') :
    conversion_result (translated_conversion left right).
Proof.
  destruct (compare_normalizations nl nr) eqn:e.
  - apply ConvSuccess. exact (compare_normalizations_sound
      left.(translation_typing) right.(translation_typing) hAs hAs' nl nr e).
  - refine (ConvError {| error_left := v; error_right := w;
        error_left_normal := nl.(normalized_term);
        error_right_normal := nr.(normalized_term) |} _).
    intro hc. pose proof (compare_normalizations_complete
      left.(translation_typing) right.(translation_typing) hAs hAs' nl nr hc).
    congruence.
Defined.

Lemma isconv_normalized_answer {Γ A v w s s'}
    (left : typed_translation Γ A v) (right : typed_translation Γ A w)
    (hAs : typing Σ Γ A (tSort s)) (hAs' : typing Σ Γ A (tSort s'))
    (nl : normalization_result Γ left.(translation_source) A s)
    (nr : normalization_result Γ right.(translation_source) A s') :
  conversion_answer (isconv_normalized left right hAs hAs' nl nr) =
  compare_normalizations nl nr.
Proof.
  destruct (isconv_normalized left right hAs hAs' nl nr) as [yes|err no]; cbn.
  - symmetry. exact (compare_normalizations_complete
      left.(translation_typing) right.(translation_typing) hAs hAs' nl nr yes).
  - destruct (compare_normalizations nl nr) eqn:e; [|reflexivity].
    exfalso. apply no. exact (compare_normalizations_sound
      left.(translation_typing) right.(translation_typing) hAs hAs' nl nr e).
Qed.

(** Normalize, then compare. Sorting is recovered from source typing. *)
Definition isconv_template (normalize : normalization_function)
    {Γ A v w} (left : typed_translation Γ A v) (right : typed_translation Γ A w) :
    conversion_result (translated_conversion left right) :=
  let sl := annotated_typing_boundary (wfΣ := wfΣ) left.(translation_typing) in
  let sr := annotated_typing_boundary (wfΣ := wfΣ) right.(translation_typing) in
  isconv_normalized left right sl.π2 sr.π2
    (normalize _ _ _ _ left.(translation_typing) sl.π2)
    (normalize _ _ _ _ right.(translation_typing) sr.π2).

(** Public entry point on two PCUIC terms at the same assigned type. *)
Definition isconv_term (normalize : normalization_function) {Γ t u A}
    (ht : typing Σ Γ t A) (hu : typing Σ Γ u A) :
    conversion_result (cumulSpec0 typing Σ Γ Conv t u A) :=
  isconv_template normalize (translate_typed ht) (translate_typed hu).

Theorem conversion_result_sound {P} (r : conversion_result P) :
  conversion_answer r = true -> P.
Proof. destruct r; cbn; [intros _; assumption|discriminate]. Qed.

Theorem conversion_result_rejects {P} (r : conversion_result P) :
  conversion_answer r = false -> P -> False.
Proof. destruct r; cbn; [discriminate|intros _; assumption]. Qed.

Theorem isconv_template_iff (normalize : normalization_function) {Γ A v w}
    (left : typed_translation Γ A v) (right : typed_translation Γ A w) :
  (conversion_answer (isconv_template normalize left right) = true) <~>
  translated_conversion left right.
Proof.
  split.
  - apply conversion_result_sound.
  - intro hc. destruct (isconv_template normalize left right) as [yes|err no]; cbn.
    + reflexivity.
    + exfalso. exact (no hc).
Qed.

Theorem isconv_term_iff (normalize : normalization_function) {Γ t u A}
    (ht : typing Σ Γ t A) (hu : typing Σ Γ u A) :
  (conversion_answer (isconv_term normalize ht hu) = true) <~>
  cumulSpec0 typing Σ Γ Conv t u A.
Proof.
  split.
  - apply conversion_result_sound.
  - intro hc. destruct (isconv_term normalize ht hu) as [yes|err no]; cbn.
    + reflexivity.
    + exfalso. exact (no hc).
Qed.

(** Neither a different valid normalization nor different typing certificates
    can change the answer: both procedures decide the same conversion. *)
Theorem isconv_term_answer_independent
    (normalize normalize' : normalization_function) {Γ t u A}
    (ht ht' : typing Σ Γ t A) (hu hu' : typing Σ Γ u A) :
  conversion_answer (isconv_term normalize ht hu) =
  conversion_answer (isconv_term normalize' ht' hu').
Proof.
  destruct (isconv_term normalize ht hu) as [yes|err no];
    destruct (isconv_term normalize' ht' hu') as [yes'|err' no']; cbn.
  - reflexivity.
  - exfalso. exact (no' yes).
  - exfalso. exact (no yes').
  - reflexivity.
Qed.
End SafeConversion.

Arguments translation_source {cf Σ Γ A v} _.
Arguments translation_typing {cf Σ Γ A v} _.
Arguments translation_erasure {cf Σ Γ A v} _.
Arguments normalized_term {cf Σ Γ t A s} _.
Arguments normalized_type {cf Σ Γ t A s} _.
Arguments normalization_derivation {cf Σ Γ t A s} _.
Arguments ConvSuccess {P} _.
Arguments ConvError {P} _ _.
