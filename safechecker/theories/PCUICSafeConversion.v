(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
(** * Safe conversion of typed translations

    Template terms carry their typed PCUIC annotation source. Normalization
    computes comparison forms according to [normal_derivation]; these forms
    retain the relevance and type information needed for proof erasure and eta.
    The verdict decides [cumulSpec0] for the retained sources. It is not a
    decision procedure for arbitrary unannotated Template syntax.

    As in MetaRocq's safe conversion interface, success carries conversion
    evidence and failure carries a refutation. The normalization procedure is
    an explicit argument, not an axiom or an implementation of normalization.

    Every certificate here is SQUASHED, and so are the assumptions: the answer
    is [compare_normalizations], a boolean computed from the two normal forms,
    and everything else is a proposition.  That is what makes the comparison
    soundness machinery, and with it the injectivity assumption it runs on,
    disappear under extraction: a proof of a proposition is erased, however it
    was obtained. *)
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
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}.

(** An unannotated term together with its checked annotation source.  The
    source and the SORT its type lives at are data: the first is the term the
    checker returns, the second is what the normalizer is called at, which is
    why it is recorded rather than read off a derivation. *)
Record typed_translation (Γ : context) (A : term) (v : Ast.term) : Type := {
  translation_source : term;
  translation_sort : sort;
  translation_typing : ∥ typing Σ Γ translation_source A ∥;
  translation_sorted : ∥ typing Σ Γ A (tSort translation_sort) ∥;
  translation_erasure : trans translation_source = v
}.
Arguments translation_source {Γ A v} _.
Arguments translation_sort {Γ A v} _.
Arguments translation_typing {Γ A v} _.
Arguments translation_sorted {Γ A v} _.
Arguments translation_erasure {Γ A v} _.

Definition translate_typed_sq {Γ t A s} (ht : ∥ typing Σ Γ t A ∥)
    (hA : ∥ typing Σ Γ A (tSort s) ∥) : typed_translation Γ A (trans t) :=
  {| translation_source := t;
     translation_sort := s;
     translation_typing := ht;
     translation_sorted := hA;
     translation_erasure := eq_refl |}.

Definition translate_typed {Γ t A s} (ht : typing Σ Γ t A)
    (hA : typing Σ Γ A (tSort s)) : typed_translation Γ A (trans t) :=
  translate_typed_sq (sq ht) (sq hA).

(** Conversion of certified translations retains the chosen annotations.
    There is presently no independent Template typing/conversion theory. *)
Definition translated_conversion {Γ A v w}
    (left : typed_translation Γ A v) (right : typed_translation Γ A w) : Type :=
  cumulSpec0 typing Σ Γ Conv left.(translation_source) right.(translation_source) A.

(** The normalization result is NOT squashed: the comparison forms are the
    data the verdict is computed from.  The derivation beside them is the
    evaluator's own, built from syntax, and costs no assumption. *)
Record normalization_result (Γ : context) (t A : term) (s : sort) : Type := {
  normalized_term : normal_form;
  normalized_type : normal_form;
  normalization_derivation : normal_derivation Σ
    (nj_normal Γ t normalized_term A normalized_type s)
}.
Arguments normalized_term {Γ t A s} _.
Arguments normalized_type {Γ t A s} _.
Arguments normalization_derivation {Γ t A s} _.

(** A supplied constructive normalization procedure.  Its typing arguments are
    SQUASHED: the evaluator computes from syntax, and the certificates only
    justify that the computation is defined. *)
Definition normalization_function : Type :=
  forall Γ t A s, ∥ typing Σ Γ t A ∥ -> ∥ typing Σ Γ A (tSort s) ∥ ->
    normalization_result Γ t A s.

(** Annotation recovery also exposes a type's head without knowing its sort.
    The sort witness justifies termination inside a proposition; it is not
    an input to the computation. *)
Record annotation_normalization_function : Type := {
  annotation_normalizer : forall Γ t A s,
    ∥ typing Σ Γ t A ∥ -> ∥ typing Σ Γ A (tSort s) ∥ ->
    normalization_result Γ t A s;
  normalize_annotated_head : forall Γ A,
    ∥ ∑ s : sort, typing Σ Γ A (tSort s) ∥ ->
    ∑ u : term, ∥ whred Σ Γ A u * whnf Σ Γ u ∥
}.
Coercion annotation_normalizer : annotation_normalization_function >-> Funclass.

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

(** Keep successful evidence for callers whose fallback handles rejection. *)
Definition conversion_success {P} (r : conversion_result P) : option P :=
  match r with ConvSuccess proof => Some proof | ConvError _ _ => None end.

Context (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥).

(** Acceptance only needs well-formedness and constructor injectivity, and
    needs them only propositionally. *)
Theorem compare_normalizations_sound {Γ t u A s s'}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) (hAs' : ∥ typing Σ Γ A (tSort s') ∥)
    (left : normalization_result Γ t A s)
    (right : normalization_result Γ u A s') :
  compare_normalizations left right = true ->
  ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
  intro e. sq.
  eapply (ComputationalComparison.comp_deep_normal_comparison_sound
    wfΣ hInj left.(normalization_derivation) right.(normalization_derivation) e).
  - exact (ComputationalComparison.comp_sorted_at_here hAs).
  - exact (ComputationalComparison.comp_sorted_at_here hAs').
  - exact ht.
  - exact hu.
Qed.

Context (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).

Theorem compare_normalizations_complete {Γ t u A s s'}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) (hAs' : ∥ typing Σ Γ A (tSort s') ∥)
    (left : normalization_result Γ t A s)
    (right : normalization_result Γ u A s') :
  ∥ cumulSpec0 typing Σ Γ Conv t u A ∥ ->
  compare_normalizations left right = true.
Proof.
  intro hc. sq.
  exact ((normal_derivation_comparison_iff_from_injectivity wfΣ hNorm hInj hComparison
    ht hu hAs hAs' left.(normalization_derivation)
    right.(normalization_derivation)).2 hc).
Qed.

(** Witness entry point: no normalization procedure is required here.  The
    sorts the two sides were normalized at are the ones they record. *)
Definition isconv_normalized {Γ A v w}
    (left : typed_translation Γ A v) (right : typed_translation Γ A w)
    (nl : normalization_result Γ left.(translation_source) A
      left.(translation_sort))
    (nr : normalization_result Γ right.(translation_source) A
      right.(translation_sort)) :
    conversion_result (∥ translated_conversion left right ∥).
Proof.
  destruct (compare_normalizations nl nr) eqn:e.
  - apply ConvSuccess. exact (compare_normalizations_sound
      left.(translation_typing) right.(translation_typing)
      left.(translation_sorted) right.(translation_sorted) nl nr e).
  - refine (ConvError {| error_left := v; error_right := w;
        error_left_normal := nl.(normalized_term);
        error_right_normal := nr.(normalized_term) |} _).
    intro hc. pose proof (compare_normalizations_complete
      left.(translation_typing) right.(translation_typing)
      left.(translation_sorted) right.(translation_sorted) nl nr hc).
    congruence.
Defined.

Lemma isconv_normalized_answer {Γ A v w}
    (left : typed_translation Γ A v) (right : typed_translation Γ A w)
    (nl : normalization_result Γ left.(translation_source) A
      left.(translation_sort))
    (nr : normalization_result Γ right.(translation_source) A
      right.(translation_sort)) :
  conversion_answer (isconv_normalized left right nl nr) =
  compare_normalizations nl nr.
Proof.
  destruct (isconv_normalized left right nl nr) as [yes|err no]; cbn.
  - symmetry. exact (compare_normalizations_complete
      left.(translation_typing) right.(translation_typing)
      left.(translation_sorted) right.(translation_sorted) nl nr yes).
  - destruct (compare_normalizations nl nr) eqn:e; [|reflexivity].
    exfalso. apply no. exact (compare_normalizations_sound
      left.(translation_typing) right.(translation_typing)
      left.(translation_sorted) right.(translation_sorted) nl nr e).
Qed.

(** Normalize, then compare.  The sorts come from the translations, not from a
    derivation: reading a sort off a typing certificate would make the
    certificate computational. *)
Definition isconv_template (normalize : normalization_function)
    {Γ A v w} (left : typed_translation Γ A v) (right : typed_translation Γ A w) :
    conversion_result (∥ translated_conversion left right ∥) :=
  isconv_normalized left right
    (normalize _ _ _ _ left.(translation_typing) left.(translation_sorted))
    (normalize _ _ _ _ right.(translation_typing) right.(translation_sorted)).

(** Public entry point on two PCUIC terms at the same assigned type. *)
Definition isconv_term (normalize : normalization_function) {Γ t u A s}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hA : ∥ typing Σ Γ A (tSort s) ∥) :
    conversion_result (∥ cumulSpec0 typing Σ Γ Conv t u A ∥) :=
  isconv_template normalize (translate_typed_sq ht hA) (translate_typed_sq hu hA).

Theorem conversion_result_sound {P} (r : conversion_result P) :
  conversion_answer r = true -> P.
Proof. destruct r; cbn; [intros _; assumption|discriminate]. Qed.

Theorem conversion_result_rejects {P} (r : conversion_result P) :
  conversion_answer r = false -> P -> False.
Proof. destruct r; cbn; [discriminate|intros _; assumption]. Qed.

Theorem conversion_result_iff {P} (r : conversion_result P) :
  (conversion_answer r = true) <~> P.
Proof.
  split; [apply conversion_result_sound|].
  intro p. destruct r as [yes|e no]; cbn; [reflexivity|].
  exfalso. exact (no p).
Qed.

Theorem conversion_result_rejection_iff {P} (r : conversion_result P) :
  (conversion_answer r = false) <~> (P -> False).
Proof.
  split; [apply conversion_result_rejects|].
  intro no. destruct r as [yes|e rejected]; cbn.
  - exfalso. exact (no yes).
  - reflexivity.
Qed.

Theorem conversion_result_answer_agrees {P} (left right : conversion_result P) :
  conversion_answer left = conversion_answer right.
Proof.
  destruct left as [yes|e no]; destruct right as [yes'|e' no']; cbn.
  - reflexivity.
  - exfalso. exact (no' yes).
  - exfalso. exact (no yes').
  - reflexivity.
Qed.

Theorem isconv_template_iff (normalize : normalization_function) {Γ A v w}
    (left : typed_translation Γ A v) (right : typed_translation Γ A w) :
  (conversion_answer (isconv_template normalize left right) = true) <~>
  ∥ translated_conversion left right ∥.
Proof. apply conversion_result_iff. Qed.

Theorem isconv_term_iff (normalize : normalization_function) {Γ t u A s}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hA : ∥ typing Σ Γ A (tSort s) ∥) :
  (conversion_answer (isconv_term normalize ht hu hA) = true) <~>
  ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof. apply conversion_result_iff. Qed.

(** Neither a different valid normalization nor different typing certificates
    can change the answer: both procedures decide the same conversion. *)
Theorem isconv_term_answer_independent
    (normalize normalize' : normalization_function) {Γ t u A s s'}
    (ht ht' : ∥ typing Σ Γ t A ∥) (hu hu' : ∥ typing Σ Γ u A ∥)
    (hA : ∥ typing Σ Γ A (tSort s) ∥) (hA' : ∥ typing Σ Γ A (tSort s') ∥) :
  conversion_answer (isconv_term normalize ht hu hA) =
  conversion_answer (isconv_term normalize' ht' hu' hA').
Proof. apply conversion_result_answer_agrees. Qed.
End SafeConversion.

Arguments translation_source {cf gc Σ Γ A v} _.
Arguments translation_sort {cf gc Σ Γ A v} _.
Arguments translation_typing {cf gc Σ Γ A v} _.
Arguments translation_sorted {cf gc Σ Γ A v} _.
Arguments translation_erasure {cf gc Σ Γ A v} _.
Arguments normalized_term {cf gc Σ Γ t A s} _.
Arguments normalized_type {cf gc Σ Γ t A s} _.
Arguments normalization_derivation {cf gc Σ Γ t A s} _.
Arguments ConvSuccess {P} _.
Arguments ConvError {P} _ _.
