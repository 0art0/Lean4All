(* Distributed under the terms of the MIT license. *)
(** Regression checks against accidental selection of the default criterion. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping
  PCUICGuardSpecification PCUICComparisonPositivity PCUICAnnotatedTypingBoundary.

From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalForms PCUICNormalInjectivity PCUICNormalComparisonInduction
  PCUICNormalComparisonEquivalence.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.

Definition rejecting_positivity : PositivityCriterion :=
  {| positive_constructor _ _ _ _ _ := Empty_set |}.

Section ClosednessWithoutStability.
Context {criterion : PositivityCriterion} {cf : checker_flags} {gc : GuardChecker}
  {Σ : global_env_ext} {valid : @wf criterion cf gc Σ.1}.

Example abstract_subject_closed Γ t A (typed : typing Σ Γ t A) :
  closedn #|Γ| t.
Proof. exact (subject_closed (wfΣ := valid) typed). Qed.
End ClosednessWithoutStability.

Example rejecting_constructor_is_impossible P Σ kn md i body indices cd sorts :
  @on_constructor rejecting_positivity P Σ kn md i body indices cd sorts -> Empty_set.
Proof. intro formed. exact (on_ctype_positive formed). Qed.

Example comparison_constructor_certificate {cf : checker_flags} {gc : GuardChecker}
    P Σ kn md i body indices cd sorts :
  @on_constructor (comparison_positivity_criterion (cumulSpec0 typing))
    P Σ kn md i body indices cd sorts ->
  comparison_positive_constructor (cumulSpec0 typing) Σ kn md i [] (cstr_type cd).
Proof. intro formed. exact (on_ctype_positive formed). Qed.

Section AbstractBoundary.
Context {criterion : PositivityCriterion} {stable : PositivityStable}
  {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
  {Σ : global_env_ext} {wellformed : wf Σ}.

(** The full boundary proof must work for an arbitrary selected criterion,
    not merely for the two provided concrete instances. *)
Example abstract_typing_boundary Γ t A :
  typing Σ Γ t A -> ∑ s, typing Σ Γ A (tSort s).
Proof. apply annotated_typing_boundary. Qed.
End AbstractBoundary.

Section ComparisonBoundary.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}.
Local Instance selected_positivity : PositivityCriterion :=
  comparison_positivity_criterion (cumulSpec0 typing).

Example comparison_typing_boundary (Σ : global_env_ext) (wellformed : wf Σ) Γ t A :
  typing Σ Γ t A -> ∑ s, typing Σ Γ A (tSort s).
Proof. apply (annotated_typing_boundary (wfΣ := wellformed)). Qed.
End ComparisonBoundary.

Section AbstractComparison.
Context {criterion : PositivityCriterion} {stable : PositivityStable}
  {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
  {Σ : global_env_ext} (wellformed : wf Σ)
  (normalizes : TypingCertificates.DeepNormalizationIn Σ)
  (injective : DeepTypeCtorInjStatement Σ)
  (head_injective : DeclarativeComparisonInjectivity Σ).

(** The complete normal-form comparison theorem must retain the selected
    criterion through the entire typing and conversion development. *)
Example abstract_normal_comparison Γ t u A n m nA mA s s'
    (left : TypingCertificates.deep_normal Σ Γ t n A nA s)
    (right : TypingCertificates.deep_normal Σ Γ u m A mA s') :
  (normal_form_eqb Σ n m = true) <~> cumulSpec0 typing Σ Γ Conv t u A.
Proof.
  exact (certified_normal_comparison_iff_from_injectivity
    wellformed normalizes injective head_injective left right).
Qed.
End AbstractComparison.

(** The production default must follow upstream's typed specification. *)
Example production_constructor_certificate {cf : checker_flags} {gc : GuardChecker}
    P Σ kn md i body indices cd sorts :
  on_constructor P Σ kn md i body indices cd sorts ->
  comparison_positive_constructor (cumulSpec0 typing) Σ kn md i [] (cstr_type cd).
Proof. intro formed. exact (on_ctype_positive formed). Qed.

Section OrdinaryBoundary.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}.
Local Instance selected_ordinary_positivity : PositivityCriterion :=
  nested_positivity_criterion.
Example ordinary_typing_boundary (Σ : global_env_ext) (wellformed : wf Σ) Γ t A :
  typing Σ Γ t A -> ∑ s, typing Σ Γ A (tSort s).
Proof. apply (annotated_typing_boundary (wfΣ := wellformed)). Qed.
End OrdinaryBoundary.

(** Lookup conversion weakening must remain independent of positivity: the
    production stability instance itself uses this theorem. *)
Example lookup_conversion_without_positivity
    {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
    (Σ : global_env_ext) Γ pb t u A
    (converted : cumulSpec0 typing Σ Γ pb t u A) Σ'
    (agreement : PCUICWeakeningEnv.lookup_agree Σ.1 Σ') :
    cumulSpec0 typing (Σ', Σ.2) Γ pb t u A :=
  @weakening_env_cumulSpec0_lookup cf gc gcc Σ Γ pb t u A converted Σ' agreement.
