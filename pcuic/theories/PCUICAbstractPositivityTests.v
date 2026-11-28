(* Distributed under the terms of the MIT license. *)
(** Regression checks against accidental selection of the default criterion. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping
  PCUICGuardSpecification PCUICComparisonPositivity PCUICAnnotatedTypingBoundary.

From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalForms PCUICNormalInjectivity PCUICNormalComparisonInduction
  PCUICNormalComparisonEquivalence.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICCumulativitySpec PCUICNestedPositivity.

Definition rejecting_positivity : PositivityCriterion :=
  {| positive_inductive _ _ _ := Empty_set |}.

Section ClosednessWithoutStability.
Context {criterion : PositivityCriterion} {cf : checker_flags} {gc : GuardChecker}
  {Σ : global_env_ext} {valid : @wf criterion cf gc Σ.1}.

Example abstract_subject_closed Γ t A (typed : Σ ⨾ Γ ⊢ t : A) :
  closedn #|Γ| t.
Proof. exact (subject_closed (wfΣ := valid) typed). Qed.
End ClosednessWithoutStability.

Example rejecting_block_is_impossible P Σ kn md :
  arities_decl md <> md ->
  @on_inductive rejecting_positivity P Σ kn md -> Empty_set.
Proof.
  intros completed formed.
  destruct (on_inductive_positive formed) as [staged|rejected].
  - exfalso. exact (completed staged).
  - exact rejected.
Qed.

Example comparison_constructor_certificate {cf : checker_flags} {gc : GuardChecker}
    Σ kn md i body k cd :
  @on_inductive (comparison_positivity_criterion (convSpec0 typing))
    (lift_typing typing) Σ kn md ->
  nth_error md.(ind_bodies) i = Some body ->
  nth_error body.(ind_ctors) k = Some cd ->
  comparison_positive_constructor (convSpec0 typing) Σ kn md i [] (cstr_type cd).
Proof. apply comparison_positivity_constructor. Qed.

Section BooleanBlockPolicies.
Context (Σ : global_env_ext) (kn : kername).

Definition positivity_test_constructor : constructor_body :=
  {| cstr_name := "ctor"; cstr_args := []; cstr_indices := [];
     cstr_type := tInd (mkInd kn 0) [] []; cstr_arity := 0 |}.

Definition positivity_test_body (constructors : list constructor_body) : one_inductive_body :=
  {| ind_name := "body"; ind_indices := []; ind_sort := Sort.type0;
     ind_type := tSort Sort.type0; ind_type_sort := Sort.super Sort.type0;
     ind_kelim := Some IntoAny; ind_ctors := constructors; ind_projs := [];
     ind_relevance := Relevant |}.

Definition positivity_test_block (bodies : list one_inductive_body) : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 0; ind_npars_rec := 0; ind_params := [];
     ind_bodies := bodies; ind_universes := Monomorphic_ctx; ind_variance := None |}.

Definition first_component_only :=
  check_mutual_inductive_body (fun i _ => Nat.eqb i 0).

Example constructor_check_starts_at_component_zero :
  first_component_only (positivity_test_block [positivity_test_body [positivity_test_constructor]]) = true.
Proof. reflexivity. Qed.

Example constructor_check_visits_later_components :
  first_component_only (positivity_test_block
    [positivity_test_body []; positivity_test_body [positivity_test_constructor]]) = false.
Proof. reflexivity. Qed.

Definition check_no_mutual (Σ : global_env_ext) (kn : kername) (md : mutual_inductive_body) :=
  (Nat.leb (List.length md.(ind_bodies)) 1 &&
    check_mutual_inductive_body (fun _ _ => true) md)%bool.

Example singleton_policy_accepts_one_component :
  check_no_mutual Σ kn (positivity_test_block [positivity_test_body []]) = true.
Proof. reflexivity. Qed.

Example singleton_policy_rejects_two_empty_components :
  check_no_mutual Σ kn (positivity_test_block [positivity_test_body []; positivity_test_body []]) = false.
Proof. reflexivity. Qed.
Example singleton_policy_rejects_formed_mutual P :
  @on_inductive (positivity_criterion_of_bool check_no_mutual) P Σ kn
    (positivity_test_block [positivity_test_body []; positivity_test_body []]) ->
  False.
Proof.
  intro formed.
  destruct (on_inductive_positive formed) as [staged|accepted].
  - discriminate staged.
  - destruct accepted as [accepted]. discriminate accepted.
Qed.
End BooleanBlockPolicies.

Section AbstractBoundary.
Context {criterion : PositivityCriterion} {stable : PositivityStable}
  {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
  {Σ : global_env_ext} {wellformed : wf Σ}.

(** The full boundary proof must work for an arbitrary selected criterion,
    not merely for the two provided concrete instances. *)
Example abstract_typing_boundary Γ t A :
  Σ ⨾ Γ ⊢ t : A -> ∑ s, Σ ⨾ Γ ⊢ A : tSort s.
Proof. apply annotated_typing_boundary. Qed.
End AbstractBoundary.

Section ComparisonBoundary.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}.
Local Instance selected_positivity : PositivityCriterion :=
  comparison_positivity_criterion (convSpec0 typing).

Example comparison_typing_boundary (Σ : global_env_ext) (wellformed : wf Σ) Γ t A :
  Σ ⨾ Γ ⊢ t : A -> ∑ s, Σ ⨾ Γ ⊢ A : tSort s.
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
  (normal_form_eqb Σ n m = true) <~> Σ ⨾ Γ ⊢ t ≡ u : A.
Proof.
  exact (certified_normal_comparison_iff_from_injectivity
    wellformed normalizes injective head_injective left right).
Qed.
End AbstractComparison.

(** The production default must follow upstream's typed specification. *)
Example production_constructor_certificate {cf : checker_flags} {gc : GuardChecker}
    Σ kn md i body k cd :
  on_inductive (lift_typing typing) Σ kn md ->
  nth_error md.(ind_bodies) i = Some body ->
  nth_error body.(ind_ctors) k = Some cd ->
  comparison_positive_constructor (convSpec0 typing) Σ kn md i [] (cstr_type cd).
Proof. apply comparison_positivity_constructor. Qed.

Section OrdinaryBoundary.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}.
Local Instance selected_ordinary_positivity : PositivityCriterion :=
  nested_positivity_criterion.
Example ordinary_typing_boundary (Σ : global_env_ext) (wellformed : wf Σ) Γ t A :
  Σ ⨾ Γ ⊢ t : A -> ∑ s, Σ ⨾ Γ ⊢ A : tSort s.
Proof. apply (annotated_typing_boundary (wfΣ := wellformed)). Qed.
End OrdinaryBoundary.

(** Lookup conversion weakening must remain independent of positivity: the
    production stability instance itself uses this theorem. *)
Example lookup_conversion_without_positivity
    {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
    (Σ : global_env_ext) Γ  t u A
    (converted : Σ ⨾ Γ ⊢ t ≡ u : A) Σ'
    (agreement : PCUICWeakeningEnv.lookup_agree Σ.1 Σ') :
    (Σ', Σ.2) ⨾ Γ ⊢ t ≡ u : A :=
  @weakening_env_convSpec0_lookup cf gc gcc Σ Γ  t u A converted Σ' agreement.
