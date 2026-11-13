(* Distributed under the terms of the MIT license. *)
(** Typed contracts for structural speculation through lambda bodies and
    matching constant applications. The leaf comparator is independent. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedTypingBoundary PCUICConversionBoundary PCUICWeakeningEnvTyp
  PCUICAlphaAdmissible PCUICAnnotatedCumulTyping PCUICConversionChain.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalSound PCUICNormalComparisonInduction.
From MetaRocq.PCUIC Require PCUICAnnotatedTypingUnique PCUICChainCollapse.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionStructuralArguments
  TemplateConversionLazyDeltaBackend TemplateConversionLazyDeltaCorrectness
  TemplateConversionLazyDeltaSoundness TemplateConversionLazyDeltaCompleteness
  TemplateConversionSimulations TemplateConversionVerdicts.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion
  UntypedConversionGraph UntypedConversionSoundness UntypedConversionStepSoundness
  UntypedSource.
From Partial Require Import Util Partial.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section StructuralArguments.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations}.
Local Abbreviation universes := (template_universes Σ).
Context (reference : Ast.Env.context -> Ast.term -> Ast.term -> partial (option bool))
  (reference_sound : forall Γ t u, reference Γ t u ↦ Some true ->
    comparison_sound (Σ := Σ) Γ t u (Some true)).
Local Definition accepted Γ t u := comparison_sound (Σ := Σ) Γ t u (Some true).
Local Definition spine_accepted Γ xs ys := Forall2 (accepted Γ) xs ys.

Lemma structural_comparison_lazy Γ t u :
  accepted Γ t u -> lazy_delta_comparison_sound (Σ := Σ) Γ t u.
Proof.
  intros sound Δ a b context_eq left_eq right_eq A B left right related.
  exact (untyped_convertible_conversion wfΣ hInj hHeads hNorm hComparison
    (sound eq_refl Δ a b context_eq left_eq right_eq) left right related).
Qed.

Lemma structural_lambda_sound Γ na A b nb A' b' :
  accepted (Ast.Env.vass na A :: Γ) b b' ->
  accepted Γ (Ast.tLambda na A b) (Ast.tLambda nb A' b').
Proof.
  intro body.
  eapply lambda_head_sound with (declarations := declarations); [exact wfΣ|exact hInj|exact hHeads|exact hNorm|
    exact hComparison|reflexivity|].
  cbn [Untyped.head_step Untyped.conv returns_under].
  eapply under_call with (value := Some true); [exact body|constructor].
Qed.

Lemma structural_application_sound Γ f g x xs y ys current :
  TemplateLazyDeltaBackend.same_constant universes f g = true ->
  TemplateLazyDeltaBackend.head_state declarations Γ f g ↦ Some current ->
  spine_accepted current (x :: xs) (y :: ys) ->
  accepted Γ (Ast.tApp f (x :: xs)) (Ast.tApp g (y :: ys)).
Proof.
  intros same headed pairs.
  apply lazy_delta_head_state in headed. subst current.
  assert (pairs' : Forall2 (lazy_delta_comparison_sound (Σ := Σ) Γ)
    (x :: xs) (y :: ys)).
  { eapply Forall2_impl; [exact pairs|].
    exact (structural_comparison_lazy Γ). }
  pose proof (neutral := lazy_delta_application_congruence wfΣ hInj hHeads hNorm hComparison
    _ _ _ _ _ same pairs').
  intros _ Δ t u context_eq left_eq right_eq.
  exact (neutral_convertible_sound wfΣ hInj hHeads hNorm hComparison
    neutral eq_refl Δ t u context_eq left_eq right_eq).
Qed.

Theorem structural_arguments_sound Γ t u :
  TemplateStructuralArguments.run declarations universes reference Γ t u ↦ Some true ->
  accepted Γ t u.
Proof.
  eapply TemplateStructuralArguments.compare_sound with
    (accepted := accepted) (spine_accepted := spine_accepted).
  - exact reference_sound.
  - exact structural_lambda_sound.
  - constructor.
  - intros. now constructor.
  - exact structural_application_sound.
Qed.

Lemma structural_comparable_product_base Γ na sa sb C B X Y s x y
 (product : typing Σ Γ (tProd na sa sb C B) (tSort s))
 (atProduct : typing Σ Γ x (tProd na sa sb C B)) (left : typing Σ Γ x X)
 (right : typing Σ Γ y Y) (comparable : lazy_delta_base_types Σ Γ X Y) :
 typing Σ Γ y (tProd na sa sb C B).
Proof.
 destruct comparable as [ch|(s0 & s0' & [-> ->])].
 - pose proof (toP := PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ left atProduct).
   exact (PCUICChainCollapse.chain_retype wfΣ
     (PCUICConversionChain.chain_trans (PCUICConversionChain.chain_sym ch) toP) right).
 - exfalso.
   pose proof (toP := PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ left atProduct).
   destruct (annotated_typing_boundary (wfΣ := wfΣ) left) as [ss sortS].
   pose proof (la := PCUICChainCollapse.chain_lagree wfΣ hNorm hInj sortS
     ltac:(apply TypingCertificates.dn_whnf_sort)
     ltac:(apply TypingCertificates.dn_whnf_prod) toP).
   inversion la; cbn in *; discriminate.
Qed.

Lemma structural_lambda_domain Γ na A b nb A' b' :
  lazy_delta_domain (Σ := Σ) (related := lazy_delta_base_types Σ)
    Γ (Ast.tLambda na A b) (Ast.tLambda nb A' b') ->
  lazy_delta_domain (Σ := Σ) (related := lazy_delta_base_types Σ)
    (Ast.Env.vass na A :: Γ) b b'.
Proof.
  intros [[Δ t u X Y s r context_eq left_eq right_eq left right sl sr related]].
  subst Γ.
  destruct (lambda_source wfΣ hInj hNorm _ _ _ _ _ _ left (eq_sym left_eq))
    as (sa & C & na1 & s1 & s2 & C1 & B1 & domain_eq & local & domains & at_product).
  subst A.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) at_product) as [sp product].
  pose proof (right_product := structural_comparable_product_base
    Δ na1 s1 s2 C1 B1 X Y sp _ _ product at_product left right related).
  pose proof (eta_left := eta_body_conversion wfΣ hInj hNorm
    Δ na1 s1 s2 C1 B1 sp t product at_product).
  pose proof (eta_right := eta_body_conversion wfΣ hInj hNorm
    Δ na1 s1 s2 C1 B1 sp u product right_product).
  pose proof (left_body := normal_swap_typing wfΣ (Θ := []) local domains
    (conv_typing wfΣ _ _ _ _ eta_left).2).
  pose proof (right_body := normal_swap_typing wfΣ (Θ := []) local domains
    (conv_typing wfΣ _ _ _ _ eta_right).2).
  destruct (inversion_tProd product) as [_ codomain].
  pose proof (codomain' := normal_swap_typing wfΣ (Θ := []) local domains codomain).
  assert (left_eq' : trans (eta_body na1 s1 s2 C1 B1 t) = b).
  { rewrite (eta_body_trans wfΣ hInj hNorm Δ _ na1 s1 s2 C1 B1 t left), <- left_eq.
    reflexivity. }
  assert (right_eq' : trans (eta_body na1 s1 s2 C1 B1 u) = b').
  { rewrite (eta_body_trans wfΣ hInj hNorm Δ _ na1 s1 s2 C1 B1 u right), <- right_eq.
    reflexivity. }
  apply sq. refine {| pair_context := Δ ,, vass na sa C;
    pair_left := eta_body na1 s1 s2 C1 B1 t;
    pair_right := eta_body na1 s1 s2 C1 B1 u;
    pair_left_type := B1; pair_right_type := B1;
    pair_left_sort := s2; pair_right_sort := s2;
    pair_context_eq := eq_refl; pair_left_eq := eq_sym left_eq';
    pair_right_eq := eq_sym right_eq'; pair_left_typed := left_body;
    pair_right_typed := right_body; pair_left_sorted := codomain';
    pair_right_sorted := codomain'; pair_types := inl (PCUICConversionChain.chain_nil _ _ _) |}.
Qed.

Context (reference_defined : forall Γ t u A B s r,
  typing Σ Γ t A -> typing Σ Γ u B ->
  typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort r) ->
  lazy_delta_base_types Σ Γ A B ->
  exists answer : bool, reference (trans_local Γ) (trans t) (trans u) ↦ Some answer).

Theorem structural_arguments_defined Γ t u A B s r
    (left : typing Σ Γ t A) (right : typing Σ Γ u B)
    (sortedL : typing Σ Γ A (tSort s)) (sortedR : typing Σ Γ B (tSort r))
    (related : lazy_delta_base_types Σ Γ A B) :
  exists answer : bool,
    TemplateStructuralArguments.run declarations universes reference
      (trans_local Γ) (trans t) (trans u) ↦ Some answer.
Proof.
  unfold TemplateStructuralArguments.run.
  eapply TemplateStructuralArguments.compare_defined with
    (accepted := accepted) (spine_accepted := spine_accepted)
    (domain := lazy_delta_domain (Σ := Σ) (related := lazy_delta_base_types Σ))
    (spine_domain := lazy_delta_spine_domain (Σ := Σ)).
  - exact reference_sound.
  - exact structural_lambda_sound.
  - constructor.
  - intros. now constructor.
  - exact structural_application_sound.
  - intros Δ a b [[Ξ x y X Y s' r' context_eq left_eq right_eq hx hy sx sy related']].
    subst Δ a b. exact (reference_defined _ _ _ _ _ _ _ hx hy sx sy related').
  - exact structural_lambda_domain.
  - intros Δ f g x xs y ys ready same.
    pose proof (spine := lazy_delta_initial_spine wfΣ hInj hHeads hNorm hComparison
      (related := lazy_delta_base_types Σ) _ _ _ _ _ _ _ ready same).
    unfold TemplateLazyDeltaBackend.head_state.
    destruct (TemplateLazyDeltaBackend.head_relevance declarations f) as [[|]|].
    all: eexists; split.
    all: first [apply hasdef_ret | intros current equal; try discriminate;
      injection equal as <-; exact spine].
  - intros Δ a xs b ys ready.
    destruct (lazy_delta_arguments_ready wfΣ hInj hNorm
      (related := lazy_delta_base_types Σ) (related_base := fun _ _ _ x => x)
      _ _ _ _ _ ready)
      as [prepared [computed suitable]].
    apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in computed.
    subst prepared. destruct (suitable Δ Δ eq_refl) as [child tail].
    split; [exact child|]. intro accepted_pair. apply tail.
    now apply structural_comparison_lazy.
  - apply sq. refine {| pair_context := Γ; pair_left := t; pair_right := u;
      pair_left_type := A; pair_right_type := B;
      pair_left_sort := s; pair_right_sort := r;
      pair_context_eq := eq_refl; pair_left_eq := eq_refl; pair_right_eq := eq_refl;
      pair_left_typed := left; pair_right_typed := right;
      pair_left_sorted := sortedL; pair_right_sorted := sortedR;
      pair_types := related |}.
Qed.
End StructuralArguments.
