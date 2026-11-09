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
  pose proof (neutral := lazy_delta_application_congruence wfΣ hInj hNorm
    _ _ _ _ _ same pairs').
  intros _ Δ t u context_eq left_eq right_eq A B left right related.
  exact (heterogeneous_join wfΣ
    (neutral eq_refl Δ t u context_eq left_eq right_eq)).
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

Lemma structural_lambda_domain Γ na A b nb A' b' :
  lazy_delta_domain (Σ := Σ) Γ (Ast.tLambda na A b) (Ast.tLambda nb A' b') ->
  lazy_delta_domain (Σ := Σ) (Ast.Env.vass na A :: Γ) b b'.
Proof.
  intros [[Δ t u X Y s r context_eq left_eq right_eq left right sl sr related]].
  subst Γ.
  destruct (trans_lambda_inv wfΣ hInj hNorm _ _ _ _ _ _ left (eq_sym left_eq))
    as (sa & sb & C & D & body & [-> [domain_eq body_eq]]).
  subst A b.
  destruct (inversion_tLambda (wfΣ := wfΣ) left) as [domain [codomain body_typed]].
  pose proof (at_product := type_Lambda Σ Δ na C body D sa sb domain codomain body_typed).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) at_product) as [sp product].
  pose proof (right_product := comparable_product wfΣ hInj hNorm
    Δ na sa sb C D X Y sp _ _ product at_product left right related).
  pose proof (eta_right := eta_body_conversion wfΣ hInj hNorm
    Δ na sa sb C D sp u product right_product).
  pose proof (right_body := (conv_typing wfΣ _ _ _ _ eta_right).2).
  assert (right_eq' : trans (eta_body na sa sb C D u) = b').
  { rewrite (eta_body_trans wfΣ hInj hNorm Δ _ na sa sb C D u right), <- right_eq.
    reflexivity. }
  apply sq. refine {| pair_context := Δ ,, vass na sa C;
    pair_left := body; pair_right := eta_body na sa sb C D u;
    pair_left_type := D; pair_right_type := D;
    pair_left_sort := sb; pair_right_sort := sb;
    pair_context_eq := eq_refl; pair_left_eq := eq_refl;
    pair_right_eq := eq_sym right_eq'; pair_left_typed := body_typed;
    pair_right_typed := right_body; pair_left_sorted := codomain;
    pair_right_sorted := codomain; pair_types := inl (PCUICConversionChain.chain_nil _ _ _) |}.
Qed.

Context (reference_defined : forall Γ t u A B s r,
  typing Σ Γ t A -> typing Σ Γ u B ->
  typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort r) ->
  comparable_types (Σ := Σ) Γ A B ->
  exists answer : bool, reference (trans_local Γ) (trans t) (trans u) ↦ Some answer).

Theorem structural_arguments_defined Γ t u A B s r
    (left : typing Σ Γ t A) (right : typing Σ Γ u B)
    (sortedL : typing Σ Γ A (tSort s)) (sortedR : typing Σ Γ B (tSort r))
    (related : comparable_types (Σ := Σ) Γ A B) :
  exists answer : bool,
    TemplateStructuralArguments.run declarations universes reference
      (trans_local Γ) (trans t) (trans u) ↦ Some answer.
Proof.
  unfold TemplateStructuralArguments.run.
  eapply TemplateStructuralArguments.compare_defined with
    (accepted := accepted) (spine_accepted := spine_accepted)
    (domain := lazy_delta_domain (Σ := Σ))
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
    pose proof (spine := lazy_delta_initial_spine wfΣ hInj hNorm
      _ _ _ _ _ _ _ ready same).
    unfold TemplateLazyDeltaBackend.head_state.
    destruct (TemplateLazyDeltaBackend.head_relevance declarations f) as [[|]|].
    all: eexists; split.
    all: first [apply hasdef_ret | intros current equal; try discriminate;
      injection equal as <-; exact spine].
  - intros Δ a xs b ys ready.
    destruct (lazy_delta_arguments_ready wfΣ hInj hNorm _ _ _ _ _ ready)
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
