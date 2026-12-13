(* Distributed under the terms of the MIT license. *)
(** Guarded positive proposals inherit soundness and termination from the
    existing comparators. Only the final, unrestricted machine decides false. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICConversionChain.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion
  TemplateConversionRequestGuard TemplateConversionLazyDeltaCorrectness
  TemplateConversionLazyDeltaSoundness TemplateConversionTwoContexts
  TemplateConversionStructuralArguments.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion
  UntypedOpaqueConversion UntypedSource UntypedConversionSoundness
  UntypedLocalSoundness UntypedLazyDeltaCompleteness UntypedRecursiveCompleteness
  UntypedStructuralArguments.
From Partial Require Import Util Partial PFix.
Import TemplateLazyDeltaCorrectness.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma opaque_probe_replays declarations body Γ t u :
  opaque_positive_probe declarations body Γ t u ↦ Some true ->
  computational_pfix body (untyped_conv Γ t u) ↦ Some true.
Proof.
  unfold opaque_positive_probe. intro computed.
  destruct (hasdef_bind_inv _ _ _ computed) as [observed [prefix returned]].
  apply hasdef_ret_inv in returned.
  destruct observed as [[[]|]|]; try discriminate.
  now apply RequestGuard.run_replays in prefix.
Qed.

Lemma opaque_probe_ready declarations body Γ t u answer :
  computational_pfix body (untyped_conv Γ t u) ↦ Some answer ->
  exists result : bool, opaque_positive_probe declarations body Γ t u ↦ Some result.
Proof.
  intro computed.
  destruct (RequestGuard.run_progress body (opaque_request_allowed declarations)
    (untyped_conv Γ t u) (Some answer) computed) as [observed [prefix _]].
  unfold opaque_positive_probe.
  destruct observed as [[[]|]|].
  all: eexists; eapply hasdef_bind; [exact prefix|apply hasdef_ret].
Qed.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations}.
Local Abbreviation universes := (template_universes Σ).
Context `{backend : template_split_backend declarations universes}
  (translated : untyped_source_contract Σ declarations backend).

Local Definition oracle_ready
    (compare : Ast.Env.context -> Ast.term -> Ast.term -> partial (option bool)) :=
  forall Γ t u A B s r,
    typing Σ Γ t A -> typing Σ Γ u B ->
    typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort r) ->
    lazy_delta_base_types Σ Γ A B ->
    exists answer : bool, compare (trans_local Γ) (trans t) (trans u) ↦ Some answer.

Lemma opaque_reference_sound Γ t u :
  opaque_reference_probe declarations universes Γ t u ↦ Some true ->
  comparison_sound (Σ := Σ) Γ t u (Some true).
Proof.
  intro computed. apply opaque_probe_replays in computed.
  intros _ Δ a b context_eq left_eq right_eq. subst Γ t u.
  exact (untyped_reference_checker_sound wfΣ hInj hHeads hNorm hComparison
    translated Δ a b computed).
Qed.

Lemma opaque_reference_ready : oracle_ready (opaque_reference_probe declarations universes).
Proof.
  intros Γ t u A B s r left right sortedL sortedR related.
  destruct (untyped_lazy_delta_reference_defined wfΣ hInj hHeads hNorm hComparison
    translated Γ t u A B s r left right sortedL sortedR related) as [answer computed].
  exact (opaque_probe_ready declarations _ _ _ _ answer computed).
Qed.

Lemma opaque_frontend_sound Γ t u :
  opaque_frontend_probe declarations universes Γ t u ↦ Some true ->
  comparison_sound (Σ := Σ) Γ t u (Some true).
Proof.
  exact (structural_arguments_sound wfΣ hInj hHeads hNorm hComparison
    (opaque_reference_probe declarations universes) opaque_reference_sound Γ t u).
Qed.

Lemma opaque_frontend_lazy_sound Γ t u :
  opaque_frontend_probe declarations universes Γ t u ↦ Some true ->
  lazy_delta_comparison_sound (Σ := Σ) Γ t u.
Proof.
  intro computed. apply (structural_comparison_lazy wfΣ hInj hHeads hNorm hComparison).
  exact (opaque_frontend_sound Γ t u computed).
Qed.

Lemma opaque_frontend_ready : oracle_ready (opaque_frontend_probe declarations universes).
Proof.
  exact (structural_arguments_defined wfΣ hInj hHeads hNorm hComparison
    (opaque_reference_probe declarations universes) opaque_reference_sound opaque_reference_ready).
Qed.

Lemma opaque_base_sound Γ t u :
  opaque_base_probe declarations universes Γ t u ↦ Some true ->
  comparison_sound (Σ := Σ) Γ t u (Some true).
Proof.
  intro computed. apply opaque_probe_replays in computed.
  apply computational_pfix_graph_iff in computed.
  exact (recursive_request_sound_with wfΣ hInj hHeads hNorm hComparison translated
    (opaque_frontend_probe declarations universes) opaque_frontend_lazy_sound
    (untyped_conv Γ t u) (Some true) computed).
Qed.

Lemma opaque_base_ready : oracle_ready (opaque_base_probe declarations universes).
Proof.
  intros Γ t u A B s r left right sortedL sortedR related.
  destruct (recursive_defined_with wfΣ hInj hHeads hNorm hComparison translated
    (opaque_frontend_probe declarations universes) opaque_frontend_lazy_sound opaque_frontend_ready
    Γ t u A B s r left right sortedL sortedR related) as [answer computed].
  exact (opaque_probe_ready declarations _ _ _ _ answer computed).
Qed.

Lemma opaque_structural_sound Γ t u :
  opaque_structural_probe declarations universes Γ t u ↦ Some true ->
  comparison_sound (Σ := Σ) Γ t u (Some true).
Proof.
  exact (structural_arguments_sound wfΣ hInj hHeads hNorm hComparison
    (opaque_base_probe declarations universes) opaque_base_sound Γ t u).
Qed.

Lemma opaque_structural_lazy_sound Γ t u :
  opaque_structural_probe declarations universes Γ t u ↦ Some true ->
  lazy_delta_comparison_sound (Σ := Σ) Γ t u.
Proof.
  intro computed. apply (structural_comparison_lazy wfΣ hInj hHeads hNorm hComparison).
  exact (opaque_structural_sound Γ t u computed).
Qed.

Lemma opaque_structural_ready : oracle_ready (opaque_structural_probe declarations universes).
Proof.
  exact (structural_arguments_defined wfΣ hInj hHeads hNorm hComparison
    (opaque_base_probe declarations universes) opaque_base_sound opaque_base_ready).
Qed.

Lemma opaque_initial_sound Γ t u :
  opaque_initial_probe declarations universes Γ t u ↦ Some true ->
  comparison_sound (Σ := Σ) Γ t u (Some true).
Proof.
  intro computed. apply opaque_probe_replays in computed.
  apply computational_pfix_graph_iff in computed.
  exact (recursive_request_sound_with wfΣ hInj hHeads hNorm hComparison translated
    (opaque_structural_probe declarations universes) opaque_structural_lazy_sound
    (untyped_conv Γ t u) (Some true) computed).
Qed.

Lemma opaque_initial_ready : oracle_ready (opaque_initial_probe declarations universes).
Proof.
  intros Γ t u A B s r left right sortedL sortedR related.
  destruct (recursive_defined_with wfΣ hInj hHeads hNorm hComparison translated
    (opaque_structural_probe declarations universes) opaque_structural_lazy_sound opaque_structural_ready
    Γ t u A B s r left right sortedL sortedR related) as [answer computed].
  exact (opaque_probe_ready declarations _ _ _ _ answer computed).
Qed.

Lemma opaque_nested_at_sound n Γ t u :
  opaque_nested_at n declarations universes Γ t u ↦ Some true ->
  comparison_sound (Σ := Σ) Γ t u (Some true).
Proof.
  revert Γ t u. induction n as [|n IH]; [exact opaque_initial_sound|].
  intros Γ t u computed. cbn [opaque_nested_at] in computed.
  apply opaque_probe_replays in computed.
  apply computational_pfix_graph_iff in computed.
  pose (step := TemplateStructuralArguments.run declarations universes
    (opaque_nested_at n declarations universes)).
  assert (sound : forall ctx l r, step ctx l r ↦ Some true ->
    lazy_delta_comparison_sound (Σ := Σ) ctx l r).
  { intros ctx l r observed. apply (structural_comparison_lazy wfΣ hInj hHeads hNorm hComparison).
    exact (structural_arguments_sound wfΣ hInj hHeads hNorm hComparison
      (opaque_nested_at n declarations universes) IH ctx l r observed). }
  exact (recursive_request_sound_with wfΣ hInj hHeads hNorm hComparison translated
    step sound (untyped_conv Γ t u) (Some true) computed).
Qed.

Lemma opaque_nested_at_ready n : oracle_ready (opaque_nested_at n declarations universes).
Proof.
  induction n as [|n IH]; [exact opaque_initial_ready|].
  intros Γ t u A B s r left right sortedL sortedR related.
  pose (step := TemplateStructuralArguments.run declarations universes
    (opaque_nested_at n declarations universes)).
  assert (sound : forall ctx l r, step ctx l r ↦ Some true ->
    lazy_delta_comparison_sound (Σ := Σ) ctx l r).
  { intros ctx l rhs observed. apply (structural_comparison_lazy wfΣ hInj hHeads hNorm hComparison).
    exact (structural_arguments_sound wfΣ hInj hHeads hNorm hComparison
      (opaque_nested_at n declarations universes) (opaque_nested_at_sound n) ctx l rhs observed). }
  assert (ready : oracle_ready step). { exact ( structural_arguments_defined wfΣ hInj hHeads hNorm hComparison
    (opaque_nested_at n declarations universes) (opaque_nested_at_sound n) IH). }
  destruct (recursive_defined_with wfΣ hInj hHeads hNorm hComparison translated
    step sound ready Γ t u A B s r left right sortedL sortedR related) as [answer computed].
  exact (opaque_probe_ready declarations _ _ _ _ answer computed).
Qed.

Definition opaque_nested_sound := opaque_nested_at_sound 6.
Definition opaque_nested_ready := opaque_nested_at_ready 6.

Lemma opaque_argument_sound Γ t u :
  opaque_argument_probe declarations universes Γ t u ↦ Some true ->
  comparison_sound (Σ := Σ) Γ t u (Some true).
Proof.
  exact (structural_arguments_sound wfΣ hInj hHeads hNorm hComparison
    (opaque_nested_probe declarations universes) opaque_nested_sound Γ t u).
Qed.

Lemma opaque_argument_lazy_sound Γ t u :
  opaque_argument_probe declarations universes Γ t u ↦ Some true ->
  lazy_delta_comparison_sound (Σ := Σ) Γ t u.
Proof.
  intro computed. apply (structural_comparison_lazy wfΣ hInj hHeads hNorm hComparison).
  exact (opaque_argument_sound Γ t u computed).
Qed.

Lemma opaque_argument_ready : oracle_ready (opaque_argument_probe declarations universes).
Proof.
  exact (structural_arguments_defined wfΣ hInj hHeads hNorm hComparison
    (opaque_nested_probe declarations universes) opaque_nested_sound opaque_nested_ready).
Qed.

Theorem opaque_complete Γ t u A s
  (left : Σ ⨾ Γ ⊢ t : A) (right : Σ ⨾ Γ ⊢ u : A) (sorted : Σ ⨾ Γ ⊢ A : tSort s) :
  exists answer, opaque_conversion declarations universes
    (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
    (answer = true <-> ∥ Σ ⨾ Γ ⊢ t ≡ u : A ∥).
Proof.
  exact (untyped_complete_with wfΣ hInj hHeads hNorm hComparison translated
    (opaque_argument_probe declarations universes) opaque_argument_lazy_sound opaque_argument_ready
    Γ t u A s left right sorted).
Qed.

Theorem opaque_types_complete Γ t u s r
  (left : Σ ⨾ Γ ⊢ t : tSort s) (right : Σ ⨾ Γ ⊢ u : tSort r) :
  exists answer, opaque_conversion declarations universes
    (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
    (answer = true <-> ∥ Chain Σ Γ t u ∥).
Proof.
  exact (untyped_types_complete_with wfΣ hInj hHeads hNorm hComparison translated
    (opaque_argument_probe declarations universes) opaque_argument_lazy_sound opaque_argument_ready
    Γ t u s r left right).
Qed.
End Correctness.
