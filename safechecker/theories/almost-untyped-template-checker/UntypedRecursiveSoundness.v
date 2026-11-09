From MetaRocq.SafeChecker Require Import TemplateConversionTwoContexts.
(* Distributed under the terms of the MIT license. *)
(** Soundness of the public almost-untyped lazy-delta comparator. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.UntypedSafeChecker Require Import UntypedSource.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Reflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAlphaAdmissible
  PCUICAnnotatedSpine PCUICAnnotatedTypingBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalSound.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionSimulations TemplateConversionVerdicts TemplateConversionAgreements TemplateConversionSplitNeutrals TemplateCheckCompleteness PCUICConversionCongruence.
From MetaRocq.Utils Require Import PartialFixpoint.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph
  UntypedConversionSoundness UntypedRecordSoundness UntypedCaseSoundness UntypedFixSoundness.
From MetaRocq.PCUIC Require PCUICWfUniverses.
From MetaRocq.PCUIC Require Import PCUICGlobalEnv PCUICEquality PCUICConversionBoundary PCUICCtxInst.
From MetaRocq.PCUIC.Typing Require Import PCUICSubstCongr.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From Partial Require Import Util Partial PFix.
From Equations.Prop Require Import DepElim.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC Require PCUICAnnotatedTypingUnique PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComparisonInduction PCUICChainCollapse.
From MetaRocq.SafeChecker Require PCUICSafeConversionElChains TemplateCheckCompleteness.
Import TemplateConversionSimulations.TemplateConversionSpine
  TemplateConversionSimulations.TemplateConversionSyntactic
  TemplateConversionVerdicts.TemplateConversionErasureCoherence.
Set Default Goal Selector "!".

From MetaRocq.SafeChecker Require Import TemplateConversionLazyDeltaSoundness TemplateConversionLazyDelta TemplateConversionLazyDeltaCorrectness TemplateConversionLazyDeltaBackend.
From MetaRocq.UntypedSafeChecker Require Import UntypedNeutralSoundness UntypedLocalSoundness.
Import TemplateLazyDeltaCorrectness.
Local Open Scope type_scope.

From MetaRocq.SafeChecker Require Import TemplateConversionDeltaHeightCorrectness TemplateConversionDeltaHeights.
From MetaRocq.UntypedSafeChecker Require Import UntypedLazyDeltaSoundness UntypedConversionGraph UntypedConversionSoundness UntypedConversionStepSoundness UntypedCaseAssembly.
From MetaRocq.SafeChecker Require Import TemplateConversionLazyHeadSoundness.
From MetaRocq.UntypedSafeChecker Require Import UntypedRelevance.
From MetaRocq.UntypedSafeChecker Require Import UntypedStructuralArguments.
Section RecursiveSoundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations}
   .
Local Abbreviation universes := (template_universes Σ).
Context `{backend : template_split_backend declarations universes}.
Context (translated : untyped_source_contract Σ declarations backend).


Local Definition reference_steps : untyped_soundness_obligations (Σ := Σ) (declarations := declarations) :=
  untyped_obligations wfΣ hInj hHeads hNorm hComparison translated
    (untyped_local_sound translated)
    (untyped_case_sound wfΣ hInj hHeads hNorm hComparison translated).
Lemma recursive_argument_sound Γ' t' u' :
 untyped_frontend_conversion declarations universes Γ' t' u' ↦ Some true ->
 lazy_delta_comparison_sound (Σ:=Σ) Γ' t' u'.
Proof.
 intros computed Γ t u -> -> -> A B left right related.
 exact (untyped_convertible_conversion wfΣ hInj hHeads hNorm hComparison
  (untyped_frontend_checker_sound wfΣ hInj hHeads hNorm hComparison translated Γ t u computed)
  left right related).
Qed.
Lemma recursive_operand_relevant Γ t A (typed:typing Σ Γ t A) :
 Untyped.template_relevance declarations (trans_local Γ) (trans t)=Some Relevant ->
 is_relevant typing Σ Γ A.
Proof.
 intro relevance. destruct (annotated_typing_boundary typed) as [s sorted].
 rewrite (relevance_typed_view wfΣ hInj hNorm (source_environment Σ declarations backend translated)
  Γ t A typed s sorted) in relevance.
 exists s. split;[exact sorted|]. constructor. now injection relevance.
Qed.
Section ArgumentOracle.
Context (argument_compare : Ast.Env.context -> Ast.term -> Ast.term -> partial (option bool))
 (argument_sound : forall Γ t u, argument_compare Γ t u ↦ Some true ->
   lazy_delta_comparison_sound (Σ:=Σ) Γ t u).

Lemma recursive_probe_with_sound Γ' t' u' :
  UntypedRecursive.probe_with declarations universes argument_compare Γ' t' u' ↦ Some true ->
  comparison_sound (Σ := Σ) Γ' t' u' (Some true).
Proof.
 unfold UntypedRecursive.probe_with.
 destruct (Untyped.template_relevance declarations Γ' t') as [[|]|] eqn:relevanceL;
 destruct (Untyped.template_relevance declarations Γ' u') as [[|]|] eqn:relevanceR;
 try (intro computed; discriminate (hasdef_ret_inv _ _ computed)).
 intros computed _ Γ t u -> -> -> A B left right related.
 exact (TemplateLazyHeadSource.run_sound wfΣ hInj hHeads hNorm hComparison translated
  argument_compare argument_sound Γ t u A B left right
  (recursive_operand_relevant Γ t A left relevanceL)
  (recursive_operand_relevant Γ u B right relevanceR) related computed).
Qed.
Lemma recursive_step_with_sound q result :
  returns_under declarations universes (sound_request (Σ := Σ) (declarations := declarations))
    (UntypedRecursive.step_with declarations universes argument_compare q) result ->
  sound_request (Σ := Σ) (declarations := declarations) q result.
Proof.
  intro execution. destruct q as [q|q|Γ t u|Γ t u];
    cbn [UntypedRecursive.step_with] in execution.
  all: try solve [exact (untyped_step_sound reference_steps _ _ execution)].
  unfold returns_under in execution. depelim execution.
  change (semantic_returns (sound_request (Σ := Σ) (declarations := declarations))
    (match value (UntypedRecursive.probe_with declarations universes argument_compare Γ t u) h with
     | Some true => o_ret (Some true)
     | _ => Untyped.step declarations universes (untyped_conv Γ t u)
     end) result) in execution.
  destruct (value (UntypedRecursive.probe_with declarations universes argument_compare Γ t u) h) as [[|]|] eqn:computed.
  - depelim execution.
    apply recursive_probe_with_sound. split; [exact h|].
    intro h'. rewrite (unique_value _ h' h). exact computed.
  - exact (untyped_step_sound reference_steps (untyped_conv Γ t u) result execution).
  - exact (untyped_step_sound reference_steps (untyped_conv Γ t u) result execution).
Qed.
Theorem untyped_recursive_checker_sound_with Γ t u :
  untyped_recursive_conversion_with declarations universes argument_compare (trans_local Γ) (trans t) (trans u) ↦ Some true ->
  untyped_convertible (Σ := Σ) Γ t u.
Proof.
  unfold untyped_recursive_conversion_with, untyped_recursive_run_with.
  intros [defined computed].
  pose proof (execution := computational_pfix_graph (UntypedRecursive.step_with declarations universes argument_compare)
    (untyped_conv (trans_local Γ) (trans t) (trans u)) defined).
  rewrite (computed defined) in execution.
  pose proof (sound := untyped_machine_graph_ind _ _ recursive_step_with_sound _ _ execution).
  exact (sound eq_refl Γ t u eq_refl eq_refl eq_refl).
Qed.
End ArgumentOracle.

(** The previous public recursive machine is independently certified. *)
Theorem untyped_recursive_base_checker_sound Γ t u :
 untyped_recursive_base_conversion declarations universes (trans_local Γ) (trans t) (trans u) ↦ Some true ->
 untyped_convertible (Σ:=Σ) Γ t u.
Proof.
 exact (untyped_recursive_checker_sound_with
  (untyped_frontend_conversion declarations universes) recursive_argument_sound Γ t u).
Qed.
Lemma recursive_base_argument_sound Γ' t' u' :
 untyped_recursive_base_conversion declarations universes Γ' t' u' ↦ Some true ->
 lazy_delta_comparison_sound (Σ:=Σ) Γ' t' u'.
Proof.
 intros computed Γ t u -> -> -> A B left right related.
 exact (untyped_convertible_conversion wfΣ hInj hHeads hNorm hComparison
  (untyped_recursive_base_checker_sound Γ t u computed) left right related).
Qed.
Lemma recursive_structural_comparison_sound Γ' t' u' :
 untyped_structural_argument_conversion declarations universes Γ' t' u' ↦ Some true ->
 comparison_sound (Σ:=Σ) Γ' t' u' (Some true).
Proof.
 unfold untyped_structural_argument_conversion.
 eapply structural_arguments_sound; [exact wfΣ|exact hInj|exact hHeads|
  exact hNorm|exact hComparison|].
 intros Γraw tRaw uRaw computed _ Γ t u -> -> ->.
 exact (untyped_recursive_base_checker_sound Γ t u computed).
Qed.
Lemma recursive_structural_argument_sound Γ' t' u' :
 untyped_structural_argument_conversion declarations universes Γ' t' u' ↦ Some true ->
 lazy_delta_comparison_sound (Σ:=Σ) Γ' t' u'.
Proof.
 intros computed Γ t u context_eq left_eq right_eq A B left right related.
 exact (untyped_convertible_conversion wfΣ hInj hHeads hNorm hComparison
  (recursive_structural_comparison_sound _ _ _ computed eq_refl Γ t u
    context_eq left_eq right_eq) left right related).
Qed.
Lemma recursive_probe_sound Γ' t' u' :
 UntypedRecursive.probe declarations universes Γ' t' u' ↦ Some true ->
 comparison_sound (Σ:=Σ) Γ' t' u' (Some true).
Proof.
 exact (recursive_probe_with_sound
  (untyped_structural_argument_conversion declarations universes) recursive_structural_argument_sound Γ' t' u').
Qed.
Lemma recursive_step_sound q result :
 returns_under declarations universes (sound_request (Σ:=Σ) (declarations:=declarations))
  (UntypedRecursive.step declarations universes q) result ->
 sound_request (Σ:=Σ) (declarations:=declarations) q result.
Proof.
 exact (recursive_step_with_sound
  (untyped_structural_argument_conversion declarations universes) recursive_structural_argument_sound q result).
Qed.
Theorem untyped_recursive_checker_sound Γ t u :
 untyped_recursive_conversion declarations universes (trans_local Γ) (trans t) (trans u) ↦ Some true ->
 untyped_convertible (Σ:=Σ) Γ t u.
Proof.
 exact (untyped_recursive_checker_sound_with
  (untyped_structural_argument_conversion declarations universes) recursive_structural_argument_sound Γ t u).
Qed.
Theorem untyped_checker_sound Γ t u :
 untyped_conversion declarations universes (trans_local Γ) (trans t) (trans u) ↦ Some true ->
 untyped_convertible (Σ := Σ) Γ t u.
Proof.
 intro run. exact (untyped_recursive_checker_sound Γ t u run).
Qed.
End RecursiveSoundness.
