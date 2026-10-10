(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
(** * Evaluator termination from certified normalization

    Structural translation of certified derivations supplies the computational
    certificates used to bound the syntax evaluator's recursive fuel. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGlobalEnv PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICNormalCertificate PCUICNormalInjectivity.
From MetaRocq.PCUIC.Conversion Require Import PCUICComputationalNormalCertification.
From MetaRocq.SafeChecker Require Import PCUICNormalization PCUICNormalizationFuel
  PCUICNormalizationTypedValidity PCUICCertifiedHeadComputation.
From MetaRocq.SafeChecker Require Import PCUICCertifiedNormalComputation PCUICSafeConversion
  PCUICPartialNormalization.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Import ComputationalCertification.

(** Proof erasure has no head-reduction premise. Every other certified
    normal derivation explicitly provides a reduction to a weak-head form. *)
Lemma certified_normal_nonproof_head {cf : checker_flags} {Σ Γ t n A nA s}
    (cert : C.deep_normal Σ Γ t n A nA s) :
  Sort.is_sprop s = false ->
  {u : term & C.whred Σ Γ t u * C.whnf Σ Γ u}.
Proof.
  intro relevant. unfold C.deep_normal in cert. depelim cert.
  - match goal with H : C.certified_derivation Σ (C.nj_red_term _ _ _ _ _) |- _ => depelim H end.
    eexists. split; eassumption.
  - discriminate relevant.
Defined.

Section CertifiedFuel.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hNorm : C.DeepNormalizationIn Σ) (hInj : Property1 Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

Local Definition type_bridge : CertifiedTypeComputation Σ :=
  certified_type_computation wfΣ hNorm hInj hComparison.

Theorem certified_whnf_typed_fuel Γ t A (cert : C.whnf Σ Γ t) :
  typing Σ Γ t A -> query_fuel_bound wfΣ guards (task_head Γ t).
Proof.
  intro typed.
  exact (computational_whnf_typed_fuel wfΣ hInj guards _ _ _
    (certified_whnf_computation wfΣ hNorm hInj type_bridge _ _ _ cert typed) typed).
Defined.

Theorem certified_head_reduction_typed_fuel Γ t u A
    (red : C.whred Σ Γ t u) (normal : C.whnf Σ Γ u) :
  typing Σ Γ t A -> query_fuel_bound wfΣ guards (task_head Γ t).
Proof.
  intro typed.
  pose proof (certified_whred_computation wfΣ hNorm hInj type_bridge _ _ _ _ red typed) as computation.
  pose proof (computation_red_sound wfΣ hInj computation typed).1 as endpointTyped.
  exact (computational_head_reduction_typed_fuel wfΣ hInj guards _ _ _ _ computation
    (certified_whnf_computation wfΣ hNorm hInj type_bridge _ _ _ normal endpointTyped) typed).
Defined.

(** Certified normalization bounds
    every head query used to normalize a term whose type is not in SProp. *)
Theorem certified_nonproof_head_termination Γ t A s :
  typing Σ Γ t A -> typing Σ Γ A (tSort s) -> Sort.is_sprop s = false ->
  query_fuel_bound wfΣ guards (task_head Γ t).
Proof.
  intros typed sorted relevant.
  destruct (@C.deep_type_normalization_in cf Σ hNorm Γ t A s typed sorted)
    as [nA [n cert]].
  destruct (certified_normal_nonproof_head cert relevant) as [u [red normal]].
  exact (certified_head_reduction_typed_fuel _ _ _ _ red normal typed).
Defined.
End CertifiedFuel.

(** Certified normalization supplies fuel bounds; the evaluator computes the forms. *)
Theorem normalization_termination_from_deep_normalization
    {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
    (hNorm : C.DeepNormalizationIn Σ) (hInj : Property1 Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
    (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}) : normalization_termination (sq wfΣ) guards.
Proof.
  intros Γ t A s typed sorted.
  destruct (@C.deep_type_normalization_in cf Σ hNorm Γ t A s typed sorted)
    as [nA [n cert]].
  exact (computational_normal_typed_fuel wfΣ hInj guards _ _ _ _ _ _
    (certified_normal_computation wfΣ hNorm hInj hComparison _ _ _ _ _ _ cert)
    typed sorted).
Defined.

(** The normalization function the elaborator runs.  It does NOT take its
    fuel from the assumption: [normalization_from_termination] would destruct
    the termination certificate to obtain a number and then compute with it,
    so the running code would depend on an assumption extraction cannot erase.
    [PCUICPartialNormalization] searches for a fuel instead, and the
    assumption is used only to prove that the search is DEFINED, which is a
    mere proposition.  So the certified normalization assumption is still what
    justifies totality, and nothing computational passes through it. *)
Definition normalization_from_deep_normalization
    {cf : checker_flags} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
    (hNorm : ∥ C.DeepNormalizationIn Σ ∥) (hInj : ∥ Property1 Σ ∥)
    (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥)
    (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}) :
    annotation_normalization_function (Σ := Σ).
Proof.
  refine (annotation_normalization_function_of_defined wfΣ guards _ _).
  - intros Γ t A s ht hA.
    destruct wfΣ as [w]. destruct hNorm as [n]. destruct hInj as [i]. destruct hComparison as [a].
    exact (defined_of_termination (sq w) guards
      (normalization_termination_from_deep_normalization w n i a guards)
      Γ t A s ht hA).
  - intros Γ A typed.
    destruct wfΣ as [w]. destruct hNorm as [n]. destruct hInj as [i]. destruct hComparison as [a].
    destruct typed as [[s sorted]].
    pose proof (sortsorted := type_Sort Σ Γ s (typing_wf_local sorted) (typing_wf_sort w sorted)).
    destruct (certified_nonproof_head_termination w n i a guards Γ A (tSort s)
      (Sort.super s) sorted sortsorted ltac:(destruct s; reflexivity)) as [fuel [result success]].
    exact (normalize_search_defined (sq w) guards (task_head Γ A) fuel result success).
Defined.
