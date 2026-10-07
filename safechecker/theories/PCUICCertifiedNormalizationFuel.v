(* Distributed under the terms of the MIT license. *)
(** * Conditional evaluator termination from certified normalization

    [normalization_termination_from_certified_type_computation] requires the
    explicit [CertifiedTypeComputationAtIndex] hypothesis. The associated
    normalization function runs the syntax evaluator with the proved fuel
    bound. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGlobalEnv.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICNormalCertificate PCUICNormalInjectivity.
From MetaRocq.PCUIC.Conversion Require Import PCUICComputationalNormalCertification.
From MetaRocq.SafeChecker Require Import PCUICNormalization PCUICNormalizationFuel
  PCUICNormalizationTypedValidity PCUICCertifiedHeadComputation.
From MetaRocq.SafeChecker Require Import PCUICCertifiedNormalComputation PCUICSafeConversion.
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
  (hNorm : C.DeepNormalizationIn Σ) (hInj : Property1 Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
  (type_bridge : CertifiedTypeComputation Σ).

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

(** Once the deep-type bridge is available, certified normalization bounds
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

(** The full evaluator termination proof reduces to translating certified
    types at their recorded sort. The forms are computed by the evaluator. *)
Theorem normalization_termination_from_certified_type_computation
    {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
    (hNorm : C.DeepNormalizationIn Σ) (hInj : Property1 Σ) (hApp : Property2App Σ)
    (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
    (types : CertifiedTypeComputationAtIndex Σ) : normalization_termination wfΣ guards.
Proof.
  intros Γ t A s typed sorted.
  destruct (@C.deep_type_normalization_in cf Σ hNorm Γ t A s typed sorted)
    as [nA [n cert]].
  exact (computational_normal_typed_fuel wfΣ hInj guards _ _ _ _ _ _
    (certified_normal_computation wfΣ hNorm hInj hApp
      (certified_type_computation_reindexing wfΣ hNorm hInj types) _ _ _ _ _ _ cert)
    typed sorted).
Defined.

Definition normalization_from_certified_type_computation
    {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
    (hNorm : C.DeepNormalizationIn Σ) (hInj : Property1 Σ) (hApp : Property2App Σ)
    (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
    (types : CertifiedTypeComputationAtIndex Σ) : normalization_function (Σ := Σ) :=
  normalization_from_termination wfΣ guards
    (normalization_termination_from_certified_type_computation wfΣ hNorm hInj hApp guards types).
