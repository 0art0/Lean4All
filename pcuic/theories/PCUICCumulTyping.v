(* Distributed under the terms of the MIT license. *)
(** Both endpoints of declarative conversion have its comparison type. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC Require Export PCUICCumulTypingCore.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormal PCUICNormalCumulTyping.

Theorem cumulSpec0_typing {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ)
    (norm : DeepNormalizationIn Σ) Γ pb t u A :
  cumulSpec0 typing Σ Γ pb t u A -> (Σ ;;; Γ |- t : A) × (Σ ;;; Γ |- u : A).
Proof. exact (@deep_cumulSpec0_typing cf Σ wfΣ norm Γ pb t u A). Qed.

Lemma Conversion_implies_typing {cf : checker_flags} (Σ : global_env_ext) Γ t u A :
  wf Σ -> DeepNormalizationIn Σ ->
  Σ ;;; Γ |- t =s u : A ->
  (Σ ;;; Γ |- t : A) * (Σ ;;; Γ |- u : A).
Proof. intros wfΣ norm h. exact (cumulSpec0_typing Σ wfΣ norm _ _ _ _ _ h). Qed.

Lemma Cumulativity_implies_typing {cf : checker_flags} (Σ : global_env_ext) Γ t u A :
  wf Σ -> DeepNormalizationIn Σ ->
  Σ ;;; Γ |- t <=s u : A ->
  (Σ ;;; Γ |- t : A) * (Σ ;;; Γ |- u : A).
Proof. intros wfΣ norm h. exact (cumulSpec0_typing Σ wfΣ norm _ _ _ _ _ h). Qed.
