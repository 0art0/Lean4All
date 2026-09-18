(* Distributed under the terms of the MIT license. *)
(** Public access to the explicit conversion endpoint-typing obligation. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC Require Export PCUICCumulTypingCore.

Theorem cumulSpec0_typing {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ)
    (boundary : CumulTypingStatement Σ) Γ pb t u A :
  cumulSpec0 typing Σ Γ pb t u A -> (Σ ;;; Γ |- t : A) × (Σ ;;; Γ |- u : A).
Proof. exact (boundary Γ pb t u A). Qed.

Lemma Conversion_implies_typing {cf : checker_flags} (Σ : global_env_ext) Γ t u A :
  wf Σ -> CumulTypingStatement Σ ->
  Σ ;;; Γ |- t =s u : A ->
  (Σ ;;; Γ |- t : A) * (Σ ;;; Γ |- u : A).
Proof. intros wfΣ boundary h. exact (cumulSpec0_typing Σ wfΣ boundary _ _ _ _ _ h). Qed.

Lemma Cumulativity_implies_typing {cf : checker_flags} (Σ : global_env_ext) Γ t u A :
  wf Σ -> CumulTypingStatement Σ ->
  Σ ;;; Γ |- t <=s u : A ->
  (Σ ;;; Γ |- t : A) * (Σ ;;; Γ |- u : A).
Proof. intros wfΣ boundary h. exact (cumulSpec0_typing Σ wfΣ boundary _ _ _ _ _ h). Qed.
