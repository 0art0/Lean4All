(* Distributed under the terms of the MIT license. *)
(** * Type computation required by the certified normalization bridge

    [CertifiedTypeComputationAtIndex] states the remaining obligation: every
    certified type form must also have a computational derivation, at the
    same sort and with the same form. It is an explicit hypothesis of the
    conditional evaluator termination theorem.

    [DeepNormalizationIn] supplies certified forms. Additional inferred-type
    caches required by the computational rules are not premises of the
    original certificate. Their computational existence remains to be proved.
    The theorem below handles sort reindexing. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGlobalEnv
  PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalFormEquality.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComplete.
From MetaRocq.SafeChecker Require Import PCUICNormalizationCompleteness.
Set Default Goal Selector "!".

(** Translation at the sort recorded by the certified derivation. *)
Definition CertifiedTypeComputationAtIndex {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ A n s, TypingCertificates.deep_type Σ Γ A n s -> deep_type Σ Γ A n s.

(** Translation at any sort at which the source type is well typed. *)
Definition CertifiedTypeComputation {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ A n s requested,
    TypingCertificates.deep_type Σ Γ A n s -> typing Σ Γ A (tSort requested) ->
    deep_type Σ Γ A n requested.

(** Sort coherence handles reindexing separately from computational
    normalization at the sort already recorded in the certificate. *)
Lemma certified_type_computation_reindexing
    {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
    (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hInj : Property1 Σ) :
  CertifiedTypeComputationAtIndex Σ -> CertifiedTypeComputation Σ.
Proof.
  intros bridge Γ A n s requested cert sorted.
  apply (computational_type_at_sort Γ A n s (bridge Γ A n s cert) requested).
  - exact (typing_wf_sort wfΣ sorted).
  - apply normal_sort_eqb_spec.
    exact (PCUICNormalComplete.sort_of_type_unique wfΣ hNorm hInj
      (TypingCertificates.deep_type_has_type Σ _ _ _ _ cert) sorted).
Defined.
