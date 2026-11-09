(* Distributed under the terms of the MIT license. *)
(** * Type computation for certified normalization

    The interfaces below express translation at the recorded sort and at any
    other sort supported by source typing. Structural certificate translation
    proves both in [PCUICCertifiedNormalComputation]. The lemmas here handle
    sort reindexing once a computational certificate exists. *)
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
Definition CertifiedTypeComputationAtIndex {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env_ext) : Type :=
  forall Γ A n s, TypingCertificates.deep_type Σ Γ A n s -> deep_type Σ Γ A n s.

(** Translation at any sort at which the source type is well typed. *)
Definition CertifiedTypeComputation {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env_ext) : Type :=
  forall Γ A n s requested,
    TypingCertificates.deep_type Σ Γ A n s -> typing Σ Γ A (tSort requested) ->
    deep_type Σ Γ A n requested.

Definition computational_decl_relevance (d : context_decl) : Prop :=
  isSortRel d.(decl_sort) d.(decl_name).(binder_relevance).

Lemma computational_lift_relevance {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ Γ tm A s r} :
  lift_typing typing Σ Γ (Judge tm A (Some s) (Some r)) -> isSortRel s r.
Proof. intros [_ [s' [typed [[equal relevant]]]]]. cbn in equal. now subst. Qed.

Lemma computational_context_relevances {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ Γ Δ} :
  wf_local Σ (Γ ,,, Δ) -> All computational_decl_relevance Δ.
Proof.
  induction Δ as [|[na [b|] A s] Δ IH]; intro local; constructor.
  all: destruct (All_local_env_tip local) as [tail head].
  all: first [exact (computational_lift_relevance head)|exact (IH tail)].
Qed.

(** Translation of argument lists against a telescope of relevant
    declarations. *)
Definition CertifiedArgsComputation {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env_ext) : Type :=
  forall Γ args Δ n,
    TypingCertificates.deep_args Σ Γ args Δ n ->
    All computational_decl_relevance Δ -> deep_args Σ Γ args Δ n.

(** Reindex a single computed certificate using its certified source typing. *)
Definition certified_type_computation_at_sort
    {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
    (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ)
    Γ A n s requested (cert : TypingCertificates.deep_type Σ Γ A n s)
    (normal : deep_type Σ Γ A n s) (sorted : typing Σ Γ A (tSort requested)) :
    deep_type Σ Γ A n requested.
Proof.
  apply (computational_type_at_sort Γ A n s normal requested).
  - exact (typing_wf_sort wfΣ sorted).
  - apply normal_sort_eqb_spec.
    exact (PCUICNormalComplete.sort_of_type_unique wfΣ hNorm hInj
      (TypingCertificates.deep_type_has_type Σ _ _ _ _ cert) sorted).
Defined.

(** Sort coherence handles reindexing separately from computational
    normalization at the sort already recorded in the certificate. *)
Lemma certified_type_computation_reindexing
    {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
    (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ) :
  CertifiedTypeComputationAtIndex Σ -> CertifiedTypeComputation Σ.
Proof.
  intros bridge Γ A n s requested cert sorted.
  exact (certified_type_computation_at_sort wfΣ hNorm hInj Γ A n s requested
    cert (bridge Γ A n s cert) sorted).
Defined.
