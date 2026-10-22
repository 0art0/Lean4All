(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
(** * Tests of normalization certificate measures *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGlobalEnv
  PCUICWfUniverses PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms
  PCUICNormalFormEquality PCUICNormalRenaming PCUICNormalCertificate.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.SafeChecker Require Import PCUICNormalizationCertificateTypes.
From MetaRocq.SafeChecker Require Export TemplateConversionHeadRanks.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

(** A variable form has size one, while every inferred type form has
    positive size. Form size alone therefore cannot justify its cache call. *)
Lemma variable_inferred_cache_not_smaller i nT :
  ~ (nf_size nT < nf_size (nfRel i)).
Proof. pose proof (nf_size_pos nT). cbn [nf_size]. lia. Qed.

Section CertificateSize.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext}.

Definition certified_reflexive_type_reduction Γ A s
    (sorted : typing Σ Γ A (tSort s)) (normal : TypingCertificates.whnf Σ Γ A) :
    TypingCertificates.deep_red_type Σ Γ A A s :=
  TypingCertificates.dn_red_type Σ Γ A A s sorted
    (TypingCertificates.dn_red_refl Σ Γ A) normal
    (cumul_Refl typing Σ Γ Conv A (tSort s) sorted).

(** Reflexive inferred-type reductions preserve the judgment and its form.
    They can be inserted arbitrarily often in a valid certificate. *)
Fixpoint pad_certified_neutral Γ t n A s
    (cert : TypingCertificates.deep_neutral Σ Γ t n A s)
    (sorted : typing Σ Γ A (tSort s)) (normal : TypingCertificates.whnf Σ Γ A)
    (padding : nat) : TypingCertificates.deep_neutral Σ Γ t n A s :=
  match padding with
  | 0 => cert
  | S k => TypingCertificates.dn_neutral_red Σ Γ t A A s n
      (pad_certified_neutral Γ t n A s cert sorted normal k)
      (certified_reflexive_type_reduction Γ A s sorted normal) sorted
  end.

Lemma pad_certified_neutral_size Γ t n A s cert sorted normal padding :
  padding + certified_derivation_size _ cert <=
  certified_derivation_size _ (pad_certified_neutral Γ t n A s cert sorted normal padding).
Proof.
  induction padding; cbn [pad_certified_neutral] in *.
  all: cbv beta iota zeta delta
    [certified_derivation_size TypingCertificates.certified_derivation_rec] in *.
  all: lia.
Qed.

Context (wfΣ : wf Σ).

(** Even for fixed source syntax and a fixed normal form, certified type
    caches have no uniform bound on their certificate size. Thus a fresh
    certificate supplied by normalization cannot be assumed smaller. *)
Theorem certified_type_cache_size_unbounded Γ A n s
    (typed : typing Σ Γ A (tSort s))
    (neutral : TypingCertificates.whne Σ Γ A)
    (cert : TypingCertificates.deep_neutral Σ Γ A n (tSort s) (Sort.super s))
    bound :
  {cache : TypingCertificates.deep_type Σ Γ A n s &
    bound < certified_derivation_size _ cache}.
Proof.
  pose proof (type_Sort Σ Γ s (typing_wf_local typed) (typing_wf_sort wfΣ typed)) as sorted.
  pose (padded := pad_certified_neutral Γ A n (tSort s) (Sort.super s) cert sorted
    (TypingCertificates.dn_whnf_sort Σ Γ s) (S bound)).
  pose (cache := TypingCertificates.dn_type_red Σ Γ A A n s
    (certified_reflexive_type_reduction Γ A s typed
      (TypingCertificates.dn_whnf_ne Σ Γ A neutral))
    (TypingCertificates.dn_type_neutral Σ Γ A n s s (Sort.super s) typed neutral padded
      (normal_sort_eqb_refl Σ s) (normal_sort_eqb_refl Σ (Sort.super s)))).
  exists cache.
  pose proof (pad_certified_neutral_size Γ A n (tSort s) (Sort.super s) cert sorted
    (TypingCertificates.dn_whnf_sort Σ Γ s) (S bound)) as lower.
  change (S bound + certified_derivation_size _ cert <= certified_derivation_size _ padded) in lower.
  unfold cache.
  cbv beta iota zeta delta
    [certified_derivation_size TypingCertificates.certified_derivation_rec] in *.
  lia.
Defined.

End CertificateSize.
