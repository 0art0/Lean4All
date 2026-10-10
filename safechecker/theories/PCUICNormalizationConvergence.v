(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
(** * Measures for the certified-to-computational normalization bridge *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGlobalEnv
  PCUICWfUniverses PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms
  PCUICNormalFormEquality PCUICNormalRenaming PCUICNormalCertificate.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.SafeChecker Require Import PCUICNormalizationCertificateTypes.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

(** Comparison preserves form size even when universe expressions differ. *)
Lemma normal_form_eqb_size phi n m :
  normal_form_eqb phi n m = true -> nf_size n = nf_size m.
Proof.
  induction n in m |- *; destruct m; cbn [normal_form_eqb nf_size];
    try discriminate; intro equal.
  all: repeat match goal with
    | H : andb _ _ = true |- _ => apply andb_prop in H; destruct H
    end.
  all: repeat match goal with
    | IH : forall m, normal_form_eqb ?phi ?n m = true -> nf_size ?n = nf_size m,
      H : normal_form_eqb ?phi ?n ?m = true |- _ => specialize (IH m H)
    end.
  all: lia.
Qed.

Lemma application_inferred_cache_smaller phi r sa sb nf nA nB narg nT :
  normal_form_eqb phi nT (nfProd r sa sb nA nB) = true ->
  nf_size nT < nf_size (nfApp r sa sb nf nA nB narg).
Proof.
  intro agrees. rw (normal_form_eqb_size _ _ _ agrees).
  pose proof (nf_size_pos nf). pose proof (nf_size_pos narg).
  cbn [nf_size]. lia.
Qed.

Lemma spine_inferred_cache_smaller phi r sa sb nA nB narg nargs nT :
  normal_form_eqb phi nT (nfProd r sa sb nA nB) = true ->
  nf_size nT < nf_size (nfCons (nfArg r sa sb nA nB narg) nargs).
Proof.
  intro agrees. rw (normal_form_eqb_size _ _ _ agrees).
  pose proof (nf_size_pos narg). pose proof (nf_size_pos nargs).
  cbn [nf_size]. lia.
Qed.

Lemma projection_inferred_cache_smaller phi i p u params s nc nT :
  normal_form_eqb phi nT (nfInd i u params) = true ->
  nf_size nT < nf_size (nfProj p u params s nc).
Proof.
  intro agrees. rw (normal_form_eqb_size _ _ _ agrees).
  pose proof (nf_size_pos nc). cbn [nf_size]. lia.
Qed.

(** A variable form has size one, while every inferred type form has
    positive size. Form size alone therefore cannot justify its cache call. *)
Lemma variable_inferred_cache_not_smaller i nT :
  ~ (nf_size nT < nf_size (nfRel i)).
Proof. pose proof (nf_size_pos nT). cbn [nf_size]. lia. Qed.

Section CacheMeasures.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hInj : Property1 Σ) (hComparison : DeclarativeComparisonInjectivity Σ).

(** This is a decrease for the fresh certified cache itself, rather than an
    assumption about which certificate the normalization oracle chooses. *)
Lemma certified_application_cache_decreases Γ f T na sa sb A B nf nA nB narg
    (domain : TypingCertificates.deep_type Σ Γ A nA sa)
    (codomain : TypingCertificates.deep_type Σ (Γ ,, vass na sa A) B nB sb) :
  typing Σ Γ f T -> typing Σ Γ f (tProd na sa sb A B) ->
  {nT : normal_form &
    (TypingCertificates.deep_type Σ Γ T nT (Sort.sort_of_product sa sb) *
    (nf_size nT < nf_size (nfApp na.(binder_relevance) sa sb nf nA nB narg)))%type}.
Proof.
  intros inferred annotated.
  destruct (certified_inferred_product_cache wfΣ hNorm hInj hComparison
    Γ f T na sa sb A B nA nB domain codomain inferred annotated) as [nT [cache agrees]].
  exists nT. split; [exact cache|].
  exact (application_inferred_cache_smaller _ _ _ _ _ _ _ _ _ agrees).
Defined.

End CacheMeasures.

(** Count normalization constructors, excluding the typing and conversion
    evidence decorating a certified derivation. *)
Definition certified_derivation_size {cf : checker_flags} {Σ} j
    (cert : TypingCertificates.certified_derivation Σ j) : nat.
Proof.
  induction cert.
  all: first
    [ exact (Datatypes.S (IHcert1 + IHcert2 + IHcert3 + IHcert4 + IHcert5 + IHcert6 + IHcert7 + IHcert8))
    | exact (Datatypes.S (IHcert1 + IHcert2 + IHcert3 + IHcert4 + IHcert5 + IHcert6 + IHcert7))
    | exact (Datatypes.S (IHcert1 + IHcert2 + IHcert3 + IHcert4 + IHcert5 + IHcert6))
    | exact (Datatypes.S (IHcert1 + IHcert2 + IHcert3 + IHcert4 + IHcert5))
    | exact (Datatypes.S (IHcert1 + IHcert2 + IHcert3 + IHcert4))
    | exact (Datatypes.S (IHcert1 + IHcert2 + IHcert3))
    | exact (Datatypes.S (IHcert1 + IHcert2))
    | exact (Datatypes.S IHcert)
    | exact 1 ].
Defined.

Section CertificateSize.
Context {cf : checker_flags} {Σ : global_env_ext}.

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
