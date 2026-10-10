(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
(** * Inferred types in certified normalization *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGlobalEnv
  PCUICSubstitution PCUICAnnotatedSpine PCUICCumulativitySpec PCUICAlphaAdmissible
  PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalStructuralComplete PCUICNormalSound
  PCUICNormalFormEquality.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComplete.
From MetaRocq.SafeChecker Require Import PCUICNormalizationCompleteness.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section CertificateTypes.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

(** A neutral's recorded sort sorts its inferred type, including the result
    of an application or case. No separate source typing premise is needed. *)
Lemma certified_neutral_type_sorting Γ t n A s
    (cert : TypingCertificates.deep_neutral Σ Γ t n A s) :
  typing Σ Γ A (tSort s).
Proof.
  depelim cert; try assumption;
    try solve [eapply TypingCertificates.deep_type_has_type; eassumption].
  - exact (substitution0
      (TypingCertificates.deep_type_has_type Σ _ _ _ _ cert4)
      (TypingCertificates.deep_normal_soundness Σ _ _ _ _ _ _ cert5)).
  - eapply case_type_sorting; try eassumption.
    eapply TypingCertificates.deep_type_has_type; eassumption.
  - eapply case_type_sorting.
    + exact (TypingCertificates.ic_declared d).
    + eapply TypingCertificates.deep_type_has_type; eassumption.
    + eassumption.
    + exact (TypingCertificates.ic_scrutinee d).
  - eapply case_type_sorting; try eassumption.
    eapply TypingCertificates.deep_type_has_type; eassumption.
Qed.

Definition certified_spine_typing_statement (j : TypingCertificates.normalization_judgment) : Type :=
  match j with
  | TypingCertificates.nj_spine Γ h T args _ T' =>
      typing Σ Γ h T -> typing Σ Γ (mkApps h args) T'
  | _ => unit
  end.

(** The argument certificates and stored product typings reconstruct typing
    of the whole application, including its final inferred type. *)
Lemma certified_derivation_spine_typing j
    (cert : TypingCertificates.certified_derivation Σ j) :
  certified_spine_typing_statement j.
Proof.
  induction cert; cbn [certified_spine_typing_statement] in *; try exact tt.
  - exact (fun typed => typed).
  - intro typed.
    destruct (annotated_typing_boundary t0) as [r sortedProduct].
    destruct (inversion_tProd sortedProduct) as [binder body].
    apply IHcert4.
    eapply type_App.
    + exact binder.
    + exact body.
    + exact t0.
    + exact (TypingCertificates.deep_normal_soundness Σ _ _ _ _ _ _ cert3).
Qed.

Lemma certified_spine_typing Γ h T args n T'
    (cert : TypingCertificates.deep_spine Σ Γ h T args n T') :
  typing Σ Γ h T -> typing Σ Γ (mkApps h args) T'.
Proof. exact (certified_derivation_spine_typing _ cert). Qed.

Lemma certified_nonempty_spine_typing Γ h T a args n T'
    (cert : TypingCertificates.deep_spine Σ Γ h T (a :: args) n T') :
  typing Σ Γ (mkApps h (a :: args)) T'.
Proof.
  assert (headTyped : typing Σ Γ h T) by (depelim cert; assumption).
  exact (certified_spine_typing _ _ _ _ _ _ cert headTyped).
Qed.

Context (hNorm : TypingCertificates.DeepNormalizationIn Σ).

(** Normalization supplies a certified cache for every inferred neutral
    type. Computational certificate translation turns this cache into
    an evaluator bound. *)
Lemma certified_neutral_type_normalization Γ t n A s
    (cert : TypingCertificates.deep_neutral Σ Γ t n A s) :
  {nA : normal_form & TypingCertificates.deep_type Σ Γ A nA s}.
Proof.
  exact (certified_type_normalization wfΣ hNorm Γ A s
    (certified_neutral_type_sorting _ _ _ _ _ cert)).
Defined.

Lemma certified_spine_result_type_normalization Γ h T args n T'
    (cert : TypingCertificates.deep_spine Σ Γ h T args n T') :
  typing Σ Γ h T ->
  {s : sort & {nT : normal_form & TypingCertificates.deep_type Σ Γ T' nT s}}.
Proof.
  intro typed.
  destruct (annotated_typing_boundary (certified_spine_typing _ _ _ _ _ _ cert typed))
    as [s sorted].
  exists s. exact (certified_type_normalization wfΣ hNorm Γ T' s sorted).
Defined.

Context (hInj : Property1 Σ).

(** The incoming type of an application need not be the stored product.
    Typing uniqueness nevertheless puts it at the product's recorded sort. *)
Lemma inferred_product_type_sorting Γ h T na sa sb A B :
  typing Σ Γ h T -> typing Σ Γ h (tProd na sa sb A B) ->
  typing Σ Γ T (tSort (Sort.sort_of_product sa sb)).
Proof.
  intros inferred annotated.
  destruct (annotated_typing_boundary inferred) as [r sortedT].
  destruct (annotated_typing_boundary annotated) as [q sortedProduct].
  destruct (inversion_tProd sortedProduct) as [domain codomain].
  pose proof (type_Prod Σ Γ na A B sa sb domain codomain) as canonicalProduct.
  pose proof (PCUICNormalComplete.chain_sort_indices wfΣ hNorm hInj
    (typing_unique wfΣ Γ h _ _ inferred annotated) sortedT canonicalProduct) as sorts.
  eapply type_Cumul.
  - exact sortedT.
  - apply type_Sort; [exact (typing_wf_local inferred)|].
    exact (typing_wf_sort wfΣ canonicalProduct).
  - apply cumul_Sort; [exact (typing_wf_local inferred)| | |exact sorts].
    + exact (typing_wf_sort wfΣ sortedT).
    + exact (typing_wf_sort wfΣ canonicalProduct).
Qed.

Lemma certified_spine_input_type_sorting Γ h T a args n T'
    (cert : TypingCertificates.deep_spine Σ Γ h T (a :: args) n T') :
  typing Σ Γ T (tSort (Sort.sort_of_product a.(aa_sdom) a.(aa_scod))).
Proof.
  depelim cert. eapply inferred_product_type_sorting; eassumption.
Qed.

Lemma certified_spine_input_type_normalization Γ h T a args n T'
    (cert : TypingCertificates.deep_spine Σ Γ h T (a :: args) n T') :
  {nT : normal_form & TypingCertificates.deep_type Σ Γ T nT
    (Sort.sort_of_product a.(aa_sdom) a.(aa_scod))}.
Proof.
  exact (certified_type_normalization wfΣ hNorm Γ T _
    (certified_spine_input_type_sorting _ _ _ _ _ _ _ cert)).
Defined.

(** Structural product annotations compare with an arbitrary inferred cache
    using constructor injectivity alone. *)
Lemma certified_structural_product_cache_agreement Γ h T na sa sb A B nA nB nT S
    (domain : TypingCertificates.deep_type Σ Γ A nA sa)
    (codomain : TypingCertificates.deep_type Σ (Γ ,, vass na sa A) B nB sb)
    (cache : TypingCertificates.deep_type Σ Γ T nT S) :
  structural_type_form nA -> structural_type_form nB ->
  typing Σ Γ h T -> typing Σ Γ h (tProd na sa sb A B) ->
  normal_form_eqb Σ nT (nfProd na.(binder_relevance) sa sb nA nB) = true.
Proof.
  intros domainShape codomainShape inferred annotated.
  destruct (annotated_typing_boundary annotated) as [r sortedProduct].
  destruct (inversion_tProd sortedProduct) as [binder body].
  pose proof (type_Prod Σ Γ na A B sa sb binder body) as canonicalProduct.
  assert (productCache : TypingCertificates.deep_type Σ Γ (tProd na sa sb A B)
    (nfProd na.(binder_relevance) sa sb nA nB) (Sort.sort_of_product sa sb)).
  { eapply deep_type_whnf_to_type.
    - apply TypingCertificates.dn_whnf_prod.
    - eapply TypingCertificates.dn_type_prod.
      + exact canonicalProduct.
      + apply normal_sort_eqb_refl.
      + exact domain.
      + exact codomain. }
  apply normal_form_eqb_sym.
  exact (structural_inferred_type_comparison wfΣ hInj
    (stf_prod _ _ _ _ _ domainShape codomainShape)
    annotated inferred productCache cache).
Qed.

Context (hComparison : DeclarativeComparisonInjectivity Σ).

(** The cache for the inferred head type passes the comparison with the
    normalized product stored on an application or spine step. *)
Lemma certified_inferred_product_cache Γ h T na sa sb A B nA nB
    (domain : TypingCertificates.deep_type Σ Γ A nA sa)
    (codomain : TypingCertificates.deep_type Σ (Γ ,, vass na sa A) B nB sb) :
  typing Σ Γ h T -> typing Σ Γ h (tProd na sa sb A B) ->
  {nT : normal_form &
    TypingCertificates.deep_type Σ Γ T nT (Sort.sort_of_product sa sb) *
    (normal_form_eqb Σ nT (nfProd na.(binder_relevance) sa sb nA nB) = true)}.
Proof.
  intros inferred annotated.
  destruct (annotated_typing_boundary annotated) as [r sortedProduct].
  destruct (inversion_tProd sortedProduct) as [binder body].
  pose proof (type_Prod Σ Γ na A B sa sb binder body) as canonicalProduct.
  assert (productCache : TypingCertificates.deep_type Σ Γ (tProd na sa sb A B)
    (nfProd na.(binder_relevance) sa sb nA nB) (Sort.sort_of_product sa sb)).
  { eapply TypingCertificates.dn_type_red.
    - eapply TypingCertificates.dn_red_type.
      + exact canonicalProduct.
      + apply TypingCertificates.dn_red_refl.
      + apply TypingCertificates.dn_whnf_prod.
      + apply cumul_Refl. exact canonicalProduct.
    - eapply TypingCertificates.dn_type_prod.
      + exact canonicalProduct.
      + apply normal_sort_eqb_refl.
      + exact domain.
      + exact codomain. }
  destruct (certified_type_normalization wfΣ hNorm Γ T _
    (inferred_product_type_sorting _ _ _ _ _ _ _ _ inferred annotated)) as [nT cache].
  exists nT. split; [exact cache|].
  exact (certified_type_chain_agreement wfΣ hNorm hInj hComparison Γ T _
    (typing_unique wfΣ Γ h _ _ inferred annotated) _ _ _ _ cache productCache).
Defined.

Lemma certified_spine_input_cache Γ h T a args n T'
    (cert : TypingCertificates.deep_spine Σ Γ h T (a :: args) n T') :
  {nT : normal_form & {nA : normal_form & {nB : normal_form &
    TypingCertificates.deep_type Σ Γ T nT
      (Sort.sort_of_product a.(aa_sdom) a.(aa_scod)) *
    (normal_form_eqb Σ nT (nfProd a.(aa_name).(binder_relevance)
      a.(aa_sdom) a.(aa_scod) nA nB) = true)}}}.
Proof.
  depelim cert.
  destruct (certified_inferred_product_cache _ _ _ _ _ _ _ _ _ _ cert1 cert2 t t0)
    as [incomingForm [cache agrees]].
  exists incomingForm, nA, nB. split; assumption.
Defined.

End CertificateTypes.
