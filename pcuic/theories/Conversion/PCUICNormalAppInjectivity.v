(* Distributed under the terms of the MIT license. *)
(** * Declarative injectivity and certified application comparison

    These lemmas connect the declarative application property with the
    components of certified derivations. Certified comparison implies
    declarative injectivity. The local comparison step uses declarative
    injectivity together with component completeness hypotheses. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICConversionChain
  PCUICWfUniverses PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete
  PCUICNormalFormEquality.
From MetaRocq.PCUIC.Conversion Require PCUICComputationalNormalSound.
From Stdlib Require Import ssreflect ssrbool.
Import TypingCertificates.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section DeclarativeApplicationInjectivity.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ).

(** A neutral type remains neutral when its certified type form is exposed. *)
Lemma deep_type_whne_certificate {Γ t n s} :
  whne Σ Γ t -> deep_type Σ Γ t n s ->
  ∑ T S, deep_neutral Σ Γ t n T S.
Proof.
  intros neutral cert. unfold deep_type in cert. depelim cert.
  assert (endpoint : A' = t).
  { unfold deep_red_type in cert1. depelim cert1.
    depelim cert1_1; [reflexivity|].
    exfalso. eapply (deep_whnf_nostep wfΣ hNorm hInj).
    - apply dn_whnf_ne. exact neutral.
    - exact cert1_1_1. }
  subst A'. unfold deep_type_whnf in cert2. depelim cert2.
  - exfalso. exact (deep_whne_not_sort Σ Γ _ neutral).
  - exfalso. exact (deep_whne_not_product Σ Γ _ _ _ _ _ neutral).
  - exfalso. exact (deep_whne_not_ind Σ Γ _ _ _ neutral).
  - eexists. eexists. eassumption.
Qed.

(** Declarative application injectivity and type-constructor injectivity
    also connect the two stored product annotations. *)
Lemma property2app_annotation_agreement
    (injective : Property2App Σ)
    Γ na na' sa sa' sb sb' A A' B B' f g a b r :
  isFixApp f = false -> isFixApp g = false ->
  whne Σ Γ (tApp na sa sb A B f a) ->
  whne Σ Γ (tApp na' sa' sb' A' B' g b) ->
  cumulSpec0 typing Σ Γ Conv
    (tApp na sa sb A B f a) (tApp na' sa' sb' A' B' g b) (tSort r) ->
  deep_type_ctor_agree Σ Γ Conv
    (tProd na sa sb A B) (tProd na' sa' sb' A' B').
Proof.
  intros ordinary ordinary' neutral neutral' converted.
  destruct (injective Γ na na' sa sa' sb sb' A A' B B' f g a b r
    ordinary ordinary' neutral neutral' converted) as [heads args].
  destruct (cumul_typing wfΣ _ _ _ _ _ converted) as [typed typed'].
  destruct (inversion_App_parts typed) as [binder [body [function argument]]].
  destruct (inversion_App_parts typed') as [binder' [body' [function' argument']]].
  pose proof (type_Prod Σ Γ na A B sa sb binder body) as product.
  pose proof (type_Prod Σ Γ na' A' B' sa' sb' binder' body') as product'.
  assert (compatible : cumulSpec0 typing Σ Γ Conv
    (tProd na sa sb A B) (tProd na' sa' sb' A' B')
    (tSort (Sort.sort_of_product sa sb))).
  { apply (PCUICComputationalNormalSound.ComputationalSoundness.chain_comparison_at_sort wfΣ).
    - exact (typing_unique wfΣ Γ g _ _ (cumul_typing wfΣ _ _ _ _ _ heads).2 function').
    - exact product. }
  eapply hInj; [apply dn_whnf_prod|apply dn_whnf_prod|exact product|exact product'|exact compatible].
Qed.

(** Declarative injectivity supplies the component conversions. Completeness
    for the child certificates then proves comparison of the applications,
    including different convertible domain and codomain annotations. *)
Lemma neutral_app_comparison_from_components
    (injective : Property2App Σ)
    Γ na na' sa sa' sb sb' A A' B B' f g a b r n m Tx Ty sx sy :
  isFixApp f = false -> isFixApp g = false ->
  cumulSpec0 typing Σ Γ Conv
    (tApp na sa sb A B f a) (tApp na' sa' sb' A' B' g b) (tSort r) ->
  deep_neutral Σ Γ (tApp na sa sb A B f a) n Tx sx ->
  deep_neutral Σ Γ (tApp na' sa' sb' A' B' g b) m Ty sy ->
  (forall nf mf Tf Tg Sf Sg,
    deep_neutral Σ Γ f nf Tf Sf -> deep_neutral Σ Γ g mf Tg Sg ->
    cumulSpec0 typing Σ Γ Conv f g (tProd na sa sb A B) ->
    normal_form_eqb Σ nf mf = true) ->
  (cumulSpec0 typing Σ Γ Conv A A' (tSort sa) ->
    @TypeComparisonCompleteAt cf Σ Γ A A') ->
  (normal_ctx_bridge Σ (Γ ,, vass na sa A) (Γ ,, vass na' sa' A') ->
    cumulSpec0 typing Σ (Γ ,, vass na sa A) Conv B B' (tSort sb) ->
    forall nB mB,
      deep_type Σ (Γ ,, vass na sa A) B nB sb ->
      deep_type Σ (Γ ,, vass na' sa' A') B' mB sb' ->
      normal_form_eqb Σ nB mB = true) ->
  (cumulSpec0 typing Σ Γ Conv a b A ->
    forall narg marg nA mA,
      deep_normal Σ Γ a narg A nA sa ->
      deep_normal Σ Γ b marg A' mA sa' ->
      normal_form_eqb Σ narg marg = true) ->
  normal_form_eqb Σ n m = true.
Proof.
  intros ordinary ordinary' converted left right
    headComplete domainComplete codomainComplete argComplete.
  pose proof (normal_derivation_neutral_whne wfΣ left) as neutral.
  pose proof (normal_derivation_neutral_whne wfΣ right) as neutral'.
  destruct (injective Γ na na' sa sa' sb sb' A A' B B' f g a b r
    ordinary ordinary' neutral neutral' converted) as [heads args].
  pose proof (property2app_annotation_agreement injective
    Γ na na' sa sa' sb sb' A A' B B' f g a b r
    ordinary ordinary' neutral neutral' converted) as annotationAgreement.
  destruct (deep_product_agreement annotationAgreement)
    as [binders [domainSort [domainWf [codomainSort [codomainWf [domains codomains]]]]]].
  assert (equalDomainSort : normal_sort_eqb Σ sa sa' = true).
  { apply normal_sort_eqb_spec. exact domainSort. }
  assert (equalCodomainSort : normal_sort_eqb Σ sb sb' = true).
  { apply normal_sort_eqb_spec. exact codomainSort. }
  assert (equalBinder : (na.(binder_relevance) == na'.(binder_relevance)) = true).
  { unfold eq_binder_annot in binders. now rw binders eqb_refl. }
  destruct (normal_derivation_neutral_app_form _ left ordinary)
    as [nf [nA [nB [narg shape]]]].
  destruct (normal_derivation_neutral_app_form _ right ordinary')
    as [mf [mA [mB [marg shape']]]].
  subst n m.
  destruct (normal_derivation_neutral_app_inv left)
    as (na0 & A0 & B0 & f0 & a0 & Sf & Tf & node & rel & binder & function & head & dom & cod & arg).
  destruct (normal_derivation_neutral_app_inv right)
    as (na1 & A1 & B1 & g0 & b0 & Sg & Tg & node' & rel' & binder' & function' & head' & dom' & cod' & arg').
  noconf node. noconf node'.
  pose proof (domainComplete (sconv_conv domains) _ _ _ _ dom dom') as domainEqual.
  pose proof (normal_ctx_bridge_vass wfΣ
    (normal_ctx_bridge_refl (typing_wf_local (deep_type_has_type Σ _ _ _ _ dom)))
    (typing_wf_local (deep_type_has_type Σ _ _ _ _ cod))
    (typing_wf_local (deep_type_has_type Σ _ _ _ _ cod'))
    binders (sconv_conv domains) equalDomainSort) as contextBridge.
  pose proof (codomainComplete contextBridge (sconv_conv codomains)
    _ _ cod cod') as codomainEqual.
  pose proof (headComplete _ _ _ _ _ _ head head' heads) as headEqual.
  pose proof (argComplete args _ _ _ _ arg arg') as argumentEqual.
  cbn [normal_form_eqb].
  now rw equalBinder equalDomainSort equalCodomainSort
    domainEqual codomainEqual headEqual argumentEqual.
Qed.

(** The certified comparison contract implies declarative application
    injectivity. This direction uses comparison soundness for the components. *)
Theorem property2app_of_certified_comparison
    (comparison : CertifiedNeutralAppComparison Σ) : Property2App Σ.
Proof.
  intros Γ na na' sa sa' sb sb' A A' B B' f g a b r
    ordinary ordinary' neutral neutral' converted.
  destruct (cumul_typing wfΣ _ _ _ _ _ converted) as [typed typed'].
  pose proof (type_Sort Σ Γ r (typing_wf_local typed)
    (typing_wf_sort wfΣ typed)) as sorted.
  destruct (@deep_type_normalization_in cf Σ hNorm Γ
    (tApp na sa sb A B f a) (tSort r) (Sort.super r) typed sorted)
    as [nS [n left]].
  destruct (@deep_type_normalization_in cf Σ hNorm Γ
    (tApp na' sa' sb' A' B' g b) (tSort r) (Sort.super r) typed' sorted)
    as [mS [m right]].
  pose proof (deep_normal_comparison_complete wfΣ hNorm hInj comparison
    _ _ _ _ _ _ _ _ _ _ left right converted) as equal.
  assert (leftType : deep_type Σ Γ (tApp na sa sb A B f a) n r).
  { eapply deep_normal_sort_type; eassumption. }
  assert (rightType : deep_type Σ Γ (tApp na' sa' sb' A' B' g b) m r).
  { eapply deep_normal_sort_type; eassumption. }
  destruct (deep_type_whne_certificate neutral leftType) as [T [S headLeft]].
  destruct (deep_type_whne_certificate neutral' rightType) as [T' [S' headRight]].
  destruct (normal_derivation_neutral_app_form _ headLeft ordinary)
    as [nf [nA [nB [narg shape]]]].
  destruct (normal_derivation_neutral_app_form _ headRight ordinary')
    as [mf [mA [mB [marg shape']]]].
  subst n m.
  destruct (normal_derivation_neutral_app_inv headLeft)
    as (na0 & A0 & B0 & f0 & a0 & Sf & Tf & node & rel & binder & function & head & dom & cod & arg).
  destruct (normal_derivation_neutral_app_inv headRight)
    as (na1 & A1 & B1 & g0 & b0 & Sg & Tg & node' & rel' & binder' & function' & head' & dom' & cod' & arg').
  noconf node. noconf node'.
  cbn [normal_form_eqb] in equal.
  move/andP: equal => [equal equalArg].
  move/andP: equal => [equal equalCod].
  move/andP: equal => [equal equalDom].
  move/andP: equal => [equal equalHead].
  split.
  - pose proof (normal_derivation_comparison_sound wfΣ _ head) as soundHead.
    pose proof (soundHead Γ Γ f g Tf Tg Sf Sg mf
      (normal_ctx_bridge_refl (typing_wf_local typed)) head head' equalHead) as compatible.
    exact (conversion_retype wfΣ compatible function).
  - pose proof (normal_derivation_comparison_sound wfΣ _ arg) as soundArg.
    exact (soundArg Γ Γ a b A A' marg nA mA sa sa' A
      (normal_ctx_bridge_refl (typing_wf_local typed)) arg arg' equalArg
      (deep_normal_soundness Σ _ _ _ _ _ _ arg)).
Qed.

End DeclarativeApplicationInjectivity.
