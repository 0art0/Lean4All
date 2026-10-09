(* Distributed under the terms of the MIT license. *)
(** * Declarative neutral injectivity and certified comparison

    Source agreement supplies conversions of the components of a neutral.
    The structural spine fragment discharges those comparisons by induction,
    including proof arguments. Its type and proof comparison theorems use
    full declarative neutral injectivity, without certified comparison
    assumptions. The general application and projection steps expose their
    child completeness obligations. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICConversionChain
  PCUICWfUniverses PCUICAlphaAdmissible PCUICGlobalEnv.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete
  PCUICNormalFormEquality PCUICNormalStructuralComplete.
From MetaRocq.PCUIC.Conversion Require PCUICComputationalNormalSound.
From Stdlib Require Import ssreflect ssrbool.
Import TypingCertificates.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** A spine argument is either a type-valued structural term or an erased
    proof. The application's domain certificate supplies the proof annotation. *)
Inductive structural_neutral_argument_form : normal_form -> Type :=
| snaf_type n : structural_type_form n -> structural_neutral_argument_form n
| snaf_proof n : structural_neutral_argument_form (nfProof n).
Derive Signature for structural_neutral_argument_form.

Definition structural_neutral_argument_formb n : bool :=
  match n with nfProof _ => true | _ => structural_type_formb n end.

Lemma structural_neutral_argument_formb_sound n :
  structural_neutral_argument_formb n = true -> structural_neutral_argument_form n.
Proof.
  destruct n; cbn [structural_neutral_argument_formb]; intro shape;
    try (apply snaf_type; now apply structural_type_formb_sound).
  apply snaf_proof.
Qed.

Lemma deep_normal_proof_sort {cf : checker_flags} {Σ Γ t p A nA s} :
  deep_normal Σ Γ t (nfProof p) A nA s -> s = sSProp.
Proof.
  intro cert. unfold deep_normal in cert. depelim cert.
  - unfold deep_normal_whnf in cert3. depelim cert3; try discriminate.
    all: exfalso. match goal with
      h : certified_derivation _ (nj_neutral _ _ (nfProof _) _ _) |- _ =>
        pose proof (normal_derivation_neutral_nf Σ _ h) as impossible;
        discriminate impossible
    end.
  - reflexivity.
Qed.

(** Neutral spines with structural annotations and type-valued or proof
    arguments. The head may contain any number of applications. *)
Inductive structural_neutral_form : normal_form -> Type :=
| snf_rel i : structural_neutral_form (nfRel i)
| snf_const c u : structural_neutral_form (nfConst c (normal_instance u))
| snf_app r sa sb nf nA nB narg :
    structural_neutral_form nf ->
    structural_type_form nA -> structural_type_form nB ->
    structural_neutral_argument_form narg ->
    structural_neutral_form (nfApp r sa sb nf nA nB narg).
Derive Signature for structural_neutral_form.

Fixpoint structural_neutral_formb (n : normal_form) : bool :=
  match n with
  | nfRel _ => true
  | nfConst _ instance =>
      match read_normal_instance instance with Some _ => true | None => false end
  | nfApp _ _ _ nf nA nB narg =>
      structural_neutral_formb nf && structural_type_formb nA &&
      structural_type_formb nB && structural_neutral_argument_formb narg
  | _ => false
  end.

Lemma structural_neutral_formb_sound n :
  structural_neutral_formb n = true -> structural_neutral_form n.
Proof.
  induction n; cbn [structural_neutral_formb]; try discriminate.
  - intros _. constructor.
  - destruct (read_normal_instance n) as [u|] eqn:instance; try discriminate.
    intros _. pose proof (read_normal_instance_decode _ _ instance) as ->.
    constructor.
  - move/andP => [/andP [/andP [head domain] codomain] argument].
    constructor; [now apply IHn1|now apply structural_type_formb_sound|
      now apply structural_type_formb_sound|now apply structural_neutral_argument_formb_sound].
Qed.

Lemma structural_neutral_form_neutral n :
  structural_neutral_form n -> neutral_nf n = true.
Proof. intro shape. destruct shape; reflexivity. Qed.

(** The supported spines have no fixpoint head. *)
Lemma structural_neutral_certificate_not_fix {cf : checker_flags} Σ n :
  structural_neutral_form n ->
  forall Γ t T s, deep_neutral Σ Γ t n T s -> isFixApp t = false.
Proof.
  intro shape. induction shape as [i|c u|r sa sb nf nA nB narg head IHhead dom cod arg];
    intros Γ t T s cert.
  - pose proof (normal_derivation_neutral_atom Σ _ cert (tRel i) eq_refl) as <-.
    reflexivity.
  - assert (atom : normal_atom (nfConst c (normal_instance u)) = Some (tConst c u)).
    { cbn [normal_atom]. now rw read_normal_instance_encode. }
    pose proof (normal_derivation_neutral_atom Σ _ cert _ atom) as <-.
    reflexivity.
  - destruct (normal_derivation_neutral_app_inv cert)
      as (na & A & B & f & a & S & Tf & node & rel & binder & function & hf & rest).
    subst t. unfold isFixApp, PCUICAstUtils.head, decompose_app.
    cbn [decompose_app_rec]. rw fst_decompose_app_rec.
    exact (IHhead Γ f Tf S hf).
Qed.

Section DeclarativeAtomicComparison.
Context {cf : checker_flags} {Σ : global_env_ext}.
Context (injective : DeclarativeNeutralInjectivity Σ).

(** Atomic heads need only the source agreement, including when reached
    recursively at a function type through a positive application. *)
Lemma neutral_rel_agreement_comparison Γ i y n m Tx Ty sx sy :
  declarative_neutral_agree Σ Γ (tRel i) y ->
  deep_neutral Σ Γ (tRel i) n Tx sx ->
  deep_neutral Σ Γ y m Ty sy ->
  normal_form_eqb Σ n m = true.
Proof.
  intros agreement left right.
  pose proof (declarative_neutral_rel_left agreement) as ->.
  rw (normal_derivation_neutral_rel_form _ left)
    (normal_derivation_neutral_rel_form _ right).
  apply normal_form_eqb_refl.
Qed.

Lemma neutral_const_agreement_comparison Γ c u y n m Tx Ty sx sy :
  declarative_neutral_agree Σ Γ (tConst c u) y ->
  deep_neutral Σ Γ (tConst c u) n Tx sx ->
  deep_neutral Σ Γ y m Ty sy ->
  normal_form_eqb Σ n m = true.
Proof.
  intros agreement left right.
  destruct (declarative_neutral_const_left agreement)
    as [u' [shape instances]]. subst y.
  rw (normal_derivation_neutral_const_form _ left)
    (normal_derivation_neutral_const_form _ right).
  cbn [normal_form_eqb]. rw eqb_refl.
  apply normal_instance_eqb_spec. exact instances.
Qed.

(** Full injectivity permits an arbitrary neutral target: its head and
    variable index are recovered from the source-level agreement. *)
Lemma neutral_rel_declarative_comparison Γ i y T n m Tx Ty sx sy :
  declarative_positive_type Σ Γ T ->
  whne Σ Γ (tRel i) -> whne Σ Γ y ->
  cumulSpec0 typing Σ Γ Conv (tRel i) y T ->
  deep_neutral Σ Γ (tRel i) n Tx sx ->
  deep_neutral Σ Γ y m Ty sy ->
  normal_form_eqb Σ n m = true.
Proof.
  intros positive neutral neutral' converted left right.
  eapply neutral_rel_agreement_comparison.
  - exact (declarative_neutral_injectivity injective Γ _ _ T positive neutral neutral' converted).
  - exact left.
  - exact right.
Qed.

Lemma neutral_const_declarative_comparison Γ c u y T n m Tx Ty sx sy :
  declarative_positive_type Σ Γ T ->
  whne Σ Γ (tConst c u) -> whne Σ Γ y ->
  cumulSpec0 typing Σ Γ Conv (tConst c u) y T ->
  deep_neutral Σ Γ (tConst c u) n Tx sx ->
  deep_neutral Σ Γ y m Ty sy ->
  normal_form_eqb Σ n m = true.
Proof.
  intros positive neutral neutral' converted left right.
  eapply neutral_const_agreement_comparison.
  - exact (declarative_neutral_injectivity injective Γ _ _ T positive neutral neutral' converted).
  - exact left.
  - exact right.
Qed.
End DeclarativeAtomicComparison.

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
(** Source head agreement supplies every component conversion directly.
    Child completeness can therefore be applied without certified comparison
    or application injectivity assumptions. *)
Lemma neutral_app_comparison_from_declarative_agreement
    Γ na na' sa sa' sb sb' A A' B B' f g a b n m Tx Ty sx sy :
  isFixApp f = false -> isFixApp g = false ->
  declarative_neutral_agree Σ Γ
    (tApp na sa sb A B f a) (tApp na' sa' sb' A' B' g b) ->
  deep_neutral Σ Γ (tApp na sa sb A B f a) n Tx sx ->
  deep_neutral Σ Γ (tApp na' sa' sb' A' B' g b) m Ty sy ->
  (forall nf mf Tf Tg Sf Sg,
    deep_neutral Σ Γ f nf Tf Sf -> deep_neutral Σ Γ g mf Tg Sg ->
    declarative_neutral_agree Σ Γ f g ->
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
  dependent destruction converted.
  rename e into binders, c into domainSort, c0 into codomainSort,
    c1 into domains, c2 into codomains, c3 into heads, c4 into args.
  match goal with h : declarative_neutral_agree Σ Γ f g |- _ =>
    pose proof h as headAgreement
  end.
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
  pose proof (domainComplete domains _ _ _ _ dom dom') as domainEqual.
  pose proof (normal_ctx_bridge_vass wfΣ
    (normal_ctx_bridge_refl (typing_wf_local (deep_type_has_type Σ _ _ _ _ dom)))
    (typing_wf_local (deep_type_has_type Σ _ _ _ _ cod))
    (typing_wf_local (deep_type_has_type Σ _ _ _ _ cod'))
    binders domains equalDomainSort) as contextBridge.
  pose proof (codomainComplete contextBridge codomains
    _ _ cod cod') as codomainEqual.
  pose proof (headComplete _ _ _ _ _ _ head head' headAgreement heads) as headEqual.
  pose proof (argComplete args _ _ _ _ arg arg') as argumentEqual.
  cbn [normal_form_eqb].
  now rw equalBinder equalDomainSort equalCodomainSort
    domainEqual codomainEqual headEqual argumentEqual.
Qed.

(** Full source injectivity gives the application step at every positive
    result type, not only at a universe. *)
Lemma neutral_app_comparison_from_full_injectivity
    (injective : DeclarativeNeutralInjectivity Σ)
    Γ na na' sa sa' sb sb' A A' B B' f g a b T n m Tx Ty sx sy :
  isFixApp f = false -> isFixApp g = false ->
  declarative_positive_type Σ Γ T ->
  cumulSpec0 typing Σ Γ Conv
    (tApp na sa sb A B f a) (tApp na' sa' sb' A' B' g b) T ->
  deep_neutral Σ Γ (tApp na sa sb A B f a) n Tx sx ->
  deep_neutral Σ Γ (tApp na' sa' sb' A' B' g b) m Ty sy ->
  (forall nf mf Tf Tg Sf Sg,
    deep_neutral Σ Γ f nf Tf Sf -> deep_neutral Σ Γ g mf Tg Sg ->
    declarative_neutral_agree Σ Γ f g ->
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
  intros ordinary ordinary' positive converted left right
    headComplete domainComplete codomainComplete argComplete.
  eapply neutral_app_comparison_from_declarative_agreement.
  - exact ordinary.
  - exact ordinary'.
  - eapply (declarative_neutral_injectivity injective);
      [exact positive| | |exact converted].
    + exact (normal_derivation_neutral_whne wfΣ left).
    + exact (normal_derivation_neutral_whne wfΣ right).
  - exact left.
  - exact right.
  - exact headComplete.
  - exact domainComplete.
  - exact codomainComplete.
  - exact argComplete.
Qed.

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

(** Projection agreement supplies the declared parameter telescope and
    the scrutinee conversion. Only comparisons of child certificates remain. *)
Lemma neutral_proj_comparison_from_declarative_agreement
    Γ p u u' params params' s s' c c' n m X Y sx sy :
  declarative_neutral_agree Σ Γ
    (tProj p u params s c) (tProj p u' params' s' c') ->
  deep_neutral Σ Γ (tProj p u params s c) n X sx ->
  deep_neutral Σ Γ (tProj p u' params' s' c') m Y sy ->
  (forall md id cd pd,
    declared_projection Σ p md id cd pd ->
    cumul_ctx_inst (fun Δ t v A => cumulSpec0 typing Σ Δ Conv t v A)
      Γ params params' (List.rev (subst_instance u (ind_params md : context))) ->
    forall np mp,
      deep_args Σ Γ params
        (List.rev (subst_instance u (ind_params md : context))) np ->
      deep_args Σ Γ params'
        (List.rev (subst_instance u' (ind_params md : context))) mp ->
      normal_form_eqb Σ np mp = true) ->
  (forall nc mc Tc Tc' sc sc',
    deep_neutral Σ Γ c nc Tc sc ->
    deep_neutral Σ Γ c' mc Tc' sc' ->
    cumulSpec0 typing Σ Γ Conv c c' (tInd p.(proj_ind) u params) ->
    normal_form_eqb Σ nc mc = true) ->
  normal_form_eqb Σ n m = true.
Proof.
  intros agreement left right paramsComplete scrutineeComplete.
  destruct (declarative_neutral_proj_left agreement)
    as (u0 & params0 & s0 & c0 & mdecl & idecl & cdecl & pdecl &
      shape0 & declaration & sortComparison & instances & parameters & scrutinees).
  noconf shape0.
  destruct (normal_derivation_neutral_proj_form _ left)
    as [np [nc shape]].
  destruct (normal_derivation_neutral_proj_form _ right)
    as [mp [mc shape']]. subst n m.
  destruct (normal_derivation_neutral_proj_inv left)
    as (u0 & params0 & c0 & md & id & cd & pd & sr & nI & nfield & Tc & src &
        node & inst & declared & len & ind & param & ct & scrut & field & sort).
  destruct (normal_derivation_neutral_proj_inv right)
    as (u1 & params1 & c1 & md' & id' & cd' & pd' & sr' & nI' & nfield' & Tc' & src' &
        node' & inst' & declared' & len' & ind' & param' & ct' & scrut' & field' & sort').
  noconf node. noconf node'.
  pose proof declaration as dg. pose proof declared as dl. pose proof declared' as dr.
  unshelve eapply declared_projection_to_gen in dg, dl, dr; tea.
  destruct (declared_projection_inj dg dl) as [<- [<- [<- <-]]].
  destruct (declared_projection_inj dg dr) as [<- [<- [<- <-]]].
  pose proof (paramsComplete _ _ _ _ declaration parameters _ _ param param') as ep.
  pose proof (scrutineeComplete _ _ _ _ _ _ scrut scrut' scrutinees) as ec.
  assert (eu : normal_form_eqb Σ (normal_instance u) (normal_instance u') = true).
  { apply normal_instance_eqb_spec. exact instances. }
  assert (es : normal_sort_eqb Σ s s' = true).
  { apply normal_sort_eqb_spec. exact sortComparison. }
  cbn [normal_form_eqb]. now rw eqb_refl eu ep es ec.
Qed.

(** Applications with the same head and structural domain, codomain, and
    type-valued argument forms compare using declarative application
    injectivity. The target certificates and annotations may differ. *)
Lemma neutral_app_structural_comparison
    (injective : Property2App Σ)
    Γ na na' sa sa' sb sb' A A' B B' f a b r
    nf nA nB narg m Tx Ty sx sy :
  isFixApp f = false ->
  structural_type_form nA -> structural_type_form nB ->
  structural_type_form narg ->
  cumulSpec0 typing Σ Γ Conv
    (tApp na sa sb A B f a) (tApp na' sa' sb' A' B' f b) (tSort r) ->
  deep_neutral Σ Γ (tApp na sa sb A B f a)
    (nfApp na.(binder_relevance) sa sb nf nA nB narg) Tx sx ->
  deep_neutral Σ Γ (tApp na' sa' sb' A' B' f b) m Ty sy ->
  normal_form_eqb Σ (nfApp na.(binder_relevance) sa sb nf nA nB narg) m = true.
Proof.
  intros ordinary domainShape codomainShape argumentShape converted left right.
  destruct (normal_derivation_neutral_app_inv left)
    as (na0 & A0 & B0 & f0 & a0 & Sf & Tf & node & rel & binder & function & head & dom & cod & arg).
  noconf node.
  eapply (neutral_app_comparison_from_components injective);
    [exact ordinary|exact ordinary|exact converted|exact left|exact right| | | |].
  - intros nf0 mf0 Tf0 Tg0 Sf0 Sg0 head0 head1 _.
    exact (normal_derivation_determinism wfΣ hNorm hInj _ head0 _ _ _ head1).1.
  - intros domains nf0 mf0 s0 s1 dom0 dom1.
    pose proof (structural_type_comparison_complete wfΣ hInj _ domainShape
      _ _ _ _ _ _ _ _
      (normal_ctx_bridge_refl (typing_wf_local (deep_type_has_type Σ _ _ _ _ dom)))
      dom dom1 domains) as agrees.
    exact (normal_form_eqb_trans _ _ _ _
      (normal_form_eqb_sym _ _ _ (deep_type_unique wfΣ hNorm hInj dom dom0).1) agrees).
  - intros bridge codomains nf0 mf0 cod0 cod1.
    pose proof (structural_type_comparison_complete wfΣ hInj _ codomainShape
      _ _ _ _ _ _ _ _ bridge cod cod1 codomains) as agrees.
    exact (normal_form_eqb_trans _ _ _ _
      (normal_form_eqb_sym _ _ _ (deep_type_unique wfΣ hNorm hInj cod cod0).1) agrees).
  - intros arguments nf0 mf0 nA0 mA0 arg0 arg1.
    pose proof (deep_normal_structural_comparison wfΣ hNorm hInj
      argumentShape arg arg1 arguments) as agrees.
    exact (normal_form_eqb_trans _ _ _ _
      (normal_form_eqb_sym _ _ _ (deep_normal_unique wfΣ hNorm hInj arg arg0).1) agrees).
Qed.

(** Induction on the entire neutral spine discharges its head comparisons.
    Only the left form is restricted; the target certificate is arbitrary. *)
Theorem structural_neutral_agreement_comparison n :
  structural_neutral_form n ->
  forall Γ x y m Tx Ty sx sy,
    declarative_neutral_agree Σ Γ x y ->
    deep_neutral Σ Γ x n Tx sx -> deep_neutral Σ Γ y m Ty sy ->
    normal_form_eqb Σ n m = true.
Proof.
  intro shape. induction shape as
    [i|c u|r sa sb nf nA nB narg headShape IHhead domShape codShape argShape];
    intros Γ x y m Tx Ty sx sy agreement left right.
  - pose proof (normal_derivation_neutral_atom Σ _ left (tRel i) eq_refl) as <-.
    exact (neutral_rel_agreement_comparison Γ i y _ _ _ _ _ _ agreement left right).
  - assert (atom : normal_atom (nfConst c (normal_instance u)) = Some (tConst c u)).
    { cbn [normal_atom]. now rw read_normal_instance_encode. }
    pose proof (normal_derivation_neutral_atom Σ _ left _ atom) as <-.
    exact (neutral_const_agreement_comparison Γ c u y _ _ _ _ _ _ agreement left right).
  - destruct (normal_derivation_neutral_app_inv left)
      as (na & A & B & f & a & Sf & Tf & node & rel & binder & function & hf & dom & cod & arg).
    subst x.
    destruct (declarative_neutral_app_left agreement)
      as (na' & sa' & sb' & A' & B' & g & b & node' & rest).
    subst y.
    assert (ordinary : isFixApp f = false).
    { exact (structural_neutral_certificate_not_fix Σ _ headShape Γ f Tf Sf hf). }
    assert (ordinary' : isFixApp g = false).
    { pose proof (declarative_neutral_fix_head_agreement agreement) as e.
      unfold isFixApp, PCUICAstUtils.head, decompose_app in e.
      cbn [decompose_app_rec] in e. rw !fst_decompose_app_rec in e.
      change (isFixApp f = isFixApp g) in e. now rw -e. }
    eapply neutral_app_comparison_from_declarative_agreement;
      [exact ordinary|exact ordinary'|exact agreement|exact left|exact right| | | |].
    + intros nf0 mf0 Tf0 Tg0 Sf0 Sg0 hf0 hg0 heads converted.
      pose proof (IHhead Γ f g mf0 Tf Tg0 Sf Sg0 heads hf hg0) as equal.
      exact (normal_form_eqb_trans _ _ _ _
        (normal_form_eqb_sym _ _ _ (normal_derivation_determinism wfΣ hNorm hInj _ hf _ _ _ hf0).1)
        equal).
    + intros domains nf0 mf0 s0 s1 dom0 dom1.
      pose proof (structural_type_comparison_complete wfΣ hInj _ domShape
        _ _ _ _ _ _ _ _
        (normal_ctx_bridge_refl (typing_wf_local (deep_type_has_type Σ _ _ _ _ dom)))
        dom dom1 domains) as equal.
      exact (normal_form_eqb_trans _ _ _ _
        (normal_form_eqb_sym _ _ _ (deep_type_unique wfΣ hNorm hInj dom dom0).1) equal).
    + intros bridge codomains nf0 mf0 cod0 cod1.
      pose proof (structural_type_comparison_complete wfΣ hInj _ codShape
        _ _ _ _ _ _ _ _ bridge cod cod1 codomains) as equal.
      exact (normal_form_eqb_trans _ _ _ _
        (normal_form_eqb_sym _ _ _ (deep_type_unique wfΣ hNorm hInj cod cod0).1) equal).
    + intros arguments nf0 mf0 nA0 mA0 arg0 arg1.
      assert (equal : normal_form_eqb Σ narg mf0 = true).
      { destruct argShape as [narg argShape|proposition].
        - exact (deep_normal_structural_comparison wfΣ hNorm hInj
            argShape arg arg1 arguments).
        - pose proof (deep_normal_proof_sort arg) as proofSort. subst sa.
          refine (deep_normal_structural_proof_comparison wfΣ hNorm hInj
            domShape _ arg arg1 arguments). reflexivity. }
      exact (normal_form_eqb_trans _ _ _ _
        (normal_form_eqb_sym _ _ _ (deep_normal_unique wfΣ hNorm hInj arg arg0).1) equal).
Qed.

Corollary structural_neutral_declarative_comparison
    (injective : DeclarativeNeutralInjectivity Σ)
    {Γ x y T n m Tx Ty sx sy} :
  structural_neutral_form n -> declarative_positive_type Σ Γ T ->
  deep_neutral Σ Γ x n Tx sx -> deep_neutral Σ Γ y m Ty sy ->
  cumulSpec0 typing Σ Γ Conv x y T -> normal_form_eqb Σ n m = true.
Proof.
  intros shape positive left right converted.
  eapply structural_neutral_agreement_comparison; [exact shape| |exact left|exact right].
  exact (declarative_neutral_injectivity injective Γ x y T positive
    (normal_derivation_neutral_whne wfΣ left)
    (normal_derivation_neutral_whne wfΣ right) converted).
Qed.

(** Weak-head type no-confusion forces the right endpoint to remain
    neutral when the left endpoint is neutral. *)
Lemma type_agreement_neutral_right {Γ pb A B} :
  deep_type_ctor_agree Σ Γ pb A B -> whne Σ Γ A -> whne Σ Γ B.
Proof.
  intros agreement neutral. destruct agreement.
  - exfalso. now eapply deep_whne_not_sort.
  - exfalso. now eapply deep_whne_not_product.
  - exfalso. now eapply deep_whne_not_ind.
  - assumption.
Qed.

Lemma deep_type_whnf_whne_certificate {Γ A n S} :
  whne Σ Γ A -> deep_type_whnf Σ Γ A n S ->
  ∑ s' U, deep_neutral Σ Γ A n (tSort s') U.
Proof.
  intros neutral cert. unfold deep_type_whnf in cert. depelim cert.
  - exfalso. now eapply deep_whne_not_sort.
  - exfalso. now eapply deep_whne_not_product.
  - exfalso. now eapply deep_whne_not_ind.
  - eexists. eexists. eassumption.
Qed.

(** Comparison of type-valued neutral spines, including reduction of their
    source types. No certified comparison contract is used. *)
Theorem structural_neutral_type_comparison_complete
    (injective : DeclarativeNeutralInjectivity Σ)
    {Γ A B n m S S' R} :
  structural_neutral_form n ->
  deep_type Σ Γ A n S -> deep_type Σ Γ B m S' ->
  cumulSpec0 typing Σ Γ Conv A B (tSort R) ->
  normal_form_eqb Σ n m = true.
Proof.
  intros shape left right converted.
  destruct (deep_type_reduction_certificate Σ Γ A _ S left)
    as [A0 [redLeft headLeft]].
  destruct (deep_type_reduction_certificate Σ Γ B _ S' right)
    as [B0 [redRight headRight]].
  pose proof (deep_type_reduct_conversion wfΣ
    (normal_ctx_bridge_refl (typing_wf_local (deep_type_has_type Σ _ _ _ _ left)))
    redLeft redRight converted) as headConv.
  destruct (deep_type_whnf_neutral_inv Γ A0 n S
    (structural_neutral_form_neutral n shape) headLeft)
    as [sA [UA [neLeft sortsLeft]]].
  pose proof (normal_derivation_neutral_whne wfΣ neLeft) as neutralLeft.
  pose proof (hInj Γ Conv A0 B0 S S' S
    (dn_whnf_ne Σ Γ A0 neutralLeft) (deep_type_red_whnf redRight)
    (normal_derivation_type_sorting Σ _ headLeft)
    (normal_derivation_type_sorting Σ _ headRight) headConv) as typeAgreement.
  pose proof (type_agreement_neutral_right typeAgreement neutralLeft) as neutralRight.
  destruct (deep_type_whnf_whne_certificate neutralRight headRight)
    as [sB [UB neRight]].
  eapply structural_neutral_declarative_comparison;
    [exact injective|exact shape|apply dpt_sort|exact neLeft|exact neRight|exact headConv].
Qed.

Corollary structural_neutral_type_comparison_iff
    (injective : DeclarativeNeutralInjectivity Σ)
    {Γ A B n m S S'} :
  structural_neutral_form n ->
  deep_type Σ Γ A n S -> deep_type Σ Γ B m S' ->
  (normal_form_eqb Σ n m = true <~>
    cumulSpec0 typing Σ Γ Conv A B (tSort S)).
Proof.
  intros shape left right. split.
  - intro equal.
    exact (normal_derivation_comparison_sound wfΣ _ left
      Γ Γ A B m S S'
      (normal_ctx_bridge_refl (typing_wf_local (deep_type_has_type Σ _ _ _ _ left)))
      left right equal).
  - exact (structural_neutral_type_comparison_complete injective shape left right).
Qed.

Corollary structural_neutral_type_chain_comparison
    (injective : DeclarativeNeutralInjectivity Σ)
    {Γ A B n m S S'} :
  structural_neutral_form n -> Chain Σ Γ A B ->
  deep_type Σ Γ A n S -> deep_type Σ Γ B m S' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros shape chain left right.
  eapply structural_neutral_type_comparison_complete;
    [exact injective|exact shape|exact left|exact right|].
  exact (PCUICComputationalNormalSound.ComputationalSoundness.chain_comparison_at_sort
    wfΣ chain (deep_type_has_type Σ _ _ _ _ left)).
Qed.

Corollary structural_neutral_inferred_type_comparison
    (injective : DeclarativeNeutralInjectivity Σ)
    {Γ t A B n m S S'} :
  structural_neutral_form n ->
  typing Σ Γ t A -> typing Σ Γ t B ->
  deep_type Σ Γ A n S -> deep_type Σ Γ B m S' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros shape typed typed' left right.
  eapply structural_neutral_type_comparison_complete;
    [exact injective|exact shape|exact left|exact right|].
  exact (PCUICComputationalNormalSound.ComputationalSoundness.chain_comparison_at_sort
    wfΣ (typing_unique wfΣ Γ t A B typed typed')
    (deep_type_has_type Σ _ _ _ _ left)).
Qed.

(** Recovering universe typing from the comparison lets the two term
    certificates keep their own, possibly different, assigned types. *)
Theorem structural_neutral_type_valued_comparison
    (injective : DeclarativeNeutralInjectivity Σ)
    {Γ t u n m A B nA mA s s' R T} :
  structural_neutral_form n -> typing Σ Γ t (tSort R) ->
  deep_normal Σ Γ t n A nA s -> deep_normal Σ Γ u m B mA s' ->
  cumulSpec0 typing Σ Γ Conv t u T -> normal_form_eqb Σ n m = true.
Proof.
  intros shape sorted left right converted.
  pose proof (conversion_retype wfΣ converted sorted) as atSort.
  destruct (deep_normal_typed_at_sort wfΣ hNorm hInj left sorted)
    as [S typeLeft].
  destruct (deep_normal_typed_at_sort wfΣ hNorm hInj right
    (cumul_typing wfΣ _ _ _ _ _ atSort).2) as [S' typeRight].
  exact (structural_neutral_type_comparison_complete injective shape typeLeft typeRight atSort).
Qed.

(** Erased proofs at different assigned propositions compare when the
    left proposition is a supported neutral spine. The proposition forms
    remain part of the comparison and are proved convertible. *)
Theorem structural_neutral_proof_comparison
    (injective : DeclarativeNeutralInjectivity Σ)
    {Γ t u A B n m nA nB s s' T} :
  structural_neutral_form nA -> Sort.is_sprop s = true ->
  deep_normal Σ Γ t n A nA s -> deep_normal Σ Γ u m B nB s' ->
  cumulSpec0 typing Σ Γ Conv t u T -> normal_form_eqb Σ n m = true.
Proof.
  intros shape proofSort left right converted.
  assert (isSProp : s = sSProp) by (destruct s; cbn in proofSort; congruence).
  subst s.
  pose proof (deep_normal_boundary Σ _ _ _ _ _ _ left) as leftType.
  pose proof (deep_normal_boundary Σ _ _ _ _ _ _ right) as rightType.
  pose proof (deep_normal_soundness Σ _ _ _ _ _ _ left) as typed.
  pose proof (deep_normal_soundness Σ _ _ _ _ _ _ right) as typed'.
  pose proof (conversion_retype wfΣ converted typed) as convertedAtA.
  pose proof (typing_unique wfΣ Γ u A B
    (cumul_typing wfΣ _ _ _ _ _ convertedAtA).2 typed') as typesChain.
  pose proof (chain_sort_indices wfΣ hNorm hInj typesChain
    (deep_type_has_type Σ _ _ _ _ leftType)
    (deep_type_has_type Σ _ _ _ _ rightType)) as sorts.
  assert (isSProp' : s' = sSProp) by (destruct s'; cbn in sorts; tauto).
  subst s'.
  rw (deep_normal_prop_form left eq_refl) (deep_normal_prop_form right eq_refl).
  cbn [normal_form_eqb].
  exact (structural_neutral_type_chain_comparison injective shape typesChain leftType rightType).
Qed.

(** General comparison completeness compares neutral type values too.
    Normalization provides term certificates at their common universe;
    determinism identifies their forms with the supplied neutral forms. *)
Theorem certified_neutral_universe_comparison_of_completeness
    (complete : @DeepNormalComparisonComplete cf Σ)
    {Γ x y r n m Tx Ty sx sy} :
  whne Σ Γ x -> whne Σ Γ y ->
  cumulSpec0 typing Σ Γ Conv x y (tSort r) ->
  deep_neutral Σ Γ x n Tx sx -> deep_neutral Σ Γ y m Ty sy ->
  normal_form_eqb Σ n m = true.
Proof.
  intros neutral neutral' converted left right.
  destruct (cumul_typing wfΣ _ _ _ _ _ converted) as [typed typed'].
  pose proof (type_Sort Σ Γ r (typing_wf_local typed)
    (typing_wf_sort wfΣ typed)) as sorted.
  destruct (@deep_type_normalization_in cf Σ hNorm Γ x (tSort r) (Sort.super r)
    typed sorted) as [nS [n' termLeft]].
  destruct (@deep_type_normalization_in cf Σ hNorm Γ y (tSort r) (Sort.super r)
    typed' sorted) as [mS [m' termRight]].
  destruct (deep_type_whne_certificate neutral (deep_normal_sort_type wfΣ termLeft))
    as [T [S neutralLeft]].
  destruct (deep_type_whne_certificate neutral' (deep_normal_sort_type wfΣ termRight))
    as [T' [S' neutralRight]].
  pose proof (normal_derivation_determinism wfΣ hNorm hInj _ left _ _ _ neutralLeft).1 as en.
  pose proof (normal_derivation_determinism wfΣ hNorm hInj _ right _ _ _ neutralRight).1 as em.
  pose proof (complete _ _ _ _ _ _ _ _ _ _ termLeft termRight converted) as compared.
  eapply normal_form_eqb_trans; [exact en|].
  eapply normal_form_eqb_trans; [exact compared|].
  now apply normal_form_eqb_sym.
Qed.

Theorem certified_neutral_app_comparison_of_completeness
    (complete : @DeepNormalComparisonComplete cf Σ) :
  CertifiedNeutralAppComparison Σ.
Proof.
  intros Γ x y r n m Tx Ty sx sy app app' neutral neutral' converted
    left right relevant relevant'.
  exact (certified_neutral_universe_comparison_of_completeness complete
    neutral neutral' converted left right).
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
