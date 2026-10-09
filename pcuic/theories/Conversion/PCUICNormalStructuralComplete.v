(* Distributed under the terms of the MIT license. *)
(** * Structural completeness for sorts, products, and inductives without arguments

    This fragment compares certified type forms using declarative constructor
    injectivity. Codomains are compared across convertible binder contexts.
    The proof does not use a certified comparison completeness assumption. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICClosedTyp PCUICContextConversionTyp
  PCUICAnnotatedTypingUnique PCUICConversionChain.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalSound PCUICNormalFormEquality.
From MetaRocq.PCUIC.Conversion Require PCUICComputationalNormalSound.
From Stdlib Require Import ssreflect ssrbool.
Import TypingCertificates.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Inductive structural_type_form : normal_form -> Type :=
| stf_sort s : structural_type_form (nfSort s)
| stf_prod r sa sb nA nB :
    structural_type_form nA -> structural_type_form nB ->
    structural_type_form (nfProd r sa sb nA nB)
| stf_ind i u : structural_type_form (nfInd i (normal_instance u) nfNil).
Derive Signature for structural_type_form.

(** Recognize the fragment directly from a computed form. *)
Fixpoint structural_type_formb (n : normal_form) : bool :=
  match n with
  | nfSort _ => true
  | nfProd _ _ _ nA nB => structural_type_formb nA && structural_type_formb nB
  | nfInd _ u nfNil =>
      match read_normal_instance u with Some _ => true | None => false end
  | _ => false
  end.

Lemma structural_type_formb_sound n :
  structural_type_formb n = true -> structural_type_form n.
Proof.
  induction n; cbn [structural_type_formb]; try discriminate.
  - intros _. constructor.
  - move/andP => [domain codomain]. constructor; auto.
  - destruct n2; try discriminate.
    destruct (read_normal_instance n1) as [u|] eqn:instance; try discriminate.
    intros _. pose proof (read_normal_instance_decode _ _ instance) as ->.
    constructor.
Qed.

Lemma normal_ctx_data_eq_sym {Γ Δ} :
  normal_ctx_data_eq Γ Δ -> normal_ctx_data_eq Δ Γ.
Proof.
  intro data. induction data.
  - constructor.
  - constructor; [destruct r; split; symmetry; assumption|exact IHdata].
Qed.

Section StructuralCompleteness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hInj : Property1 Σ).

(** Context bridges also transport in the opposite direction when the
    target context is well formed. *)
Lemma normal_ctx_bridge_typing_reverse {Γ Δ t T} :
  normal_ctx_bridge Σ Γ Δ -> wf_local Σ Δ ->
  typing Σ Γ t T -> typing Σ Δ t T.
Proof.
  intros [Ξ [[conv wfΓ] [data wfΞ]]] wfΔ typed.
  pose proof (normal_ctx_data_eq_sym data) as data'.
  apply (normal_ctx_data_eq_typing wfΣ data' wfΔ).
  exact (context_conversion_typing (conv_ctx_sym wfΓ wfΞ conv) wfΞ typed).
Qed.

Lemma normal_ctx_bridge_cumul_reverse {Γ Δ pb t u T} :
  normal_ctx_bridge Σ Γ Δ -> wf_local Σ Δ ->
  cumulSpec0 typing Σ Γ pb t u T -> cumulSpec0 typing Σ Δ pb t u T.
Proof.
  intros [Ξ [[conv wfΓ] [data wfΞ]]] wfΔ converted.
  pose proof (normal_ctx_data_eq_sym data) as data'.
  apply (normal_ctx_data_eq_cumul wfΣ data' wfΔ).
  exact (context_conversion_cumulSpec0 (conv_ctx_sym wfΓ wfΞ conv) wfΞ converted).
Qed.

(** Read the declarative conversion at the weak-head representatives carried
    by the certificates, including certificates in different contexts. *)
Lemma deep_type_reduct_conversion {Γ Δ A A0 B B0 S S' R} :
  normal_ctx_bridge Σ Γ Δ ->
  deep_red_type Σ Γ A A0 S -> deep_red_type Σ Δ B B0 S' ->
  cumulSpec0 typing Σ Γ Conv A B (tSort R) ->
  cumulSpec0 typing Σ Γ Conv A0 B0 (tSort S).
Proof.
  intros bridge left right converted.
  destruct (normal_derivation_atom_sound wfΣ _ left) as [sorted cLeft].
  destruct (normal_derivation_atom_sound wfΣ _ right) as [_ cRight].
  pose proof (conversion_retype wfΣ converted sorted) as cAB.
  pose proof (normal_ctx_bridge_cumul wfΣ bridge cRight) as cRightΓ.
  pose proof (conversion_retype wfΣ cRightΓ
    (cumul_typing wfΣ _ _ _ _ _ cAB).2) as cBB0.
  eapply cumul_Trans.
  - exact (typing_closed_context sorted).
  - apply cumul_Sym. exact cLeft.
  - eapply cumul_Trans; [exact (typing_closed_context sorted)|exact cAB|exact cBB0].
Qed.

Lemma deep_type_whnf_sort_source {Γ T s S} :
  deep_type_whnf Σ Γ T (nfSort s) S -> T = tSort s.
Proof.
  intro cert. unfold deep_type_whnf in cert. depelim cert; try discriminate; try congruence.
  exfalso. pose proof (normal_derivation_neutral_nf Σ _ cert2) as neutral.
  discriminate neutral.
Qed.

Lemma deep_type_whnf_structural_head {Γ T n S} :
  structural_type_form n -> deep_type_whnf Σ Γ T n S ->
  forall Δ, whnf Σ Δ T.
Proof.
  intros shape cert Δ. destruct shape.
  - pose proof (deep_type_whnf_sort_source cert) as ->. apply dn_whnf_sort.
  - destruct (deep_type_whnf_product_inv _ _ _ _ _ _ _ _ cert)
      as (na & A & B & node & rest).
    subst T. apply dn_whnf_prod.
  - destruct (deep_type_whnf_ind_inv _ _ _ _ _ _ cert)
      as (u0 & args & md & id & node & rest).
    subst T. apply dn_whnf_ind.
Qed.

Lemma deep_type_red_whnf {Γ A A0 S} :
  deep_red_type Σ Γ A A0 S -> whnf Σ Γ A0.
Proof. intro cert. unfold deep_red_type in cert. depelim cert. assumption. Qed.

Lemma deep_type_whnf_sort_form {Γ s m S} :
  deep_type_whnf Σ Γ (tSort s) m S -> m = nfSort s.
Proof.
  intro cert. unfold deep_type_whnf in cert. depelim cert; [reflexivity|].
  exfalso. eapply deep_whne_not_sort; eassumption.
Qed.

Lemma deep_type_whnf_product_parts {Γ na sa sb A B m S} :
  deep_type_whnf Σ Γ (tProd na sa sb A B) m S ->
  ∑ nA nB, m = nfProd na.(binder_relevance) sa sb nA nB ×
    deep_type Σ Γ A nA sa × deep_type Σ (Γ ,, vass na sa A) B nB sb.
Proof.
  intro cert. unfold deep_type_whnf in cert. depelim cert.
  - eexists. eexists. split; [reflexivity|]. split; eassumption.
  - exfalso. eapply deep_whne_not_product; eassumption.
Qed.

Lemma deep_sort_agreement_left {Γ pb s B} :
  deep_type_ctor_agree Σ Γ pb (tSort s) B ->
  ∑ s', B = tSort s' × compare_sort Σ pb s s'.
Proof.
  intro agreement. depelim agreement.
  - exists s'. split; [reflexivity|assumption].
  - exfalso. eapply deep_whne_not_sort; eassumption.
Qed.

Definition args_nil_source (j : normalization_judgment) : Type :=
  match j with nj_args _ args _ n => n = nfNil -> args = [] | _ => unit end.

Lemma certified_args_nil_source j (cert : certified_derivation Σ j) :
  args_nil_source j.
Proof.
  induction cert; cbn [args_nil_source] in *; try exact tt.
  - intros _. reflexivity.
  - intro impossible. discriminate impossible.
  - exact IHcert.
Qed.

Lemma deep_type_whnf_ind_parts {Γ i u args m S} :
  deep_type_whnf Σ Γ (tInd i u args) m S ->
  ∑ nargs md id, m = nfInd i (normal_instance u) nargs ×
    deep_args Σ Γ args (List.rev (ind_telescope md id u)) nargs.
Proof.
  intro cert. unfold deep_type_whnf in cert. depelim cert.
  - eexists. eexists. eexists. split; [reflexivity|eassumption].
  - exfalso. eapply deep_whne_not_ind; eassumption.
Qed.

Theorem structural_type_comparison_complete n :
  structural_type_form n ->
  forall Γ Δ A B m S S' R,
    normal_ctx_bridge Σ Γ Δ ->
    deep_type Σ Γ A n S -> deep_type Σ Δ B m S' ->
    cumulSpec0 typing Σ Γ Conv A B (tSort R) ->
    normal_form_eqb Σ n m = true.
Proof.
  intro shape. induction shape as [s|r sa sb nA nB dom IHdom cod IHcod|i u].
  - intros Γ Δ A B m S S' R bridge left right converted.
    destruct (deep_type_reduction_certificate Σ Γ A _ S left) as [A0 [redLeft headLeft]].
    destruct (deep_type_reduction_certificate Σ Δ B _ S' right) as [B0 [redRight headRight]].
    pose proof (deep_type_reduct_conversion bridge redLeft redRight converted) as headConv.
    pose proof (typing_wf_local (deep_type_has_type Σ _ _ _ _ right)) as wfΔ.
    pose proof (hInj Δ Conv A0 B0 S S' S
      (deep_type_whnf_structural_head (stf_sort s) headLeft Δ)
      (deep_type_red_whnf redRight)
      (normal_ctx_bridge_typing_reverse bridge wfΔ
        (normal_derivation_type_sorting Σ _ headLeft))
      (normal_derivation_type_sorting Σ _ headRight)
      (normal_ctx_bridge_cumul_reverse bridge wfΔ headConv)) as agreement.
    pose proof (deep_type_whnf_sort_source headLeft) as ->.
    destruct (deep_sort_agreement_left agreement) as [s' [node sorts]].
    subst B0. pose proof (deep_type_whnf_sort_form headRight) as ->.
    cbn [normal_form_eqb]. apply normal_sort_eqb_spec. exact sorts.
  - intros Γ Δ A B m S S' R bridge left right converted.
    destruct (deep_type_reduction_certificate Σ Γ A _ S left) as [A0 [redLeft headLeft]].
    destruct (deep_type_reduction_certificate Σ Δ B _ S' right) as [B0 [redRight headRight]].
    pose proof (deep_type_reduct_conversion bridge redLeft redRight converted) as headConv.
    pose proof (typing_wf_local (deep_type_has_type Σ _ _ _ _ right)) as wfΔ.
    pose proof (hInj Δ Conv A0 B0 S S' S
      (deep_type_whnf_structural_head (stf_prod r sa sb nA nB dom cod) headLeft Δ)
      (deep_type_red_whnf redRight)
      (normal_ctx_bridge_typing_reverse bridge wfΔ
        (normal_derivation_type_sorting Σ _ headLeft))
      (normal_derivation_type_sorting Σ _ headRight)
      (normal_ctx_bridge_cumul_reverse bridge wfΔ headConv)) as agreementΔ.
    destruct (deep_type_whnf_product_inv _ _ _ _ _ _ _ _ headLeft)
      as (na & X & Y & node & rel & sorted & sortEq & domain & codomain).
    subst A0.
    destruct (deep_product_agreement_left agreementΔ)
      as (na' & sa' & sb' & X' & Y' & node' & rest).
    subst B0.
    pose proof (hInj Γ Conv _ _ S S' S
      (dn_whnf_prod Σ Γ na sa sb X Y)
      (dn_whnf_prod Σ Γ na' sa' sb' X' Y') sorted
      (normal_ctx_bridge_typing wfΣ bridge
        (normal_derivation_type_sorting Σ _ headRight)) headConv) as agreement.
    destruct (deep_type_whnf_product_parts headRight)
      as (mA & mB & shape' & domain' & codomain').
    subst m.
    destruct (deep_product_agreement agreement)
      as [binders [domainSort [domainWf [codomainSort [codomainWf [domains codomains]]]]]].
    assert (equalDomainSort : normal_sort_eqb Σ sa sa' = true).
    { apply normal_sort_eqb_spec. exact domainSort. }
    assert (equalCodomainSort : normal_sort_eqb Σ sb sb' = true).
    { apply normal_sort_eqb_spec. exact codomainSort. }
    assert (equalBinder : (r == na'.(binder_relevance)) = true).
    { rewrite <- rel. unfold eq_binder_annot in binders.
      now rw binders eqb_refl. }
    pose proof (IHdom Γ Δ X X' mA sa sa' sa bridge
      domain domain' (sconv_conv domains)) as domainEqual.
    pose proof (normal_ctx_bridge_vass wfΣ bridge
      (typing_wf_local (deep_type_has_type Σ _ _ _ _ codomain))
      (typing_wf_local (deep_type_has_type Σ _ _ _ _ codomain'))
      binders (sconv_conv domains) equalDomainSort) as codomainBridge.
    pose proof (IHcod _ _ Y Y' mB sb sb' sb codomainBridge
      codomain codomain' (sconv_conv codomains)) as codomainEqual.
    cbn [normal_form_eqb].
    now rw equalBinder equalDomainSort equalCodomainSort domainEqual codomainEqual.
  - intros Γ Δ A B m S S' R bridge left right converted.
    destruct (deep_type_reduction_certificate Σ Γ A _ S left) as [A0 [redLeft headLeft]].
    destruct (deep_type_reduction_certificate Σ Δ B _ S' right) as [B0 [redRight headRight]].
    pose proof (deep_type_reduct_conversion bridge redLeft redRight converted) as headConv.
    pose proof (typing_wf_local (deep_type_has_type Σ _ _ _ _ right)) as wfΔ.
    pose proof (hInj Δ Conv A0 B0 S S' S
      (deep_type_whnf_structural_head (stf_ind i u) headLeft Δ)
      (deep_type_red_whnf redRight)
      (normal_ctx_bridge_typing_reverse bridge wfΔ
        (normal_derivation_type_sorting Σ _ headLeft))
      (normal_derivation_type_sorting Σ _ headRight)
      (normal_ctx_bridge_cumul_reverse bridge wfΔ headConv)) as agreement.
    destruct (deep_type_whnf_ind_inv _ _ _ _ _ _ headLeft)
      as (u0 & args & md & id & node & instance & rest).
    pose proof (normal_instance_injective _ _ (eq_sym instance)) as sameInstance.
    subst u0 A0.
    destruct rest as [declared [sorted [sortEq arguments]]].
    pose proof (certified_args_nil_source _ arguments eq_refl) as ->.
    destruct (deep_ind_agreement_left agreement)
      as (u' & args' & md' & id' & node' & declared' & inst & inst' & instances & arguments').
    pose proof (cumul_ctx_inst_nil_inv arguments' eq_refl) as ->.
    subst B0.
    destruct (deep_type_whnf_ind_parts headRight)
      as (nargs & md0 & id0 & shape' & argumentForms).
    subst m. pose proof (deep_args_nil_form Σ _ _ _ argumentForms) as ->.
    cbn [normal_form_eqb]. rw eqb_refl /= andb_true_r.
    apply normal_instance_eqb_spec. exact instances.

Qed.

Corollary structural_type_comparison_iff {Γ Δ A B n m S S'} :
  structural_type_form n -> normal_ctx_bridge Σ Γ Δ ->
  deep_type Σ Γ A n S -> deep_type Σ Δ B m S' ->
  (normal_form_eqb Σ n m = true <~>
    cumulSpec0 typing Σ Γ Conv A B (tSort S)).
Proof.
  intros shape bridge left right. split.
  - intro equal.
    exact (normal_derivation_comparison_sound wfΣ _ left
      Γ Δ A B m S S' bridge left right equal).
  - intro converted.
    exact (structural_type_comparison_complete _ shape _ _ _ _ _ _ _ _
      bridge left right converted).
Qed.

Corollary structural_type_chain_comparison {Γ A B n m S S'} :
  structural_type_form n -> Chain Σ Γ A B ->
  deep_type Σ Γ A n S -> deep_type Σ Γ B m S' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros shape chain left right.
  eapply structural_type_comparison_complete.
  - exact shape.
  - exact (normal_ctx_bridge_refl
      (typing_wf_local (deep_type_has_type Σ _ _ _ _ left))).
  - exact left.
  - exact right.
  - exact (PCUICComputationalNormalSound.ComputationalSoundness.chain_comparison_at_sort
      wfΣ chain (deep_type_has_type Σ _ _ _ _ left)).
Qed.

(** Inferred and stored types of one term are declaratively convertible by
    typing uniqueness. A structural stored form therefore compares with any
    certified inferred cache, without a comparison completeness contract. *)
Corollary structural_inferred_type_comparison {Γ t A B n m S S'} :
  structural_type_form n ->
  typing Σ Γ t A -> typing Σ Γ t B ->
  deep_type Σ Γ A n S -> deep_type Σ Γ B m S' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros shape typed typed' left right.
  eapply structural_type_comparison_complete.
  - exact shape.
  - exact (normal_ctx_bridge_refl (typing_wf_local typed)).
  - exact left.
  - exact right.
  - exact (PCUICComputationalNormalSound.ComputationalSoundness.typing_types_comparison
      wfΣ typed typed' (deep_type_has_type Σ _ _ _ _ left)).
Qed.

End StructuralCompleteness.
