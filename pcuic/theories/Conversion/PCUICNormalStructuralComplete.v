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
  PCUICNormalInjectivity PCUICNormalSound PCUICNormalSoundVariance PCUICNormalFormEquality.
From MetaRocq.PCUIC.Conversion Require PCUICComputationalNormalSound.
From MetaRocq.PCUIC.Conversion Require Import PCUICChainCollapse PCUICNormalRenaming.
From Stdlib Require Import ssreflect ssrbool Lia Arith.Wf_nat.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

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
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ).

(** Context bridges also transport in the opposite direction when the
    target context is well formed. *)
Lemma normal_ctx_bridge_typing_reverse {Γ Δ t T} :
  normal_ctx_bridge Σ Γ Δ -> wf_local Σ Δ ->
  typing Σ Γ t T -> typing Σ Δ t T.
Proof.
  intros [Ξ [[_ [[_ [back _]] wfΓ]] [data wfΞ]]] wfΔ typed.
  pose proof (normal_ctx_data_eq_sym data) as data'.
  apply (normal_ctx_data_eq_typing wfΣ data' wfΔ).
  exact (back [] t T typed).
Qed.

Lemma normal_ctx_bridge_conv_reverse {Γ Δ  t u T} :
  normal_ctx_bridge Σ Γ Δ -> wf_local Σ Δ ->
  convSpec0 typing Σ Γ  t u T -> convSpec0 typing Σ Δ  t u T.
Proof.
  intros [Ξ [[_ [[_ [_ back]] wfΓ]] [data wfΞ]]] wfΔ converted.
  pose proof (normal_ctx_data_eq_sym data) as data'.
  apply (normal_ctx_data_eq_conv wfΣ data' wfΔ).
  exact (back []  t u T converted).
Qed.

(** Read the declarative conversion at the weak-head representatives carried
    by the certificates, including certificates in different contexts. *)
Lemma deep_type_reduct_conversion {Γ Δ A A0 B B0 S S' R} :
  normal_ctx_bridge Σ Γ Δ ->
  deep_red_type Σ Γ A A0 S -> deep_red_type Σ Δ B B0 S' ->
  convSpec0 typing Σ Γ  A B (tSort R) ->
  convSpec0 typing Σ Γ  A0 B0 (tSort S).
Proof.
  intros bridge left right converted.
  destruct (normal_derivation_atom_sound wfΣ _ left) as [sorted cLeft].
  destruct (normal_derivation_atom_sound wfΣ _ right) as [_ cRight].
  pose proof (conversion_retype wfΣ converted sorted) as cAB.
  pose proof (normal_ctx_bridge_conv wfΣ bridge cRight) as cRightΓ.
  pose proof (conversion_retype wfΣ cRightΓ
    (conv_typing wfΣ _  _ _ _ cAB).2) as cBB0.
  eapply conv_Trans.
  - exact (typing_closed_context sorted).
  - apply conv_Sym. exact cLeft.
  - eapply conv_Trans; [exact (typing_closed_context sorted)|exact cAB|exact cBB0].
Qed.

Lemma deep_type_whnf_sort_source {Γ T s S} :
  deep_type_whnf Σ Γ T (nfSort s) S -> T = tSort s.
Proof.
  intro cert. unfold deep_type_whnf in cert. depelim cert; try discriminate; try congruence; try nf_up_absurd.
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

Lemma deep_sort_agreement_left {Γ  s B} :
  deep_type_ctor_agree Σ Γ  (tSort s) B ->
  ∑ s', B = tSort s' × eq_sort Σ  s s'.
Proof.
  intro agreement. depelim agreement.
  - exists s'. split; [reflexivity|assumption].
  - exfalso. eapply deep_whne_not_sort; eassumption.
  - match goal with h : lift_pair _ _ _ _ |- _ => depelim h end.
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

(** A node whose form is a core form is not a node of a movable cumulative
    block. *)
Lemma deep_type_whnf_core_not_var {Γ Δ A n S Y} :
  nf_el_core n = true -> deep_type_whnf Σ Γ A n S -> var_nodes (Σ := Σ) Δ A Y -> False.
Proof using wfΣ.
  intros core cert (i & u & u' & args & args' & md & id & v & e & _ & hd & hv & _).
  subst A. unfold deep_type_whnf in cert. depelim cert.
  - match goal with hd' : declared_inductive _ _ ?md' ?id' |- _ =>
      lazymatch md' with md => fail | _ =>
      pose proof hd as hdg; pose proof hd' as hdg' end end.
    unshelve eapply declared_inductive_to_gen in hdg, hdg'; tea.
    destruct (PCUICGlobalEnv.declared_inductive_inj hdg hdg') as [hmd hid]. subst. congruence.
  - discriminate core.
  - eapply deep_whne_not_ind; eassumption.
Qed.

(** The variance status of the block a node form was read from. *)
Lemma deep_type_whnf_ind_var {Γ i u args m S} :
  deep_type_whnf Σ Γ (tInd i u args) m S ->
  ∑ md id, declared_inductive Σ i md id ×
    match m with
    | nfInd _ _ _ => ind_var i md id = None
    | nfIndV _ _ _ _ => ∑ v, ind_var i md id = Some v
    | _ => False
    end.
Proof.
  intro cert. unfold deep_type_whnf in cert. depelim cert.
  - eexists. eexists. split; [eassumption|assumption].
  - eexists. eexists. split; [eassumption|]. eexists. eassumption.
  - exfalso. eapply deep_whne_not_ind; eassumption.
Qed.

Lemma deep_type_whnf_ind_parts {Γ i u args m S} md0 id0 :
  declared_inductive Σ i md0 id0 -> ind_var i md0 id0 = None ->
  deep_type_whnf Σ Γ (tInd i u args) m S ->
  ∑ nargs md id, m = nfInd i (normal_instance u) nargs ×
    deep_args Σ Γ args (List.rev (ind_telescope md id u)) nargs.
Proof.
  intros hd0 hv0 cert. unfold deep_type_whnf in cert. depelim cert.
  - eexists. eexists. eexists. split; [reflexivity|eassumption].
  - exfalso.
    match goal with hd : declared_inductive _ _ ?md ?id |- _ =>
      lazymatch md with md0 => fail | _ =>
      pose proof hd0 as hdg; pose proof hd as hdg' end end.
    unshelve eapply declared_inductive_to_gen in hdg, hdg'; tea.
    destruct (PCUICGlobalEnv.declared_inductive_inj hdg hdg') as [hmd hid]. subst. congruence.
  - exfalso. eapply deep_whne_not_ind; eassumption.
Qed.

(** The core structural forms (sorts and argument-free inductives) compare
    strictly along a conversion; products go through the chain comparison
    below, since their codomains are only related up to lifts. *)
Lemma structural_core_comparison_complete n :
  structural_type_form n -> nf_el_core n = true ->
  forall Γ Δ A B m S S' R,
    normal_ctx_bridge Σ Γ Δ ->
    deep_type Σ Γ A n S -> deep_type Σ Δ B m S' ->
    convSpec0 typing Σ Γ  A B (tSort R) ->
    normal_form_eqb Σ n m = true.
Proof.
  intros shape core. destruct shape as [s|r sa sb nA nB dom cod|i u].
  - intros Γ Δ A B m S S' R bridge left right converted.
    destruct (deep_type_reduction_certificate Σ Γ A _ S left) as [A0 [redLeft headLeft]].
    destruct (deep_type_reduction_certificate Σ Δ B _ S' right) as [B0 [redRight headRight]].
    pose proof (deep_type_reduct_conversion bridge redLeft redRight converted) as headConv.
    pose proof (typing_wf_local (deep_type_has_type Σ _ _ _ _ right)) as wfΔ.
    pose proof (hInj Δ  A0 B0 S S' S
      (deep_type_whnf_structural_head (stf_sort s) headLeft Δ)
      (deep_type_red_whnf redRight)
      (normal_ctx_bridge_typing_reverse bridge wfΔ
        (normal_derivation_type_sorting Σ _ headLeft))
      (normal_derivation_type_sorting Σ _ headRight)
      (normal_ctx_bridge_conv_reverse bridge wfΔ headConv)) as agreement.
    pose proof (deep_type_whnf_sort_source headLeft) as ->.
    destruct (deep_sort_agreement_left agreement) as [s' [node sorts]].
    subst B0. pose proof (deep_type_whnf_sort_form headRight) as ->.
    cbn [normal_form_eqb]. apply normal_sort_eqb_spec. exact sorts.
  - discriminate core.
  - intros Γ Δ A B m S S' R bridge left right converted.
    destruct (deep_type_reduction_certificate Σ Γ A _ S left) as [A0 [redLeft headLeft]].
    destruct (deep_type_reduction_certificate Σ Δ B _ S' right) as [B0 [redRight headRight]].
    pose proof (deep_type_reduct_conversion bridge redLeft redRight converted) as headConv.
    pose proof (typing_wf_local (deep_type_has_type Σ _ _ _ _ right)) as wfΔ.
    pose proof (hInj Δ  A0 B0 S S' S
      (deep_type_whnf_structural_head (stf_ind i u) headLeft Δ)
      (deep_type_red_whnf redRight)
      (normal_ctx_bridge_typing_reverse bridge wfΔ
        (normal_derivation_type_sorting Σ _ headLeft))
      (normal_derivation_type_sorting Σ _ headRight)
      (normal_ctx_bridge_conv_reverse bridge wfΔ headConv)) as agreement.
    destruct (deep_type_whnf_ind_inv _ _ _ _ _ _ headLeft)
      as (u0 & args & md & id & node & instance & rest).
    pose proof (normal_instance_injective _ _ (eq_sym instance)) as sameInstance.
    subst u0 A0.
    destruct rest as [declared [sorted [sortEq arguments]]].
    pose proof (certified_args_nil_source _ arguments eq_refl) as ->.
    destruct (deep_type_whnf_ind_var headLeft) as (mdL & idL & declaredL & varianceL).
    destruct (deep_ind_agreement_left agreement)
      as [(u' & args' & md' & id' & node' & declared' & inst & inst' & instances & arguments')
         |(u' & args' & md' & id' & v & declared' & variance' & _)].
    2:{ exfalso. pose proof declaredL as hdg. pose proof declared' as hdg'.
        unshelve eapply declared_inductive_to_gen in hdg, hdg'; tea.
        destruct (PCUICGlobalEnv.declared_inductive_inj hdg hdg') as [hmd hid]. subst.
        cbn in varianceL. congruence. }
    pose proof (conv_ctx_inst_nil_inv arguments' eq_refl) as ->.
    subst B0.
    destruct (deep_type_whnf_ind_parts _ _ declaredL varianceL headRight)
      as (nargs & md0 & id0 & shape' & argumentForms).
    subst m. pose proof (deep_args_nil_form Σ _ _ _ argumentForms) as ->.
    cbn [normal_form_eqb]. rw eqb_refl /= andb_true_r.
    apply normal_instance_eqb_spec. exact instances.

Qed.

Lemma chain_bridge_reverse {Γ Δ X Z} :
  normal_ctx_bridge Σ Γ Δ -> wf_local Σ Δ -> Chain Σ Γ X Z -> Chain Σ Δ X Z.
Proof.
  intros bridge wfΔ ch.
  induction ch as [X|X Y Z [s st] ch IH|X s s' Z h w l ch IH|X s s' Z h w l ch IH].
  - apply chain_nil.
  - eapply chain_cons; [|exact IH]. exists s.
    exact (normal_ctx_bridge_conv_reverse bridge wfΔ st).
  - exact (chain_raise (normal_ctx_bridge_typing_reverse bridge wfΔ h) w l IH).
  - exact (chain_lower (normal_ctx_bridge_typing_reverse bridge wfΔ h) w l IH).
Qed.

(** A chain between two types is a chain between their weak-head reducts,
    including reducts certified in a bridged context. *)
Lemma chain_reducts {Γ Δ A A0 B B0 S S'} :
  normal_ctx_bridge Σ Γ Δ ->
  deep_red_type Σ Γ A A0 S -> deep_red_type Σ Δ B B0 S' ->
  Chain Σ Γ A B -> Chain Σ Γ A0 B0.
Proof.
  intros bridge left right ch.
  destruct (normal_derivation_atom_sound wfΣ _ left) as [_ cLeft].
  destruct (normal_derivation_atom_sound wfΣ _ right) as [_ cRight].
  eapply chain_cons; [exists S; exact (conv_Sym typing Σ Γ  _ _ _ cLeft)|].
  eapply chain_snoc; [exact ch|].
  exists S'. exact (normal_ctx_bridge_conv wfΣ bridge cRight).
Qed.

(** A weak-head normal type chain related to a product is a product, even
    when its normality is certified across a bridge: the chain collapses in
    the target context, where the product is normal too. *)
Lemma chain_product_right {Γ Δ na sa sb A B T S} :
  normal_ctx_bridge Σ Γ Δ -> wf_local Σ Δ ->
  typing Σ Γ (tProd na sa sb A B) (tSort S) -> whnf Σ Δ T ->
  Chain Σ Γ (tProd na sa sb A B) T ->
  ∑ na' sa' sb' A' B', T = tProd na' sa' sb' A' B'.
Proof.
  intros bridge wfΔ sorted wT ch.
  pose proof (chain_lagree wfΣ hNorm hInj
    (normal_ctx_bridge_typing_reverse bridge wfΔ sorted)
    (dn_whnf_prod _ _ _ _ _ _ _) wT (chain_bridge_reverse bridge wfΔ ch)) as la.
  depelim la; [do 5 eexists; reflexivity|discriminate|].
  match goal with h : lift_core (tProd _ _ _ _ _) = tInd _ _ _ |- _ =>
    cbn in h; discriminate h end.
Qed.

(** Raising a type is a chain of lift steps. *)
Lemma raises_chain {Γ A B Z} :
  raises Σ Γ A B -> Chain Σ Γ B Z -> Chain Σ Γ A Z.
Proof.
  induction 1; intro ch; [exact ch|].
  apply IHX. exact (chain_raise t w l ch).
Qed.

(** A chain from a lift-free non-product type to a weak head normal form
    converts the source to the lift core of the target, which is itself a
    sorted weak head normal form, or the two are nodes of a movable
    cumulative block (TO_REVIEW note 128). *)
Lemma chain_core_right {Δ X T S S'} :
  typing Σ Δ X (tSort S) -> whnf Σ Δ X -> is_prod X = false -> lift_core X = X ->
  typing Σ Δ T (tSort S') -> whnf Σ Δ T -> Chain Σ Δ X T ->
  (∑ r R, typing Σ Δ (lift_core T) (tSort R) × whnf Σ Δ (lift_core T) ×
    convSpec0 typing Σ Δ  X (lift_core T) (tSort r)) +
  var_nodes (Σ := Σ) Δ X (lift_core T).
Proof.
  intros tX wX notProd coreX tT wT ch.
  pose proof (chain_lagree wfΣ hNorm hInj tX wX wT ch) as la.
  depelim la; [cbn in notProd; discriminate notProd| |].
  2:{ right. rw coreX in e.
      exists i, u, u', args, args', mdecl, idecl, v.
      exact (e, (e0, (d, (e1, (c, i0))))). }
  left.
  match goal with hc : convSpec0 _ _ _  (lift_core _) _ (tSort _) |- _ =>
    rw coreX in hc; rename hc into coreConv end.
  match goal with |- context [lift_core ?V] => destruct V end;
    cbn [lift_core] in coreConv |- *;
    try (eexists _, _; repeat split; eassumption).
  destruct (PCUICConversionBoundary.inversion_tUp tT) as [hA [_ _]].
  destruct (certified_whnf_up_body Σ _ _ _ _ wT) as [wA _].
  eexists _, _. repeat split; eassumption.
Qed.

(** ** Completeness of the lift-erasing type comparison

    A chain between two types, whose derivations may lie at different
    sorts, gives the lift-erasing comparison [normal_type_el_eqb]
    (TO_REVIEW 1.12, note 20). The lemma is parameterized by a predicate on
    the left form, closed under the lift body and the product parts, with
    two oracles for the core forms reached after erasing lifts: weak-head
    transport across the bridge and the strict comparison. *)

Lemma deep_type_whnf_core_not_prod {Γ A n S} :
  nf_el_core n = true -> deep_type_whnf Σ Γ A n S -> is_prod A = false.
Proof.
  intros core cert. unfold deep_type_whnf in cert.
  depelim cert; cbn in core; try discriminate core; try reflexivity.
  destruct A; try reflexivity. exfalso. eapply deep_whne_not_product; eassumption.
Qed.

Lemma deep_type_whnf_not_up {Γ A n S} :
  (forall s0 s1 n', n <> nfUp s0 s1 n') -> nf_is_indV n = false ->
  deep_type_whnf Σ Γ A n S ->
  lift_core A = A.
Proof.
  intros notUp notV cert. unfold deep_type_whnf in cert. depelim cert; try reflexivity.
  - destruct A; try reflexivity. exfalso. eapply certified_whne_not_up; eassumption.
  - exfalso. destruct nA; cbn in notV; try discriminate notV.
    all: eapply notUp; reflexivity.
Qed.

Lemma deep_type_whnf_up_parts {Γ s s' A m S} :
  deep_type_whnf Σ Γ (tUp s s' A) m S ->
  ∑ nA, (m = nf_up s s' nA) × deep_type_whnf Σ Γ A nA s.
Proof.
  intros cert. unfold deep_type_whnf in cert. depelim cert.
  all: try (exfalso; eapply certified_whne_not_up; eassumption).
  eexists. split; [reflexivity|eassumption].
Qed.

(** A type whose form is that of a node of a movable cumulative block is
    such a node, possibly under one stuck lift. *)
Lemma deep_type_whnf_indV_node {Γ B i s mi ma S} :
  deep_type_whnf Σ Γ B (nfIndV i s mi ma) S ->
  (forall s0 s1 A, B <> tUp s0 s1 A) ->
  ∑ u args md id v, (B = tInd i u args) × declared_inductive Σ i md id ×
    (ind_var i md id = Some v).
Proof.
  intros cert notUp. unfold deep_type_whnf in cert.
  remember (nfIndV i s mi ma) as m eqn:em. depelim cert; try discriminate em.
  all: try (exfalso; eapply notUp; reflexivity).
  - injection em as -> _ _ _. do 5 eexists. split; [reflexivity|]. split; eassumption.
  - exfalso.
    match goal with H : certified_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (normal_derivation_neutral_nf _ _ H) as hf end.
    rewrite em in hf. cbn in hf. discriminate hf.
Qed.

Lemma normal_form_up_cases (m : normal_form) :
  (∑ s0 s1 m', m = nfUp s0 s1 m') +
  ((forall s0 s1 m', m <> nfUp s0 s1 m') × nf_strip_up m = m ×
   forall S0, nf_core_sort S0 m = S0).
Proof.
  destruct m; try (right; split; [intros ? ? ? e; discriminate e|split; reflexivity]).
  left. do 3 eexists. reflexivity.
Qed.

(** The core of a weak-head normal type carries the stripped form at the
    core sort, unless it is a node of a movable cumulative block, whose
    form does not record the sort it was read at. *)
Definition var_node (T : term) : Type :=
  ∑ i u args md id v, (T = tInd i u args) × declared_inductive Σ i md id ×
    (ind_var i md id = Some v).

Lemma deep_type_whnf_lift_core {Γ B m S} :
  whnf Σ Γ B -> deep_type_whnf Σ Γ B m S ->
  (whnf Σ Γ (lift_core B) ×
   deep_type_whnf Σ Γ (lift_core B) (nf_strip_up m) (nf_core_sort S m)) +
  var_node (lift_core B).
Proof.
  intros wh cert.
  destruct (normal_form_up_cases m) as [[s0 [s1 [m' ->]]]|[notUp [strip core]]].
  - left.
    destruct (deep_type_whnf_up_inv Σ Γ B s0 s1 m' S cert)
      as [A [-> [_ [_ [_ [_ hA]]]]]].
    destruct (certified_whnf_up_body Σ Γ s0 s1 A wh) as [whA notUpA].
    cbn [lift_core nf_strip_up nf_core_sort].
    destruct (normal_form_up_cases m') as [[t0 [t1 [m'' ->]]]|[_ [strip core]]].
    + destruct (deep_type_whnf_up_inv Σ Γ A t0 t1 m'' s0 hA) as [A' [-> _]].
      cbn in notUpA. discriminate notUpA.
    + rw strip core. split; assumption.
  - destruct (nf_is_indV m) eqn:isV.
    + right. destruct m; try discriminate isV.
      assert (plain : (forall s0 s1 A, B <> tUp s0 s1 A) -> var_node B)
        by (intro notUpB;
            destruct (deep_type_whnf_indV_node cert notUpB) as (u0 & a0 & md0 & id0 & v0 & h0);
            exists name, u0, a0, md0, id0, v0; exact h0).
      destruct B.
      all: try (cbn [lift_core]; apply plain; intros ? ? ? e; discriminate e).
      clear plain.
      destruct (deep_type_whnf_up_parts cert) as [nA [e hA]].
      symmetry in e. destruct (nf_up_indV_inv _ _ _ _ _ _ _ e) as [s2 [-> _]].
      destruct (certified_whnf_up_body Σ Γ _ _ _ wh) as [whA notUpA].
      cbn [lift_core].
      assert (notUpB : forall t0 t1 A, B <> tUp t0 t1 A)
        by (intros ? ? ? ->; cbn in notUpA; discriminate notUpA).
      destruct (deep_type_whnf_indV_node hA notUpB) as (u0 & a0 & md0 & id0 & v0 & h0).
      exists name, u0, a0, md0, id0, v0. exact h0.
    + left. rw strip core (deep_type_whnf_not_up notUp isV cert). split; assumption.
Qed.

(** A core form never converts with a node of a movable cumulative block. *)
Lemma core_conv_var_node_absurd {Γ Δ A n S T sA sT r} :
  nf_el_core n = true -> deep_type_whnf Σ Γ A n S ->
  whnf Σ Δ A -> whnf Σ Δ T ->
  typing Σ Δ A (tSort sA) -> typing Σ Δ T (tSort sT) ->
  convSpec0 typing Σ Δ A T (tSort r) ->
  var_node T -> False.
Proof.
  intros core cert whA whT tA tT conv (i & u & args & md & id & v & -> & hd & hv).
  pose proof (hInj Δ _ _ _ _ _ whT whA tT tA (conv_Sym _ _ _ _ _ _ conv)) as agree.
  assert (same : forall md' id', declared_inductive Σ i md' id' ->
    ind_var i md' id' = None -> False).
  { intros md' id' hd' hv'. pose proof hd as hdg. pose proof hd' as hdg'.
    unshelve eapply declared_inductive_to_gen in hdg, hdg'; tea.
    destruct (PCUICGlobalEnv.declared_inductive_inj hdg hdg') as [hmd hid]. subst.
    congruence. }
  assert (node : forall u' args', A = tInd i u' args' -> False).
  { intros u' args' ->.
    destruct (deep_type_whnf_ind_var cert) as [md' [id' [hd' hf]]].
    destruct n; try discriminate core; try contradiction.
    exact (same _ _ hd' hf). }
  destruct (deep_ind_agreement_left agree)
    as [(u' & args' & ? & ? & e & _)|(u' & args' & ? & ? & ? & _ & _ & _ & _ & _ & _ & [e|[sb [s' e]]])].
  - exact (node _ _ e).
  - exact (node _ _ e).
  - subst A. destruct (deep_type_whnf_up_parts cert) as [nA [-> _]].
    destruct nA; discriminate core.
Qed.

Lemma deep_type_whnf_up_sorts {Γ T s s' nA S} :
  deep_type_whnf Σ Γ T (nfUp s s' nA) S -> normal_sort_eqb Σ s s' = false.
Proof.
  intro h. unfold deep_type_whnf in h. depelim h; try discriminate; try nf_up_absurd.
  all: try (exfalso; match goal with H : certified_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
    pose proof (normal_derivation_neutral_nf _ _ H) as hf;
    cbn [neutral_nf_property neutral_nf] in hf; discriminate hf end).
  repeat match goal with H : nfUp _ _ _ = nfUp _ _ _ |- _ => injection H as ? ? ?; subst end.
  repeat match goal with H : nfUp _ _ _ = nf_up _ _ _ |- _ =>
    symmetry in H; destruct (nf_up_nfUp_inv _ _ _ _ _ _ H) as [[? [? ?]] _]; subst end.
  assumption.
Qed.

(** A weak-head normal lift is not trivial, and its body is a core form:
    neither a lift (they merge by [dn_up_up]) nor a product ([dn_up_prod]). *)
Lemma deep_type_whnf_up_core {Γ T s s' nA S} :
  whnf Σ Γ T -> deep_type_whnf Σ Γ T (nfUp s s' nA) S ->
  nf_el_core nA = true × normal_sort_eqb Σ s s' = false × normal_sort_eqb Σ S s' = true.
Proof.
  intros wh cert.
  pose proof (deep_type_whnf_up_sorts cert) as hss'.
  destruct (deep_type_whnf_up_inv Σ Γ T s s' nA S cert) as [A [-> [_ [_ [hSs' [_ hA]]]]]].
  pose proof (whnf_up_not_intro Σ Γ s s' A wh) as noIntro.
  split; [|split; assumption].
  destruct nA; try reflexivity.
  - destruct (deep_type_whnf_product_inv Γ A _ _ _ _ _ _ hA) as (na & A' & B' & -> & _).
    cbn in noIntro. contradiction.
  - destruct (deep_type_whnf_up_inv Σ Γ A _ _ _ _ hA) as [A' [-> _]].
    cbn in noIntro. contradiction.
  - destruct (deep_type_whnf_up_parts cert) as [nA' [e _]].
    destruct (nf_up_nfUp_inv _ _ _ _ _ _ (eq_sym e)) as [[_ [_ ->]] hf].
    discriminate hf.
Qed.

(** The form of a node of a movable cumulative block stores the sort the
    type is read at. *)
Lemma deep_type_whnf_indV_sort {Γ A i s0 mi ma S} :
  deep_type_whnf Σ Γ A (nfIndV i s0 mi ma) S -> normal_sort_eqb Σ S s0 = true.
Proof.
  intro cert. unfold deep_type_whnf in cert.
  remember (nfIndV i s0 mi ma) as m eqn:em. depelim cert; try discriminate em.
  all: try (exfalso;
    match goal with H : certified_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (normal_derivation_neutral_nf _ _ H) as hf end;
    rewrite em in hf; cbn in hf; discriminate hf).
  - injection em as _ <- _ _. assumption.
  - destruct (nf_up_indV_inv _ _ _ _ _ _ _ em) as [? [_ <-]]. assumption.
Qed.

Lemma nf_el_core_strip m : nf_el_core m = true ->
  nf_strip_up m = m × forall S, nf_core_sort S m = S.
Proof. destruct m; cbn; intro; try discriminate; split; reflexivity. Qed.

(** Type forms equal up to lifts at equal sorts are strictly equal: a top
    lift is never trivial ([dn_type_up]) and never nested or over a product
    (the whnf reduct), so a top [nfUp] only faces a top [nfUp] with equal
    inner sorts, and the [nfProd] clause of [normal_form_eqb] is the product
    clause of [el_gen] itself. *)
Lemma el_eqb_strict_at_sort {Γ Δ A B n m s s'} :
  deep_type Σ Γ A n s -> deep_type Σ Δ B m s' ->
  normal_sort_eqb Σ s s' = true ->
  normal_type_el_eqb Σ s n s' m = true ->
  normal_form_eqb Σ n m = true.
Proof.
  intros hA hB hs e.
  destruct (deep_type_reduction_certificate Σ Γ A n s hA) as [A0 [redA hA0]].
  destruct (deep_type_reduction_certificate Σ Δ B m s' hB) as [B0 [redB hB0]].
  pose proof (deep_type_red_whnf redA) as whA.
  pose proof (deep_type_red_whnf redB) as whB.
  clear hA hB redA redB.
  destruct (normal_form_up_cases m) as [[c [d [m' ->]]]|[notUpM [stripM coreM]]].
  - destruct (deep_type_whnf_up_core whB hB0) as [coreM' [hcd hs'd]].
    destruct (nf_el_core_strip _ coreM') as [stripM' coreSM'].
    rw el_gen_up_r in e.
    destruct (normal_form_up_cases n) as [[a [b [n' ->]]]|[notUpN [stripN coreN]]].
    + destruct (deep_type_whnf_up_core whA hA0) as [coreN' [hab hsb]].
      cbn [el_gen] in e.
      rw (el_gen_generic _ _ _ _ _ _ coreN') stripM' coreSM' in e.
      apply andb_true_iff in e as [hac hn'm'].
      cbn [normal_form_eqb]. rw hac hn'm'.
      rw (normal_sort_eqb_trans _ _ _ _ (normal_sort_eqb_sym _ _ _ hsb)
            (normal_sort_eqb_trans _ _ _ _ hs hs'd)).
      reflexivity.
    + destruct (nf_el_core n) eqn:coreN'.
      * rw (el_gen_generic _ _ _ _ _ _ coreN') stripM' coreSM' in e.
        apply andb_true_iff in e as [hsc _].
        exfalso.
        rw (normal_sort_eqb_trans _ _ _ _ (normal_sort_eqb_sym _ _ _ hsc)
              (normal_sort_eqb_trans _ _ _ _ hs hs'd)) in hcd.
        discriminate hcd.
      * destruct n; cbn in coreN'; try discriminate;
          try (exfalso; eapply notUpN; reflexivity).
        -- destruct (el_gen_prod_inv _ _ _ _ _ _ _ _ _ _ e)
             as (sa' & sb' & a' & b' & em & _).
           rw stripM' in em. subst m'. cbn in coreM'. discriminate coreM'.
        -- destruct (el_gen_indV_inv _ _ _ _ _ _ _ _ _ e) as (sv & mv & av & em & _).
           cbn [nf_strip_up] in em.
           rw stripM' in em. subst m'. cbn in coreM'. discriminate coreM'.
  - destruct (normal_form_up_cases n) as [[a [b [n' ->]]]|[notUpN [stripN coreN]]].
    + destruct (deep_type_whnf_up_core whA hA0) as [coreN' [hab hsb]].
      cbn [el_gen] in e.
      rw (el_gen_generic _ _ _ _ _ _ coreN') stripM (coreM s') in e.
      apply andb_true_iff in e as [has' _].
      exfalso.
      rw (normal_sort_eqb_trans _ _ _ _ has'
            (normal_sort_eqb_trans _ _ _ _ (normal_sort_eqb_sym _ _ _ hs) hsb)) in hab.
      discriminate hab.
    + destruct (nf_el_core n) eqn:coreN'.
      * rw (el_gen_generic _ _ _ _ _ _ coreN') stripM (coreM s') in e.
        apply andb_true_iff in e as [_ e]. exact e.
      * destruct n; cbn in coreN'; try discriminate;
          try (exfalso; eapply notUpN; reflexivity);
          [|destruct (el_gen_indV_inv _ _ _ _ _ _ _ _ _ e) as (sv & mv & av & em & e1 & e2);
            rw stripM in em; subst m; cbn [normal_form_eqb];
            rw eqb_refl e1 e2;
            rw (normal_sort_eqb_trans _ _ _ _
                  (normal_sort_eqb_sym _ _ _ (deep_type_whnf_indV_sort hA0))
                  (normal_sort_eqb_trans _ _ _ _ hs (deep_type_whnf_indV_sort hB0)));
            reflexivity].
        destruct (el_gen_prod_inv _ _ _ _ _ _ _ _ _ _ e)
          as (sa' & sb' & a' & b' & em & _).
        rw stripM in em. subst m.
        destruct (deep_type_whnf_product_inv _ _ _ _ _ _ _ _ hA0)
          as (_ & _ & _ & _ & _ & _ & eSA & _).
        destruct (deep_type_whnf_product_inv _ _ _ _ _ _ _ _ hB0)
          as (_ & _ & _ & _ & _ & _ & eSB & _).
        assert (eProd : normal_sort_eqb Σ
          (Sort.sort_of_product domain_sort codomain_sort)
          (Sort.sort_of_product sa' sb') = true).
        { eapply normal_sort_eqb_trans; [exact (normal_sort_eqb_sym _ _ _ eSA)|].
          eapply normal_sort_eqb_trans; [exact hs|exact eSB]. }
        cbn [el_gen] in e. cbn [normal_form_eqb].
        apply andb_true_iff in e as [e e5].
        apply andb_true_iff in e as [e e4].
        apply andb_true_iff in e as [e e3].
        apply andb_true_iff in e as [e1 e2].
        rw e1 e2 eProd e3 e4 e5. reflexivity.
Qed.

Lemma vass_tip_relevance {Γ na s A} :
  wf_local Σ (Γ ,, vass na s A) -> relevance_of_sort s = na.(binder_relevance).
Proof.
  intro wf. destruct (All_local_env_tip wf).2 as [_ [s0 [_ [[e er]]]]].
  cbn in *. subst. exact er.
Qed.

Theorem chain_el_comparison_complete_in (P : normal_form -> Type)
  (P_up : forall s s' n, P (nfUp s s' n) -> P n)
  (P_prod : forall r sa sb nA nB, P (nfProd r sa sb nA nB) -> P nA × P nB)
  (whnfP : forall Γ Δ A n s, P n -> nf_el_core n = true ->
    normal_ctx_bridge Σ Γ Δ -> wf_local Σ Δ ->
    deep_type_whnf Σ Γ A n s -> whnf Σ Δ A)
  (compP : forall Γ Δ A B n m s s' R, P n -> nf_el_core n = true ->
    normal_ctx_bridge Σ Γ Δ -> deep_type Σ Γ A n s -> deep_type Σ Δ B m s' ->
    convSpec0 typing Σ Γ  A B (tSort R) -> normal_form_eqb Σ n m = true)
  (* A node of a movable cumulative block: the oracle compares its
     arguments, with the comparison at the smaller forms in hand. *)
  (varP : forall i s0 mi ma, P (nfIndV i s0 mi ma) ->
    (forall n', nf_size n' < nf_size (nfIndV i s0 mi ma) -> P n' ->
      forall Γ Δ A B m s s',
      normal_ctx_bridge Σ Γ Δ -> deep_type Σ Γ A n' s -> deep_type Σ Δ B m s' ->
      Chain Σ Γ A B -> normal_type_el_eqb Σ s n' s' m = true) ->
    forall Γ Δ A B m s s',
      normal_ctx_bridge Σ Γ Δ -> wf_local Σ Δ -> whnf Σ Γ A -> whnf Σ Δ B ->
      deep_type_whnf Σ Γ A (nfIndV i s0 mi ma) s -> deep_type_whnf Σ Δ B m s' ->
      Chain Σ Γ A B ->
      normal_type_el_eqb Σ s (nfIndV i s0 mi ma) s' m = true) :
  forall n, P n -> forall Γ Δ A B m s s',
    normal_ctx_bridge Σ Γ Δ -> deep_type Σ Γ A n s -> deep_type Σ Δ B m s' ->
    Chain Σ Γ A B -> normal_type_el_eqb Σ s n s' m = true.
Proof.
  intros n pn. remember (nf_size n) as k eqn:size. revert n pn size.
  pattern k. apply lt_wf_ind. clear k.
  intros k IH n pn size Γ Δ A B m s s' bridge hA hB ch.
  destruct (deep_type_reduction_certificate Σ Γ A n s hA) as [A0 [redA hA0]].
  destruct (deep_type_reduction_certificate Σ Δ B m s' hB) as [B0 [redB hB0]].
  pose proof (chain_reducts bridge redA redB ch) as ch0.
  pose proof (deep_type_red_whnf redA) as whA0.
  pose proof (deep_type_red_whnf redB) as whB0.
  pose proof (typing_wf_local (deep_type_has_type Σ _ _ _ _ hB)) as wfΔ.
  pose proof (deep_type_whnf_to_type Σ _ _ _ _ whA0 hA0) as tA0.
  pose proof (deep_type_whnf_to_type Σ _ _ _ _ whB0 hB0) as tB0.
  clear hA hB ch redA redB.
  destruct (nf_el_core n) eqn:core.
  - (* A core form: erase the lifts of the right side and compare strictly. *)
    pose proof (whnfP Γ Δ A0 n s pn core bridge wfΔ hA0) as whA0Δ.
    pose proof (chain_bridge_reverse bridge wfΔ ch0) as chΔ.
    pose proof (normal_ctx_bridge_typing_reverse bridge wfΔ
      (deep_type_has_type Σ _ _ _ _ tA0)) as tyA0Δ.
    pose proof (deep_type_whnf_core_not_prod core hA0) as notProd.
    assert (notUp : forall s0 s1 n', n <> nfUp s0 s1 n').
    { intros s0 s1 n' e. subst n. discriminate core. }
    assert (notV : nf_is_indV n = false) by (destruct n; try discriminate core; reflexivity).
    pose proof (deep_type_whnf_not_up notUp notV hA0) as coreA0.
    destruct (chain_core_right tyA0Δ whA0Δ notProd coreA0
      (deep_type_has_type Σ _ _ _ _ tB0) whB0 chΔ)
      as [[r [R [tC [wC conv]]]]|lifted];
      [|exfalso; exact (deep_type_whnf_core_not_var core hA0 lifted)].
    destruct (deep_type_whnf_lift_core whB0 hB0) as [[whCore hCore]|lifted];
      [|exfalso; exact (core_conv_var_node_absurd core hA0 whA0Δ wC tyA0Δ tC conv lifted)].
    pose proof (deep_type_whnf_to_type Σ _ _ _ _ whCore hCore) as tCore.
    pose proof (normal_ctx_bridge_conv wfΣ bridge conv) as convΓ.
    pose proof (compP Γ Δ A0 (lift_core B0) n (nf_strip_up m) s
      (nf_core_sort s' m) r pn core bridge tA0 tCore convΓ) as forms.
    pose proof (conv_sorts_agree wfΣ hNorm hInj
      (deep_type_has_type Σ _ _ _ _ tA0)
      (normal_ctx_bridge_typing wfΣ bridge (deep_type_has_type Σ _ _ _ _ tCore))
      convΓ) as sorts.
    rw (el_gen_generic _ _ _ _ _ _ core). now rw sorts forms.
  - destruct n; cbn in core; try discriminate core.
    + (* A product: compare the domains strictly and the codomains under the
         left binder. *)
      destruct (deep_type_whnf_product_inv Γ A0 _ _ _ _ _ s hA0)
        as [na [A1 [B1 [-> [rel [tyProd [_ [hA1 hB1]]]]]]]].
      destruct (chain_product_right bridge wfΔ tyProd whB0 ch0)
        as [na' [sa' [sb' [A' [B' ->]]]]].
      destruct (deep_type_whnf_product_parts hB0) as [mA [mB [-> [hA' hB']]]].
      destruct (chain_product_collapse wfΣ hNorm hInj tyProd ch0) as [domains _].
      pose proof (chain_product_codomains wfΣ hNorm hInj tyProd ch0) as codomains.
      pose proof (deep_type_has_type Σ _ _ _ _ hA1) as tyA1.
      pose proof (normal_ctx_bridge_typing wfΣ bridge
        (deep_type_has_type Σ _ _ _ _ hA')) as tyA'.
      pose proof (chain_sort_relevance wfΣ hNorm hInj domains tyA1 tyA') as domRel.
      change (relevance_of_sort domain_sort = relevance_of_sort sa') in domRel.
      pose proof (typing_wf_local (deep_type_has_type Σ _ _ _ _ hB1)) as wfL.
      pose proof (typing_wf_local (deep_type_has_type Σ _ _ _ _ hB')) as wfR.
      pose proof (vass_tip_relevance wfL) as relL.
      pose proof (vass_tip_relevance wfR) as relR.
      assert (binders : eq_binder_annot na na').
      { unfold eq_binder_annot. rw -relL -relR. exact domRel. }
      pose proof (normal_ctx_bridge_vass_chain wfΣ bridge wfL wfR domains)
        as extended.
      pose proof (normal_ctx_bridge_typing wfΣ extended
        (deep_type_has_type Σ _ _ _ _ hB')) as tyB'.
      pose proof (chain_sort_relevance wfΣ hNorm hInj codomains
        (deep_type_has_type Σ _ _ _ _ hB1) tyB') as codRel.
      change (relevance_of_sort codomain_sort = relevance_of_sort sb') in codRel.
      destruct (P_prod _ _ _ _ _ pn) as [pA pB].
      pose proof (IH (nf_size n1) ltac:(rw size; cbn [nf_size]; lia) n1 pA eq_refl
        _ _ _ _ _ _ _ bridge hA1 hA' domains) as domainEl.
      pose proof (IH (nf_size n2) ltac:(rw size; cbn [nf_size]; lia) n2 pB eq_refl
        _ _ _ _ _ _ _ extended hB1 hB' codomains) as codomainEqual.
      apply (el_gen_prod_intro _ _ _ _ _ _ _ _ _ _ sa' sb' mA mB).
      * cbn [nf_strip_up]. unfold eq_binder_annot in binders. now rw -binders rel.
      * now rw domRel eqb_refl.
      * now rw codRel eqb_refl.
      * exact domainEl.
      * exact codomainEqual.
    + (* A lift: lower the left side along the chain. *)
      destruct (deep_type_whnf_up_inv Σ Γ A0 _ _ _ s hA0)
        as [A1 [-> [_ [w [_ [l hA1]]]]]].
      destruct (certified_whnf_up_body Σ Γ _ _ A1 whA0) as [whA1 _].
      pose proof (deep_type_whnf_to_type Σ _ _ _ _ whA1 hA1) as tA1.
      pose proof (chain_raise (deep_type_has_type Σ _ _ _ _ tA1) w l ch0) as ch1.
      match goal with |- el_gen ?f ?phi _ (nfUp ?s0 ?s1 ?n') ?sy ?y = true =>
        change (el_gen f phi s0 n' sy y = true) end.
      eapply (IH (nf_size _)); [|
        exact (P_up _ _ _ pn)|reflexivity|exact bridge|exact tA1|exact tB0|exact ch1].
      rw size; cbn [nf_size]; lia.
    + (* A node of a movable cumulative block. *)
      refine (varP _ _ _ _ pn _ Γ Δ A0 B0 m s s' bridge wfΔ whA0 whB0 hA0 hB0 ch0).
      intros n' small pn' Γ' Δ' A' B' m' t t' bridge' hA' hB' ch'.
      exact (IH (nf_size n') ltac:(rw size; exact small) n' pn' eq_refl
        _ _ _ _ _ _ _ bridge' hA' hB' ch').
Qed.

(** The structural fragment closes the oracles by itself: its forms are
    weak-head normal in every context and compare by
    [structural_type_comparison_complete]. *)
Theorem structural_chain_el_comparison_complete n :
  structural_type_form n ->
  forall Γ Δ A B m s s',
    normal_ctx_bridge Σ Γ Δ -> deep_type Σ Γ A n s -> deep_type Σ Δ B m s' ->
    Chain Σ Γ A B -> normal_type_el_eqb Σ s n s' m = true.
Proof.
  refine (chain_el_comparison_complete_in structural_type_form _ _ _ _ _ n).
  - intros s s' n0 h. exfalso. inversion h.
  - intros r sa sb nA nB h. inversion h; subst. now split.
  - intros Γ Δ A n0 s h _ bridge _ cert.
    exact (deep_type_whnf_structural_head h cert Δ).
  - intros Γ Δ A B n0 m s s' R h core bridge hA hB conv.
    exact (structural_core_comparison_complete n0 h core Γ Δ A B m s s' R bridge hA hB conv).
  - intros i s0 mi ma h. exfalso. inversion h.
Qed.

(** Strict comparison of a structural form along a conversion: the chain
    comparison gives el equality, and the sorts agree along the conversion. *)
Theorem structural_type_comparison_complete n :
  structural_type_form n ->
  forall Γ Δ A B m S S' R,
    normal_ctx_bridge Σ Γ Δ ->
    deep_type Σ Γ A n S -> deep_type Σ Δ B m S' ->
    convSpec0 typing Σ Γ  A B (tSort R) ->
    normal_form_eqb Σ n m = true.
Proof.
  intros shape Γ Δ A B m S S' R bridge hA hB conv.
  pose proof (structural_chain_el_comparison_complete n shape Γ Δ A B m S S'
    bridge hA hB (chain_cons (existT _ R conv) (chain_nil _ _ _))) as el.
  pose proof (conv_sorts_agree wfΣ hNorm hInj (deep_type_has_type Σ _ _ _ _ hA)
    (normal_ctx_bridge_typing wfΣ bridge (deep_type_has_type Σ _ _ _ _ hB)) conv) as sorts.
  exact (el_eqb_strict_at_sort hA hB sorts el).
Qed.

Corollary structural_type_comparison_iff {Γ Δ A B n m S S'} :
  structural_type_form n -> normal_ctx_bridge Σ Γ Δ ->
  deep_type Σ Γ A n S -> deep_type Σ Δ B m S' ->
  (normal_form_eqb Σ n m = true <~>
    convSpec0 typing Σ Γ  A B (tSort S)).
Proof.
  intros shape bridge left right. split.
  - intro equal.
    exact ((normal_derivation_comparison_sound wfΣ hNorm hInj _ left).1
      Γ Δ A B m S S' bridge left right equal).
  - intro converted.
    exact (structural_type_comparison_complete _ shape _ _ _ _ _ _ _ _
      bridge left right converted).
Qed.

Corollary structural_type_chain_comparison {Γ A B n m S'} :
  structural_type_form n -> Chain Σ Γ A B ->
  deep_type Σ Γ A n sSProp -> deep_type Σ Γ B m S' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros shape chain left right.
  eapply structural_type_comparison_complete.
  - exact shape.
  - exact (normal_ctx_bridge_refl
      (typing_wf_local (deep_type_has_type Σ _ _ _ _ left))).
  - exact left.
  - exact right.
  - exact (chain_sprop_conv wfΣ hNorm hInj chain
      (deep_type_has_type Σ _ _ _ _ left)).1.
Qed.

(** Chains transport across a bridge to a well formed target context, as
    conversions and typings do. *)

End StructuralCompleteness.

End AbstractPositivity.

Set Default Goal Selector "!".
