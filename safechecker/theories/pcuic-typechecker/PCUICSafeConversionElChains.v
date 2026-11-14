(* Distributed under the terms of the MIT license. *)
(** * Chains between types for the codomain comparison of the view

    The view compares application codomains of different sorts up to lifts
    (TO_REVIEW 1.12, note 30). This file collects the chain constructions
    and refutations it uses, and the certificate of the core of a stuck
    lift. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICWfUniverses PCUICConversionChain PCUICConversionBoundary
  PCUICAnnotatedCumulTyping PCUICAnnotatedSpine PCUICTelescopeWf PCUICContextSubst PCUICCtxInst.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICNormalCertificate
  PCUICNormalSound PCUICNormalSoundVariance PCUICNormalComplete PCUICChainCollapse PCUICIndMovable
  PCUICNormalComparisonInduction PCUICNormalInjectivity PCUICNormalStructuralComplete
  PCUICComputationalNormalSound.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp PCUICWeakeningTyp PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICErasedEntryChain PCUICErasedRaise.
From MetaRocq.PCUIC.Conversion Require PCUICTowerNormal PCUICErasedMovable PCUICProductChains
  PCUICQuotReductRetyping PCUICNormalComparisonSteps.
From MetaRocq.PCUIC Require PCUICEraseAnnotations PCUICLiftTower.
From MetaRocq.SafeChecker Require Import PCUICCertifiedComparisonOrder.
From Stdlib Require Import Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Definition sort_kind (s : sort) : nat :=
  match s with sSProp => 0 | sProp => 1 | sType _ => 2 end.

Lemma compare_sort_kind {cf : checker_flags} {Σ : global_env_ext} {s s'} :
  eq_sort Σ  s s' -> sort_kind s = sort_kind s'.
Proof. destruct s, s'; cbn; try reflexivity; intro h; contradiction. Qed.

Lemma leq_sort_kind φ {s s'} : leq_sort φ s s' -> sort_kind s = sort_kind s'.
Proof. destruct s, s'; cbn; try reflexivity; intro h; contradiction. Qed.

Definition core_sort (W : term) (S : sort) : sort :=
  match W with tUp s _ _ => s | _ => S end.

Section ElChains.
Context {pc : PositivityCriterion} {pst : PositivityStable}.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (w : wf Σ).
Context (norm : C.DeepNormalizationIn Σ) (inj : DeepTypeCtorInjStatement Σ).

Local Notation conv Γ t u A := (convSpec0 typing Σ Γ  t u A).

Lemma certified_derivation_size_pos j (cert : C.certified_derivation Σ j) :
  0 < certified_derivation_size j cert.
Proof.
  destruct cert.
  all: cbv beta iota zeta delta [certified_derivation_size C.certified_derivation_rec].
  all: lia.
Qed.

(** Along a chain the sorts keep their kind: lifts compare sorts of one kind. *)
Lemma chain_sort_kind {Γ A B s s'} :
  Chain Σ Γ A B -> typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort s') ->
  sort_kind s = sort_kind s'.
Proof.
  intro ch. induction ch as [A|A X B [r st] ch IH|A s0 s1 B h wu l ch IH
    |A s0 s1 B h wu l ch IH] in s, s' |- *; intros hA hB.
  - exact (compare_sort_kind (sort_of_type_compare w norm inj hA hB)).
  - destruct (conv_typing w Γ  _ _ _ st) as [hAr hXr].
    rewrite (compare_sort_kind (sort_of_type_compare w norm inj hA hAr)).
    exact (IH _ _ hXr hB).
  - pose proof (type_Up _ _ _ _ _ h wu l) as hU.
    rewrite (compare_sort_kind (sort_of_type_compare w norm inj hA h)).
    rewrite (leq_sort_kind _ l).
    exact (IH _ _ hU hB).
  - pose proof (type_Up _ _ _ _ _ h wu l) as hU.
    rewrite (compare_sort_kind (sort_of_type_compare w norm inj hA hU)).
    rewrite <- (leq_sort_kind _ l).
    exact (IH _ _ h hB).
Qed.

Lemma chain_step_left {Γ X X' Z s} :
  conv Γ X X' (tSort s) -> Chain Σ Γ X' Z -> Chain Σ Γ X Z.
Proof. intros c ch. exact (chain_cons (existT _ s c) ch). Defined.

Lemma chain_step_right {Γ Z Y Y' s} :
  conv Γ Y Y' (tSort s) -> Chain Σ Γ Z Y' -> Chain Σ Γ Z Y.
Proof.
  intros c ch. exact (chain_trans ch
    (chain_cons (existT _ s (conv_Sym typing Σ Γ  _ _ _ c)) (chain_nil _ _ _))).
Defined.

Lemma chain_up_left {Γ c s X0 Z} :
  typing Σ Γ X0 (tSort c) -> wf_sort Σ s -> leq_sort (global_ext_constraints Σ) c s ->
  Chain Σ Γ X0 Z -> Chain Σ Γ (tUp c s X0) Z.
Proof. intros h ws l ch. exact (chain_lower h ws l ch). Defined.

Lemma chain_up_right {Γ c s Y0 Z} :
  typing Σ Γ Y0 (tSort c) -> wf_sort Σ s -> leq_sort (global_ext_constraints Σ) c s ->
  Chain Σ Γ Z Y0 -> Chain Σ Γ Z (tUp c s Y0).
Proof.
  intros h ws l ch. exact (chain_trans ch (chain_raise h ws l (chain_nil _ _ _))).
Defined.

Lemma product_type_sort sa u : { v & Sort.sort_of_product sa (sType u) = sType v }.
Proof. destruct sa; cbn; eexists; reflexivity. Defined.

Lemma mkApps_not_up f args :
  (forall s s' A, f <> tUp s s' A) -> forall s s' A, mkApps f args <> tUp s s' A.
Proof.
  induction args as [|a args IH] in f |- *; intros head s s' A; cbn; [exact (head s s' A)|].
  apply IH. intros ? ? ? e. discriminate e.
Qed.

(** The core of a stuck lift has a certificate no larger than the type's:
    the lift node is dropped and the reduction to the lift becomes reflexive.
    Without a lift the weak-head normal form itself is the core. *)
Lemma deep_type_core Γ X W n S (normal : C.deep_type Σ Γ X n S)
    (red : C.whred Σ Γ X W) (head : C.whnf Σ Γ W) (nonprod : is_prod W = false) :
  exists n0 (core : C.deep_type Σ Γ (lift_core W) n0 (core_sort W S)),
    comparison_certificate_size (pack_comparison_certificate core) <=
      comparison_certificate_size (pack_comparison_certificate normal).
Proof.
  unfold C.deep_type in normal. depelim normal. depelim normal1.
  assert (same : A' = W) by exact (whnf_reduct_unique w norm inj normal1_1 normal1_2 red head).
  subst A'.
  pose proof (certified_derivation_size_pos _ normal1_1) as pos.
  pose proof ((conv_typing w _  _ _ _ c).2) as tW.
  destruct W; cbn [lift_core core_sort is_prod] in *; try discriminate nonprod.
  all: try solve [exists n, (C.dn_type_red Σ Γ _ _ n S
      (C.dn_red_type Σ Γ _ _ S tW (C.dn_red_refl Σ Γ _) normal1_2
        (conv_Refl typing Σ Γ  _ _ tW)) normal2);
    cbv beta iota zeta delta [comparison_certificate_size pack_comparison_certificate
      certified_derivation_size C.certified_derivation_rec projT1 projT2] in *; lia].
  lazymatch goal with tW : typing _ _ (tUp ?c ?s1 ?X0) _ |- _ =>
    destruct (inversion_tUp tW) as [tW0 _];
    depelim normal2;
    try solve [exfalso; match goal with h : C.certified_derivation Σ (C.nj_whne _ (tUp _ _ _)) |- _ =>
       exact (whne_not_up _ _ _ _ h) end];
    match goal with child : C.certified_derivation Σ (C.nj_type_whnf _ X0 _ _) |- _ =>
      rename child into core end;
    depelim normal1_2;
    try solve [exfalso; match goal with h : C.certified_derivation Σ (C.nj_whne _ (tUp _ _ _)) |- _ =>
       exact (whne_not_up _ _ _ _ h) end];
    try solve [exfalso; match goal with h : tUp _ _ _ = mkApps _ _ |- _ =>
       exact (mkApps_not_up _ _ (fun _ _ _ e => ltac:(discriminate e)) _ _ _ (eq_sym h)) end]
  end.
  all: try solve [exfalso; match goal with h : tUp _ _ _ = mkApps _ _ |- _ =>
    eapply mkApps_not_up; [|symmetry; exact h]; intros ? ? ? e'; discriminate e' end].
  all: match goal with core : C.certified_derivation Σ (C.nj_type_whnf _ _ ?nA _) |- _ =>
    exists nA end.
  all: unshelve eexists (C.dn_type_red Σ Γ _ _ _ _
      (C.dn_red_type Σ Γ _ _ _ tW0 (C.dn_red_refl Σ Γ _) _
        (conv_Refl typing Σ Γ  _ _ tW0)) core);
    [try exact (C.dn_whnf_ne Σ Γ _ ltac:(eassumption));
     try exact (C.dn_whnf_ind Σ Γ _ _ _); try exact (C.dn_whnf_sort Σ Γ _)|].
  all: cbv beta iota zeta delta [comparison_certificate_size pack_comparison_certificate
      certified_derivation_size C.certified_derivation_rec projT1 projT2] in *; lia.
Qed.

(** The core of a stuck lift in weak-head normal form, read from a type
    certificate of the lift or from a term certificate of the lift at a
    sort, is strictly smaller than that certificate: the lift node and the
    reduction to the lift are dropped, and a reflexive reduction is added. *)
Lemma deep_type_up_core Γ s s' X n S (normal : C.deep_type Σ Γ (tUp s s' X) n S)
    (head : C.whnf Σ Γ (tUp s s' X)) :
  exists n0 (core : C.deep_type Σ Γ X n0 s),
    comparison_certificate_size (pack_comparison_certificate core) <
      comparison_certificate_size (pack_comparison_certificate normal).
Proof.
  unfold C.deep_type in normal. depelim normal. depelim normal1.
  assert (same : A' = tUp s s' X)
    by exact (whnf_reduct_unique w norm inj normal1_1 normal1_2 (C.dn_red_refl Σ Γ _) head).
  subst A'. clear head.
  pose proof (certified_derivation_size_pos _ normal1_1) as pos.
  destruct (inversion_tUp t) as [tW0 _].
  depelim normal2;
    try solve [exfalso; match goal with h : C.certified_derivation Σ (C.nj_whne _ (tUp _ _ _)) |- _ =>
       exact (whne_not_up _ _ _ _ h) end].
  match goal with child : C.certified_derivation Σ (C.nj_type_whnf _ X _ _) |- _ =>
    rename child into core end.
  depelim normal1_2;
    try solve [exfalso; match goal with h : C.certified_derivation Σ (C.nj_whne _ (tUp _ _ _)) |- _ =>
       exact (whne_not_up _ _ _ _ h) end];
    try solve [exfalso; match goal with h : tUp _ _ _ = mkApps _ _ |- _ =>
      eapply mkApps_not_up; [|symmetry; exact h]; intros ? ? ? e'; discriminate e' end].
  all: match goal with core : C.certified_derivation Σ (C.nj_type_whnf _ _ ?nA _) |- _ =>
    exists nA end.
  all: unshelve eexists (C.dn_type_red Σ Γ _ _ _ _
      (C.dn_red_type Σ Γ _ _ _ tW0 (C.dn_red_refl Σ Γ _) _
        (conv_Refl typing Σ Γ  _ _ tW0)) core);
    [try exact (C.dn_whnf_ne Σ Γ _ ltac:(eassumption));
     try exact (C.dn_whnf_ind Σ Γ _ _ _); try exact (C.dn_whnf_sort Σ Γ _)|].
  all: cbv beta iota zeta delta [comparison_certificate_size pack_comparison_certificate
      certified_derivation_size C.certified_derivation_rec projT1 projT2] in *; lia.
Qed.

Lemma deep_normal_up_core Γ s s' X n S0 nA U
    (normal : C.deep_normal Σ Γ (tUp s s' X) n (tSort S0) nA U)
    (nonproof : Sort.is_sprop U = false) (head : C.whnf Σ Γ (tUp s s' X)) :
  exists n0 (core : C.deep_type Σ Γ X n0 s),
    comparison_certificate_size (pack_comparison_certificate core) <
      comparison_certificate_size (pack_comparison_certificate normal).
Proof.
  unfold C.deep_normal in normal. depelim normal; [|cbn in nonproof; discriminate nonproof].
  depelim normal1. depelim normal2.
  assert (sameType : A' = tSort S0) by (eapply red_from_sort; eassumption).
  subst A'.
  assert (same : t' = tUp s s' X)
    by exact (whnf_reduct_unique w norm inj normal2_1 normal2_2 (C.dn_red_refl Σ Γ _) head).
  subst t'. clear head.
  pose proof (certified_derivation_size_pos _ normal1_1) as pos.
  pose proof (certified_derivation_size_pos _ normal2_1) as pos'.
  pose proof (certified_derivation_size_pos _ normal1_2) as pos''.
  match goal with h : Σ ;;; Γ |- tUp s s' X : _ |- _ => destruct (inversion_tUp h) as [tW0 _] end.
  depelim normal3;
    try solve [exfalso; match goal with h : C.certified_derivation Σ (C.nj_neutral _ (tUp _ _ _) _ _ _) |- _ =>
       exact (whne_not_up _ _ _ _ (normal_derivation_neutral_whne w h)) end];
    try solve [cbn in *; contradiction].
  rename normal3_3 into core.
  all: match goal with core : C.certified_derivation Σ (C.nj_type_whnf _ _ ?nA _) |- _ =>
    exists nA end.
  all: depelim normal2_2;
    try solve [exfalso; match goal with h : C.certified_derivation Σ (C.nj_whne _ (tUp _ _ _)) |- _ =>
       exact (whne_not_up _ _ _ _ h) end];
    try solve [exfalso; match goal with h : tUp _ _ _ = mkApps _ _ |- _ =>
      eapply mkApps_not_up; [|symmetry; exact h]; intros ? ? ? e'; discriminate e' end].
  all: unshelve eexists (C.dn_type_red Σ Γ _ _ _ _
      (C.dn_red_type Σ Γ _ _ _ tW0 (C.dn_red_refl Σ Γ _) _
        (conv_Refl typing Σ Γ  _ _ tW0)) core);
    [try exact (C.dn_whnf_ne Σ Γ _ ltac:(eassumption));
     try exact (C.dn_whnf_ind Σ Γ _ _ _); try exact (C.dn_whnf_sort Σ Γ _)|].
  all: cbv beta iota zeta delta [comparison_certificate_size pack_comparison_certificate
      certified_derivation_size C.certified_derivation_rec projT1 projT2] in *; lia.
Qed.


(** The parts of a product certificate. A product has no weak-head step,
    so its certificate is the product rule under a reflexive reduction. *)
Lemma deep_type_prod_parts Γ na sa sb A B n S
    (normal : C.deep_type Σ Γ (tProd na sa sb A B) n S) :
  exists nA (dA : C.deep_type Σ Γ A nA sa) nB (dB : C.deep_type Σ (Γ ,, vass na sa A) B nB sb),
    comparison_certificate_size (pack_comparison_certificate dA) <
      comparison_certificate_size (pack_comparison_certificate normal) /\
    comparison_certificate_size (pack_comparison_certificate dB) <
      comparison_certificate_size (pack_comparison_certificate normal).
Proof.
  unfold C.deep_type in normal. depelim normal. depelim normal1.
  assert (same : A' = tProd na sa sb A B) by exact (whnf_reduct_unique w norm inj normal1_1 normal1_2
    (C.dn_red_refl Σ Γ _) (C.dn_whnf_prod Σ Γ _ _ _ _ _)).
  subst A'.
  depelim normal2;
    try solve [exfalso; match goal with h : C.certified_derivation Σ (C.nj_whne _ (tProd _ _ _ _ _)) |- _ =>
      exact (certified_whne_not_prod Σ _ _ _ _ _ _ h) end].
  match goal with
  | dA : C.certified_derivation Σ (C.nj_type Γ A ?nA sa),
    dB : C.certified_derivation Σ (C.nj_type _ B ?nB sb) |- _ =>
      exists nA, dA, nB, dB end.
  cbv beta iota zeta delta [comparison_certificate_size pack_comparison_certificate
    certified_derivation_size C.certified_derivation_rec projT1 projT2] in *; lia.
Qed.

(** Chained products have chained codomains under the left binder. *)
Lemma chain_products_codomains {Γ na sa sb A B na' sa' sb' A' B' s0}
    (hP : typing Σ Γ (tProd na sa sb A B) (tSort s0))
    (ch : Chain Σ Γ (tProd na sa sb A B) (tProd na' sa' sb' A' B')) :
  Chain Σ (Γ ,, vass na sa A) B B'.
Proof. exact (chain_product_codomains w norm inj hP ch). Qed.

Lemma vass_relevance {Γ} {na : aname} {A s} :
  lift_typing typing Σ Γ (j_vass_s na A s) -> relevance_of_sort s = binder_relevance na.
Proof. intros [_ (s0 & _ & [[e r]])]. cbn in e, r. subst s0. exact r. Qed.

(** Two applications with converting heads, domains and arguments and with
    chained codomains convert at the left application's type: compare them
    at the left annotations, then re-annotate the right one. *)
Lemma app_chain_conversion {Γ na sa sb A B f a na' sa' sb' A' B' f' a'}
    (hf' : typing Σ Γ f' (tProd na' sa' sb' A' B'))
    (hj' : lift_typing typing Σ Γ (j_vass_s na' A' sa'))
    (hB' : typing Σ (Γ ,, vass na' sa' A') B' (tSort sb'))
    (hj : lift_typing typing Σ Γ (j_vass_s na A sa))
    (hB : typing Σ (Γ ,, vass na sa A) B (tSort sb))
    (annots : eq_binder_annot na na')
    (domains : Chain Σ Γ A A')
    (codomains : Chain Σ (Γ ,, vass na sa A) B B')
    (heads : conv Γ f f' (tProd na sa sb A B))
    (arguments : conv Γ a a' A) :
  conv Γ (tApp na sa sb A B f a) (tApp na' sa' sb' A' B' f' a') (B {0 := a}).
Proof.
  destruct (conv_typing w _  _ _ _ heads) as [hf hf'L].
  destruct (conv_typing w _  _ _ _ arguments) as [ha ha'].
  pose proof (conv_boundary_vass_typ hj) as hAs.
  pose proof (typing_wf_local ha) as wfΓ.
  pose proof (normal_ctx_bridge_vass_chain w (normal_ctx_bridge_refl wfΓ)
    (typing_wf_local hB) (typing_wf_local hB') domains) as bridge.
  pose proof (conv_App typing Σ Γ  na na f f' a a' A A B B sa sa sb sb
    eq_refl (eq_sort_refl sa)
    (typing_wf_sort w hAs)
    (eq_sort_refl sb) (typing_wf_sort w hB)
    hj (conv_Refl typing Σ Γ  A (tSort sa) hAs)
    (conv_Refl typing Σ _  B (tSort sb) hB) heads arguments) as c1.
  pose proof (normal_app_codomain_transport w Γ Γ na na' sa sa' sb sb' A A' B B' f' a'
    (normal_ctx_bridge_refl wfΓ) bridge hj hB hj' hB' hf'L hf' ha' (chain_sym codomains)) as c2.
  pose proof (conversion_retype w c2 (conv_typing w _  _ _ _ c1).2) as c2'.
  exact (conv_Trans typing Σ Γ  _ _ _ _ (typing_closed_context (wfΣ := w) ha) c1 c2').
Qed.

Lemma core_typing {Γ W S} :
  typing Σ Γ W (tSort S) -> typing Σ Γ (lift_core W) (tSort (core_sort W S)).
Proof.
  intro h. destruct W; cbn [lift_core core_sort]; try exact h.
  exact (inversion_tUp h).1.
Qed.

Lemma chain_core_left {Γ W Z S} :
  typing Σ Γ W (tSort S) -> Chain Σ Γ (lift_core W) Z -> Chain Σ Γ W Z.
Proof.
  intros h ch. destruct W; cbn [lift_core] in ch; try exact ch.
  destruct (inversion_tUp h) as [h0 [ws l]]. exact (chain_up_left h0 ws l ch).
Qed.

Lemma chain_core_right {Γ W Z S} :
  typing Σ Γ Z (tSort S) -> Chain Σ Γ W (lift_core Z) -> Chain Σ Γ W Z.
Proof.
  intros h ch. destruct Z; cbn [lift_core] in ch; try exact ch.
  destruct (inversion_tUp h) as [h0 [ws l]]. exact (chain_up_right h0 ws l ch).
Qed.

(** Refutations of a chain between weak-head normal types. *)
Lemma chain_products_domains {Γ na sa sb A B na' sa' sb' A' B' s0 s0'}
    (hP : typing Σ Γ (tProd na sa sb A B) (tSort s0))
    (hP' : typing Σ Γ (tProd na' sa' sb' A' B') (tSort s0'))
    (ch : Chain Σ Γ (tProd na sa sb A B) (tProd na' sa' sb' A' B')) :
  eq_binder_annot na na' ×
  (relevance_of_sort sa = relevance_of_sort sa' × Chain Σ Γ A A').
Proof.
  destruct (chain_product_collapse w norm inj hP ch) as [cd _].
  pose proof (annotated_prod_decl hP) as hj.
  pose proof (annotated_prod_decl hP') as hj'.
  pose proof (conv_boundary_vass_typ hj) as tA.
  pose proof (conv_boundary_vass_typ hj') as tA'.
  pose proof (chain_sort_relevance w norm inj cd tA tA') as e.
  split; [|split; [exact e|exact cd]].
  unfold eq_binder_annot. rewrite <- (vass_relevance hj), <- (vass_relevance hj').
  exact e.
Qed.

Lemma chain_prod_core_absurd {Γ W Z s0} :
  typing Σ Γ W (tSort s0) -> C.whnf Σ Γ W -> C.whnf Σ Γ Z ->
  is_prod W <> is_prod Z -> Chain Σ Γ W Z -> False.
Proof.
  intros h wW wZ different ch.
  destruct (chain_lagree w norm inj h wW wZ ch) as [| |T U i u u' args args' md id v eT eU];
    cbn [is_prod] in different; try congruence.
  apply different. destruct T; cbn [lift_core] in eT; try discriminate eT;
    destruct U; cbn [lift_core] in eU; try discriminate eU; reflexivity.
Qed.

Lemma chain_cores {Γ W Z s0 c c'}
    (h : typing Σ Γ W (tSort s0)) (wW : C.whnf Σ Γ W) (wZ : C.whnf Σ Γ Z)
    (pW : is_prod W = false)
    (tW0 : typing Σ Γ (lift_core W) (tSort c)) (tZ0 : typing Σ Γ (lift_core Z) (tSort c'))
    (ch : Chain Σ Γ W Z) :
  (normal_sort_eqb Σ c c' = true × conv Γ (lift_core W) (lift_core Z) (tSort c))
  + var_nodes (Σ := Σ) Γ (lift_core W) (lift_core Z).
Proof.
  destruct (chain_lagree w norm inj h wW wZ ch) as [na sA sB A B na' sA' sB' A' B' r hd hcod
    |T U r pT pU cc|T U i u u' args args' md id v eT eU hd hv hc hargs]; [discriminate pW| |].
  - left. split; [exact (conv_sorts_agree w norm inj tW0 tZ0 cc)|exact (conversion_retype w cc tW0)].
  - right. exists i, u, u', args, args', md, id, v. exact (eT, (eU, (hd, (hv, (hc, hargs))))).
Qed.

(** Two stuck lifts in weak-head normal form at one sort convert exactly when
    their sorts agree and their bodies convert at the inner sort. *)
Lemma stuck_lifts_conversion {Γ s s' X t t' Y S}
    (tl : typing Σ Γ (tUp s s' X) (tSort S)) (tr : typing Σ Γ (tUp t t' Y) (tSort S))
    (wl : C.whnf Σ Γ (tUp s s' X)) (wr : C.whnf Σ Γ (tUp t t' Y))
    (c : conv Γ (tUp s s' X) (tUp t t' Y) (tSort S)) :
  ((normal_sort_eqb Σ s t = true × normal_sort_eqb Σ s' t' = true) × conv Γ X Y (tSort s))
  + var_nodes (Σ := Σ) Γ X Y.
Proof.
  destruct (inversion_tUp tl) as [tX [ws' ls]]. destruct (inversion_tUp tr) as [tY [wt' lt]].
  destruct (chain_cores tl wl wr eq_refl tX tY (chain_cons (S; c) (chain_nil _ _ _))) as [[e cv]|hv];
    [left|right; exact hv].
  split; [split; [exact e|]|exact cv].
  pose proof (sort_of_type_compare w norm inj (type_Up _ _ _ _ _ tX ws' ls) tl) as c1.
  pose proof (sort_of_type_compare w norm inj (type_Up _ _ _ _ _ tY wt' lt) tr) as c2.
  apply normal_sort_eqb_spec. cbn in c1, c2.
  etransitivity; [exact c1|symmetry; exact c2].
Qed.

Context (hComp : DeclarativeComparisonInjectivity Σ).

(** Products with convertible domains and chained codomains are chained:
    at equal codomain sorts by one conversion, otherwise through the lifts of
    both products to their common upper sort. *)
Lemma product_chain {Γ na sa sb A B na' sa' sb' A' B' s0 s0'}
    (hP : typing Σ Γ (tProd na sa sb A B) (tSort s0))
    (hP' : typing Σ Γ (tProd na' sa' sb' A' B') (tSort s0'))
    (annots : eq_binder_annot na na')
    (sorts : normal_sort_eqb Σ sa sa' = true)
    (domains : conv Γ A A' (tSort sa))
    (hB' : typing Σ (Γ ,, vass na sa A) B' (tSort sb'))
    (codomains : Chain Σ (Γ ,, vass na sa A) B B') :
  Chain Σ Γ (tProd na sa sb A B) (tProd na' sa' sb' A' B').
Proof.
  pose proof (annotated_prod_decl hP) as hj.
  pose proof (annotated_prod_decl hP') as hj'.
  pose proof (inversion_Prod_codom hP) as tCod.
  pose proof (inversion_Prod_codom hP') as tCod'.
  pose proof (typing_wf_sort w (conv_boundary_vass_typ hj')) as wsa'.
  pose proof (typing_wf_sort w (conv_boundary_vass_typ hj)) as wsa.
  pose proof (typing_wf_sort w tCod) as wsb.
  pose proof (typing_wf_sort w tCod') as wsb'.
  assert (eSA : eq_sort Σ  sa sa') by now apply normal_sort_eqb_spec.
  destruct (normal_sort_eqb Σ sb sb') eqn:eb.
  - pose proof (chain_conversion_at_sort w norm inj hComp codomains tCod hB' eb) as cB.
    assert (eSB : eq_sort Σ  sb sb') by now apply normal_sort_eqb_spec.
    exact (chain_step_left (conv_Prod typing Σ Γ  na na' A A' B B' sa sa' sb sb'
      annots eSA wsa' eSB wsb' hj domains cB) (chain_nil _ _ _)).
  - pose proof (chain_sort_kind codomains tCod hB') as kinds.
    destruct sb as [| |u], sb' as [| |u']; cbn in kinds; try discriminate kinds.
    1,2: rewrite normal_sort_eqb_refl in eb; discriminate eb.
    destruct (product_type_sort sa u) as [v ev].
    destruct (product_type_sort sa' u') as [v' ev'].
    set (U := Sort.sup (Sort.sort_of_product sa (sType u)) (Sort.sort_of_product sa' (sType u'))).
    assert (lPU : leq_sort (global_ext_constraints Σ) (Sort.sort_of_product sa (sType u)) U).
    { subst U. rewrite ev, ev'. apply leq_sort_sup_l. }
    assert (lPU' : leq_sort (global_ext_constraints Σ) (Sort.sort_of_product sa' (sType u')) U).
    { subst U. rewrite ev, ev'. apply leq_sort_sup_r. }
    pose proof (wf_sort_sup (wf_sort_product wsa wsb) (wf_sort_product wsa' wsb')) as wU.
    change (wf_sort Σ U) in wU.
    pose proof (leq_sort_product (global_ext_constraints Σ) sa (sType u)) as lsb.
    pose proof (leq_sort_product (global_ext_constraints Σ) sa' (sType u')) as lsb'.
    assert (lsbU : leq_sort (global_ext_constraints Σ) (sType u) U)
      by (transitivity (Sort.sort_of_product sa (sType u)); assumption).
    assert (lsbU' : leq_sort (global_ext_constraints Σ) (sType u') U)
      by (transitivity (Sort.sort_of_product sa' (sType u')); assumption).
    pose proof (chain_conversion_at_sort w norm inj hComp
      (chain_up_left tCod wU lsbU (chain_up_right hB' wU lsbU' codomains))
      (type_Up _ _ _ _ _ tCod wU lsbU) (type_Up _ _ _ _ _ hB' wU lsbU')
      (normal_sort_eqb_refl _ _)) as cCodU.
    pose proof (type_Prod _ _ _ _ _ _ _ hj tCod) as tPiP.
    pose proof (type_Prod _ _ _ _ _ _ _ hj' tCod') as tPiP'.
    pose proof (conv_up_Prod typing Σ Γ  na A B sa (sType u) U hj tCod wU lPU) as cL.
    pose proof (conv_up_Prod typing Σ Γ  na' A' B' sa' (sType u') U hj' tCod' wU lPU') as cR.
    pose proof (conv_Prod typing Σ Γ  na na' A A'
      (tUp (sType u) U B) (tUp (sType u') U B') sa sa' U U annots eSA wsa'
      (eq_sort_refl U) wU hj domains cCodU) as cMid.
    pose proof (conversion_retype w cMid (conv_typing w _  _ _ _ cL).2) as cMidU.
    apply (chain_raise tPiP wU lPU).
    apply (chain_cons (existT _ U cL)).
    apply (chain_cons (existT _ U cMidU)).
    apply (chain_cons (existT _ U (conv_Sym typing Σ Γ  _ _ _ cR))).
    apply (chain_lower tPiP' wU lPU').
    apply chain_nil.
Qed.

(** Two types related by a chain lie above a common sort, and their lifts to
    any common upper sort are convertible: the lift erasing comparison of
    their normal forms is complete along chains and sound up to lifts. *)
Lemma chain_upper_conversion {Γ A B s s'} :
  Chain Σ Γ A B -> typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort s') ->
  (∑ c, leq_sort (global_ext_constraints Σ) c s ×
    leq_sort (global_ext_constraints Σ) c s') ×
  (forall U, wf_sort Σ U ->
    leq_sort (global_ext_constraints Σ) s U ->
    leq_sort (global_ext_constraints Σ) s' U ->
    conv Γ (tUp s U A) (tUp s' U B) (tSort U)).
Proof.
  intros chain hA hB.
  pose proof (type_Sort Σ Γ s (typing_wf_local hA) (typing_wf_sort w hA)) as hS.
  pose proof (type_Sort Σ Γ s' (typing_wf_local hB) (typing_wf_sort w hB)) as hS'.
  destruct (@C.deep_type_normalization_in cf gc Σ norm Γ A (tSort s)
    (Sort.super s) hA hS) as [mS [nA left]].
  destruct (@C.deep_type_normalization_in cf gc Σ norm Γ B (tSort s')
    (Sort.super s') hB hS') as [mS' [nB right]].
  pose proof (deep_normal_sort_type w left) as left'.
  pose proof (deep_normal_sort_type w right) as right'.
  pose proof (normal_ctx_bridge_refl (Σ := Σ) (typing_wf_local hA)) as bridge.
  destruct (joint_comparison_induction w norm inj hComp (S (PCUICNormalRenaming.nf_size nA)))
    as [types [terms _]].
  pose proof (el_comparison_below_of_type w norm inj _ types terms nA ltac:(lia) Γ Γ A B nB s s'
    bridge left' right' chain) as el.
  exact ((normal_derivation_comparison_sound w norm inj _ left').2
    Γ Γ A B nB s s' bridge left' right' el).
Qed.

(** Two products whose binders agree, whose domains are related by a chain
    and whose codomains are related by a chain under the left binder are
    related by a chain (TO_REVIEW note 37): both products are raised to a
    common upper sort, where [prod_lifted_comparison] converts them. *)
Lemma product_chain_lifted {Γ na sa sb A B na' sa' sb' A' B' s0 s0'}
    (hP : typing Σ Γ (tProd na sa sb A B) (tSort s0))
    (hP' : typing Σ Γ (tProd na' sa' sb' A' B') (tSort s0'))
    (annots : eq_binder_annot na na')
    (domains : Chain Σ Γ A A')
    (hB' : typing Σ (Γ ,, vass na sa A) B' (tSort sb'))
    (codomains : Chain Σ (Γ ,, vass na sa A) B B') :
  Chain Σ Γ (tProd na sa sb A B) (tProd na' sa' sb' A' B').
Proof.
  pose proof (annotated_prod_decl hP) as hj.
  pose proof (annotated_prod_decl hP') as hj'.
  pose proof (inversion_Prod_codom hP) as tCod.
  pose proof (inversion_Prod_codom hP') as tCod'.
  pose proof (conv_boundary_vass_typ hj) as tA.
  pose proof (conv_boundary_vass_typ hj') as tA'.
  pose proof (typing_wf_sort w tA) as wsa.
  pose proof (typing_wf_sort w tA') as wsa'.
  pose proof (typing_wf_sort w tCod) as wsb.
  pose proof (typing_wf_sort w tCod') as wsb'.
  destruct (chain_upper_conversion domains tA tA') as [[cd [lcd lcd']] cUpDom].
  destruct (chain_upper_conversion codomains tCod hB') as [[c0 [lc0 lc0']] cUpCod].
  pose proof (leq_sort_product (global_ext_constraints Σ) sa sb) as lsb.
  pose proof (leq_sort_product (global_ext_constraints Σ) sa' sb') as lsb'.
  assert (lc0P : leq_sort (global_ext_constraints Σ) c0 (Sort.sort_of_product sa sb))
    by (transitivity sb; assumption).
  assert (lc0P' : leq_sort (global_ext_constraints Σ) c0 (Sort.sort_of_product sa' sb'))
    by (transitivity sb'; assumption).
  destruct (leq_sort_sup_of_common _ c0 _ _ lc0P lc0P') as [lPU lPU'].
  set (U := Sort.sup (Sort.sort_of_product sa sb) (Sort.sort_of_product sa' sb')) in *.
  pose proof (wf_sort_sup (wf_sort_product wsa wsb) (wf_sort_product wsa' wsb')) as wU.
  change (wf_sort Σ U) in wU.
  assert (lsbU : leq_sort (global_ext_constraints Σ) sb U)
    by (transitivity (Sort.sort_of_product sa sb); assumption).
  assert (lsbU' : leq_sort (global_ext_constraints Σ) sb' U)
    by (transitivity (Sort.sort_of_product sa' sb'); assumption).
  pose proof (cUpCod U wU lsbU lsbU') as cCodU.
  pose proof (type_Prod _ _ _ _ _ _ _ hj tCod) as tPiP.
  pose proof (type_Prod _ _ _ _ _ _ _ hj' tCod') as tPiP'.
  pose proof (conv_up_Prod typing Σ Γ  na A B sa sb U hj tCod wU lPU) as cL.
  pose proof (conv_up_Prod typing Σ Γ  na' A' B' sa' sb' U hj' tCod' wU lPU') as cR.
  pose proof (prod_lifted_comparison w Γ na na' sa sa' sb sb' cd U
    A A' B B' hj hj' annots tCod domains lcd lcd' cUpDom wU lPU lPU'
    cCodU (conv_typing w _  _ _ _ cL).2
    (conv_typing w _  _ _ _ cR).2) as cMidU.
  apply (chain_raise tPiP wU lPU).
  apply (chain_cons (existT _ U cL)).
  apply (chain_cons (existT _ U cMidU)).
  apply (chain_cons (existT _ U (conv_Sym typing Σ Γ  _ _ _ cR))).
  apply (chain_lower tPiP' wU lPU').
  apply chain_nil.
Qed.

(** Two applications of one arity to one argument, at convertible
    annotations. *)
Lemma app_annot_conv {Γ na sA sA' A A' l l' f y} :
  eq_sort Σ sA sA' -> wf_sort Σ sA' -> eq_sort Σ l l' -> wf_sort Σ l' ->
  conv Γ A A' (tSort sA) ->
  typing Σ Γ f (tProd na sA (Sort.super l) A (tSort l)) -> typing Σ Γ y A ->
  conv Γ (tApp na sA (Sort.super l) A (tSort l) f y)
    (tApp na sA' (Sort.super l') A' (tSort l') f y) (tSort l).
Proof.
  intros esA wA' el wl' cA hf hy.
  destruct (PCUICAnnotatedTypingBoundary.annotated_typing_boundary hf) as [sP hP].
  destruct (PCUICAlphaAdmissible.inversion_tProd hP) as [hj hB].
  match goal with |- convSpec0 _ _ _ ?a ?b _ =>
    change (conv Γ a b ((tSort l) {0 := y})) end.
  eapply conv_App.
  - reflexivity.
  - exact esA.
  - exact wA'.
  - apply PCUICConversionBoundary.compare_sort_super'. exact el.
  - apply wf_sort_super. exact wl'.
  - exact hj.
  - exact cA.
  - eapply conv_Sym. eapply conv_Sort.
    + exact (typing_wf_local hB).
    + exact wl'.
    + exact (sort_typing_wf_sort _ _ _ hB).
    + symmetry. exact el.
  - exact (conv_Refl typing Σ Γ _ _ hf).
  - exact (conv_Refl typing Σ Γ _ _ hy).
Qed.

Import ssreflect.

(** The arguments of two chain related nodes at equal instances convert
    pairwise.  The chain of an arity entry is used at the variable of the
    binder eta introduces, hence the second, weakened, family of chains
    (TO_REVIEW note 139). *)
Lemma args_chain_eq_conv {Γ} u u' (tel : context) :
  (forall l : sort, eq_sort Σ (subst_instance_sort u l) (subst_instance_sort u' l)) ->
  forall pre s s' args args',
    movable_tel pre tel = true ->
    (forall j l, nth_error pre j = Some (tSort l) ->
       ∑ x x', (nth_error s j = Some x) × (nth_error s' j = Some x') ×
         conv Γ x x' (tSort (subst_instance_sort u l))) ->
    args_chain Σ Γ u u' s s' tel args args' ->
    (forall na so X, wf_local Σ (Γ ,, vass na so X) ->
       args_chain Σ (Γ ,, vass na so X) u u' (map (lift0 1) s) (map (lift0 1) s') tel
         (map (lift0 1) args) (map (lift0 1) args')) ->
    ctx_inst (typing Σ) Γ args (subst_telescope s 0 (subst_instance u tel)) ->
    ctx_inst (typing Σ) Γ args' (subst_telescope s' 0 (subst_instance u' tel)) ->
    conv_ctx_inst (fun Δ t v T => conv Δ t v T) Γ args args'
      (subst_telescope s 0 (subst_instance u tel)).
Proof.
  intros heq.
  induction tel as [|d tel0 ih]; intros pre s s' args args' hm hinv hch hlift ha hb.
  - cbn in ha, hb |- *. depelim ha. depelim hb. constructor.
  - cbn [movable_tel] in hm. apply andb_true_iff in hm as [hd hm].
    destruct d as [na [b|] ty sd]; cbn in hd, hm; [discriminate|].
    rewrite PCUICUnivSubst.subst_instance_cons subst_telescope_cons in ha. cbn in ha.
    rewrite PCUICUnivSubst.subst_instance_cons subst_telescope_cons in hb. cbn in hb.
    rewrite PCUICUnivSubst.subst_instance_cons subst_telescope_cons. cbn.
    depelim ha. depelim hb.
    rewrite -(subst_app_telescope [_] s 0) in ha.
    rewrite -(subst_app_telescope [_] s' 0) in hb.
    match goal with h : typing _ _ ?a (subst0 s _), h' : typing _ _ ?a' (subst0 s' _) |- _ =>
      rename h into tya; rename h' into tya'; rename a into a0; rename a' into a0' end.
    destruct (PCUICNormalComparisonSteps.args_chain_cons_inv hch) as [ech hch0].
    cbn [decl_type] in ech.
    assert (hlift0 : forall na0 so X, wf_local Σ (Γ ,, vass na0 so X) ->
      args_chain Σ (Γ ,, vass na0 so X) u u' (map (lift0 1) (a0 :: s))
        (map (lift0 1) (a0' :: s')) tel0 (map (lift0 1) inst) (map (lift0 1) inst0)).
    { intros na0 so X wfX.
      exact (PCUICNormalComparisonSteps.args_chain_cons_inv (hlift na0 so X wfX)).2. }
    destruct (PCUICAnnotatedTypingBoundary.annotated_typing_boundary tya) as [Su hTu].
    destruct (PCUICAnnotatedTypingBoundary.annotated_typing_boundary tya') as [Su' hTu'].
    assert (centry : conv Γ a0 a0' (subst0 s (subst_instance u ty)) ×
      (forall j l, nth_error (PCUICEraseAnnotations.erase_annotations ty :: pre) j = Some (tSort l) ->
       ∑ x x', (nth_error (a0 :: s) j = Some x) × (nth_error (a0' :: s') j = Some x') ×
         conv Γ x x' (tSort (subst_instance_sort u l)))).
    { destruct (entry_movable_inv _ _ hd)
        as [[[[l e]|[j [lA [e hj]]]]|[n0 [sa0 [sb0 [j [l [lA [e hj]]]]]]]]|[hfo hns]].
      + (* a sort *)
        pose proof (shape_sort w norm inj hTu l e) as ec.
        unfold entry_chain in ech. rewrite ec in ech.
        pose proof (along_lower ty _ _ _ _ _ _ hTu tya) as tya0.
        rewrite ec subst_inst_sort in tya0.
        pose proof (along_lower ty _ _ _ _ _ _ hTu' tya') as tya0'.
        rewrite ec subst_inst_sort in tya0'.
        assert (c0 : conv Γ a0 a0' (tSort (subst_instance_sort u l))).
        { refine (chain_conversion_at_sort w norm inj hComp (ech _ tya0) tya0 tya0' _).
          apply normal_sort_eqb_spec. apply heq. }
        split.
        * pose proof (along_chain_to ty _ _ _ _ _ hTu) as c.
          rewrite ec subst_inst_sort in c.
          exact (PCUICTowerNormal.chain_conv w (chain_sym c) c0).
        * intros [|j0] l0 e0; cbn in e0 |- *; [|exact (hinv j0 l0 e0)].
          rewrite e in e0. injection e0 as <-. exists a0, a0'. repeat split. exact c0.
      + (* an earlier variable *)
        pose proof (shape_rel w norm inj hTu j e) as ec.
        unfold entry_chain in ech. rewrite ec in ech.
        split; [exact (ech _ tya)|].
        intros [|j0] l0 e0; cbn in e0 |- *;
          [rewrite e in e0; discriminate e0|exact (hinv j0 l0 e0)].
      + (* an arity over an earlier sort entry *)
        split.
        2:{ intros [|j0] l0 e0; cbn in e0 |- *;
              [rewrite e in e0; discriminate e0|exact (hinv j0 l0 e0)]. }
        destruct (shape_prod w norm inj hTu _ _ _ _ _ e) as [na0 [sA [sB [D [C [ec [eD eC]]]]]]].
        destruct (hinv j lA hj) as (x & x' & hx & hx' & cX).
        destruct (along_typed ty _ _ _ _ _ hTu) as [Pu hPu].
        rewrite ec subst_inst_prod in hPu.
        destruct (PCUICAlphaAdmissible.inversion_tProd hPu) as [hjDu hCu].
        destruct (along_typed ty _ _ _ _ _ hTu') as [Pu' hPu'].
        rewrite ec subst_inst_prod in hPu'.
        destruct (PCUICAlphaAdmissible.inversion_tProd hPu') as [hjDu' hCu'].
        pose proof (PCUICProductChains.vass_s_sorted hjDu) as tDu.
        pose proof (PCUICProductChains.vass_s_sorted hjDu') as tDu'.
        pose proof (shape_rel w norm inj tDu j eD) as cD.
        pose proof (shape_sort w norm inj hCu l eC) as cC.
        assert (chD : Chain Σ Γ (subst s 0 D@[u]) x).
        { pose proof (along_chain_to D _ _ _ _ _ tDu) as c. rewrite cD in c.
          change (subst s 0 (tRel j)@[u]) with (subst0 s (tRel j)) in c.
          rewrite (subst0_rel_nth _ _ _ hx) in c. exact c. }
        assert (chD' : Chain Σ Γ (subst s' 0 D@[u']) x').
        { pose proof (along_chain_to D _ _ _ _ _ tDu') as c. rewrite cD in c.
          change (subst s' 0 (tRel j)@[u']) with (subst0 s' (tRel j)) in c.
          rewrite (subst0_rel_nth _ _ _ hx') in c. exact c. }
        pose proof (chain_trans chD (chain_trans
          (PCUICQuotReductRetyping.chain_of_conv cX) (chain_sym chD'))) as chDD.
        pose proof (along_lower ty _ _ _ _ _ _ hTu tya) as tyc.
        rewrite ec subst_inst_prod in tyc.
        pose proof (along_lower ty _ _ _ _ _ _ hTu' tya') as tyc'.
        rewrite ec subst_inst_prod in tyc'.
        pose (V := vass na0 (subst_instance_sort u sA) (subst s 0 D@[u])).
        pose proof (typing_wf_local hCu) as wfL.
        pose proof (typing_wf_local hCu') as wfR.
        pose proof (normal_ctx_bridge_vass_chain w
          (normal_ctx_bridge_refl (typing_wf_local tya)) wfL wfR chDD) as hbr1.
        pose proof (normal_ctx_bridge_typing w hbr1 hCu') as hCu'V.
        pose proof (along_chain_to C _ _ _ _ _ hCu) as c1.
        rewrite cC subst_inst_sort in c1.
        assert (chC : Chain Σ (Γ ,, V) (subst s 1 C@[u]) (subst s' 1 C@[u'])).
        { pose proof (along_chain_to C _ _ _ _ _ hCu'V) as c2.
          rewrite cC subst_inst_sort in c2.
          destruct (along_typed C _ _ _ _ _ hCu) as [q hq]. rewrite cC subst_inst_sort in hq.
          destruct (along_typed C _ _ _ _ _ hCu'V) as [q' hq']. rewrite cC subst_inst_sort in hq'.
          refine (chain_trans c1 (chain_trans (chain_cons (_; _) (chain_nil _ _ _)) (chain_sym c2))).
          eapply conv_Sort;
            [exact wfL|exact (sort_typing_wf_sort _ _ _ hq)|exact (sort_typing_wf_sort _ _ _ hq')|apply heq]. }
        pose proof (product_chain_lifted hPu hPu' ltac:(reflexivity) chDD hCu'V chC) as chPP.
        pose proof (chain_retype w (chain_sym chPP) tyc') as tycP.
        pose proof (normal_eta_body_typing w Γ _ _ _ _ _ a0 hCu tyc) as tL0.
        pose proof (normal_eta_body_typing w Γ _ _ _ _ _ a0' hCu tycP) as tR0.
        pose proof (along_lower C _ _ _ _ _ _ hCu tL0) as tL. rewrite cC subst_inst_sort in tL.
        pose proof (along_lower C _ _ _ _ _ _ hCu tR0) as tR. rewrite cC subst_inst_sort in tR.
        pose proof (PCUICNormalComparisonSteps.args_chain_cons_inv (hlift _ _ _ wfL)).1 as eL.
        cbn [decl_type] in eL. unfold entry_chain in eL.
        rewrite ec in eL. cbv beta iota in eL. rewrite cD cC in eL. cbv beta iota in eL.
        rewrite -(PCUICNormalComparisonSteps.tower_rel_lift D s u j x 1 cD hx)
          -(PCUICNormalComparisonSteps.tower_rel_lift D s' u' j x' 1 cD hx')
          -(PCUICNormalComparisonSteps.tower_sort_closed C l cC s 1 u 1 1 (map (lift0 1) s) 1)
          -(PCUICNormalComparisonSteps.tower_sort_closed C l cC s' 1 u' 1 1 (map (lift0 1) s') 1) in eL.
        pose proof (eL _ _ tL) as chMid.
        destruct (chain_target_sorted w chMid _ tL) as [SR tM].
        assert (hRel : typing Σ (Γ ,, V) (tRel 0) (lift0 1 (subst s 0 D@[u])))
          by exact (type_Rel Σ _ 0 V wfL eq_refl).
        assert (hRel' : typing Σ (Γ ,, V) (tRel 0) (lift0 1 (subst s' 0 D@[u'])))
          by exact (chain_retype w (chain_weakening_0 w (Γ' := [V]) wfL chDD) hRel).
        assert (tycW' : typing Σ (Γ ,, V) (lift0 1 a0')
          (tProd na0 (subst_instance_sort u' sA) (subst_instance_sort u' sB)
             (lift0 1 (subst s' 0 D@[u'])) (lift 1 1 (subst s' 1 C@[u']))))
          by exact (weakening Σ Γ [V] _ _ w wfL tyc').
        assert (tycPW : typing Σ (Γ ,, V) (lift0 1 a0')
          (tProd na0 (subst_instance_sort u sA) (subst_instance_sort u sB)
             (lift0 1 (subst s 0 D@[u])) (lift 1 1 (subst s 1 C@[u]))))
          by exact (weakening Σ Γ [V] _ _ w wfL tycP).
        assert (chPW : Chain Σ (Γ ,, V)
          (tProd na0 (subst_instance_sort u' sA) (subst_instance_sort u' sB)
             (lift0 1 (subst s' 0 D@[u'])) (lift 1 1 (subst s' 1 C@[u'])))
          (tProd na0 (subst_instance_sort u sA) (subst_instance_sort u sB)
             (lift0 1 (subst s 0 D@[u])) (lift 1 1 (subst s 1 C@[u]))))
          by exact (chain_weakening_0 w (Γ' := [V]) wfL (chain_sym chPP)).
        pose proof (PCUICQuotReductRetyping.conv_app_step w norm inj (na'' := na0) tM tycPW chPW
          (conv_Refl typing Σ _ _ _ tycW') (conv_Refl typing Σ _ _ _ hRel')) as cR.
        pose proof (conversion_retype w cR tM) as cR1.
        pose proof (chain_trans chMid (PCUICQuotReductRetyping.chain_of_conv cR1)) as full.
        pose proof (chain_conversion_at_sort w norm inj hComp full tL tR
          (normal_sort_eqb_refl _ _)) as cbody0.
        pose proof (PCUICTowerNormal.chain_conv w (chain_sym c1) cbody0) as cbody.
        pose proof (conv_η_fun typing Σ Γ na0 a0 a0' _ _ _ _ hjDu hCu tyc tycP cbody) as cP.
        pose proof (along_chain_to ty _ _ _ _ _ hTu) as cT.
        rewrite ec subst_inst_prod in cT.
        exact (PCUICTowerNormal.chain_conv w (chain_sym cT) cP).
      + (* an argument free closed node *)
        assert (ech' : forall T, typing Σ Γ a0 T -> conv Γ a0 a0' T).
        { revert ech hfo. unfold entry_chain. rewrite -PCUICErasedMovable.ea_up_core.
          destruct (PCUICEraseAnnotations.up_core ty); cbn; intros h hf;
            first [discriminate hf | exact h]. }
        split; [exact (ech' _ tya)|].
        intros [|j0] l0 e0; cbn in e0 |- *; [|exact (hinv j0 l0 e0)].
        injection e0 as e0. destruct (hns _ e0). }
    destruct centry as [c0 hinv0].
    constructor; [exact c0|].
    rewrite -(subst_app_telescope [_] s 0).
    exact (ih (PCUICEraseAnnotations.erase_annotations ty :: pre) (a0 :: s) (a0' :: s') _ _ hm hinv0 hch0 hlift0 ha hb).
Qed.

(** Two convertible nodes of a block with a variance have chain related
    arguments, whichever way their conversion was derived. *)
Lemma ind_nodes_args_chain {Γ ind u u' args args' md id v s s' S} :
  declared_inductive Σ ind md id -> ind_var ind md id = Some v ->
  typing Σ Γ (tInd ind u args) (tSort s) -> typing Σ Γ (tInd ind u' args') (tSort s') ->
  conv Γ (tInd ind u args) (tInd ind u' args') (tSort S) ->
  ind_args_chain Σ Γ md id u u' args args'.
Proof.
  intros hd hv hL hR c.
  pose proof (inj Γ _ _ s s' S (C.dn_whnf_ind Σ Γ ind u args)
    (C.dn_whnf_ind Σ Γ ind u' args') hL hR c) as ag.
  destruct (deep_ind_agreement_left ag)
    as [(u0 & a0 & md0 & id0 & e & hd0 & cu & cu' & cmp & ci)
       |(u0 & a0 & md0 & id0 & v0 & hd0 & hv0 & cu & cu' & cmp & ch & [e|(sb & s1 & e)])].
  - injection e as <- <-.
    pose proof hd as g. pose proof hd0 as g0.
    unshelve eapply declared_inductive_to_gen in g, g0; tea.
    destruct (PCUICGlobalEnv.declared_inductive_inj g g0) as [e1 e2]. subst md0 id0.
    exact (ind_chain_of_ctx_inst w (typing_wf_local hL) hd hv cu cu' cmp ci).2.
  - injection e as <- <-.
    pose proof hd as g. pose proof hd0 as g0.
    unshelve eapply declared_inductive_to_gen in g, g0; tea.
    destruct (PCUICGlobalEnv.declared_inductive_inj g g0) as [e1 e2]. subst md0 id0.
    exact ch.
  - discriminate e.
Qed.

(** At equal instances the arguments of two convertible nodes convert
    pairwise, also in a block with a variance (TO_REVIEW note 139). *)
Lemma ind_nodes_eq_walk {Γ ind u u' args args' md id s s' S} :
  declared_inductive Σ ind md id ->
  PCUICEquality.cmp_universe_instance (eq_universe Σ) u u' ->
  typing Σ Γ (tInd ind u args) (tSort s) -> typing Σ Γ (tInd ind u' args') (tSort s') ->
  conv Γ (tInd ind u args) (tInd ind u' args') (tSort S) ->
  conv_ctx_inst (fun Δ t v T => conv Δ t v T) Γ args args'
    (List.rev (ind_telescope md id u)).
Proof.
  intros hd hu hL hR c.
  destruct (ind_var ind md id) as [v|] eqn:hv.
  2:{ pose proof (inj Γ _ _ s s' S (C.dn_whnf_ind Σ Γ ind u args)
        (C.dn_whnf_ind Σ Γ ind u' args') hL hR c) as ag.
      destruct (deep_ind_agreement_left ag)
        as [(u0 & a0 & md0 & id0 & e & hd0 & cu & cu' & cmp & ci)
           |(u0 & a0 & md0 & id0 & v0 & hd0 & hv0 & _)].
      all: pose proof hd as g; pose proof hd0 as g0;
        unshelve eapply declared_inductive_to_gen in g, g0; tea;
        destruct (PCUICGlobalEnv.declared_inductive_inj g g0) as [e1 e2]; subst md0 id0.
      - injection e as <- <-. exact ci.
      - congruence. }
  pose proof (ind_nodes_args_chain hd hv hL hR c) as ch.
  destruct (typing_ind_args hL _ _ _ eq_refl) as (md1 & id1 & hd1 & cu & ha).
  destruct (typing_ind_args hR _ _ _ eq_refl) as (md2 & id2 & hd2 & cu' & hb).
  pose proof hd as g. pose proof hd1 as g1. pose proof hd2 as g2.
  unshelve eapply declared_inductive_to_gen in g, g1, g2; tea.
  destruct (PCUICGlobalEnv.declared_inductive_inj g g1) as [e1 e2]. subst md1 id1.
  destruct (PCUICGlobalEnv.declared_inductive_inj g g2) as [e1 e2]. subst md2 id2.
  unfold ind_telescope in ha, hb |- *.
  rewrite PCUICUnivSubst.rev_subst_instance in ha.
  rewrite PCUICUnivSubst.rev_subst_instance in hb.
  rewrite PCUICUnivSubst.rev_subst_instance.
  rewrite -(subst_telescope_empty 0 (subst_instance u _)) in ha.
  rewrite -(subst_telescope_empty 0 (subst_instance u' _)) in hb.
  rewrite -(subst_telescope_empty 0 (subst_instance u _)).
  refine (args_chain_eq_conv u u' _ _ [] [] [] args args' _ _ ch _ ha hb).
  - intro l. exact (PCUICUnivSubstitutionConv.eq_sort_SubstUnivPreserving _ l u u' hu).
  - exact (ind_movable_tel _ _ _ (ind_var_movable _ _ _ _ hv).1).
  - intros j l e. destruct j; discriminate e.
  - intros na so X wfX.
    pose proof (weakening_convSpec0 (wfΣ := w) (Γ := Γ) (Γ' := [])
      (Γ'' := [vass na so X]) wfX (typing_closed_context hL) c) as c1.
    pose proof (weakening Σ Γ [vass na so X] _ _ w wfX hL) as hL1.
    pose proof (weakening Σ Γ [vass na so X] _ _ w wfX hR) as hR1.
    cbn in c1, hL1, hR1.
    exact (ind_nodes_args_chain hd hv hL1 hR1 c1).
Qed.

(** Two types of one term whose sorts agree convert: unicity of typing up
    to a chain, collapsed at one sort.  This replaces the comparison of two
    node types of the computational soundness file, which no longer holds
    at different sorts (TO_REVIEW notes 132, 139). *)
Lemma typing_types_conv_at_sort {Γ t A B s s'} :
  typing Σ Γ t A -> typing Σ Γ t B ->
  typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort s') ->
  normal_sort_eqb Σ s s' = true ->
  conv Γ A B (tSort s).
Proof.
  intros hA hB sA sB e.
  exact (chain_conversion_at_sort w norm inj hComp
    (PCUICAnnotatedTypingUnique.typing_unique w Γ t A B hA hB) sA sB e).
Qed.

(** Two node types of one term at equal instances convert. *)
Lemma ind_types_conv {Γ t i u u' l l' md id s} :
  declared_inductive Σ i md id ->
  PCUICEquality.cmp_universe_instance (eq_universe Σ) u u' ->
  typing Σ Γ t (tInd i u l) -> typing Σ Γ t (tInd i u' l') ->
  typing Σ Γ (tInd i u l) (tSort s) ->
  conv Γ (tInd i u l) (tInd i u' l') (tSort s).
Proof.
  intros hd hu hA hB sA.
  destruct (PCUICAnnotatedTypingBoundary.annotated_typing_boundary hB) as [s0 sB].
  pose proof (PCUICComputationalNormalSound.ComputationalSoundness.annotated_ind_node_sort w hd sA) as pA.
  pose proof (PCUICComputationalNormalSound.ComputationalSoundness.annotated_ind_node_sort w hd sB) as pB.
  refine (PCUICNormalSound.conversion_retype w (typing_types_conv_at_sort hA hB pA pB _) sA).
  apply normal_sort_eqb_spec.
  exact (PCUICUnivSubstitutionConv.eq_sort_SubstUnivPreserving _ _ u u' hu).
Qed.

(** Two nodes of a movable block with related instances whose arguments
    agree entry by entry, here and under any one binder, are related by a
    chain: the argument forms agree by the completeness of the comparison,
    and equal forms give convertible lifts at a common upper sort
    (TO_REVIEW notes 140.2, item 2, and 143). *)
Lemma ind_nodes_chain {Γ i u u' args args' md id v s s'} :
  declared_inductive Σ i md id -> ind_var i md id = Some v ->
  typing Σ Γ (tInd i u args) (tSort s) -> typing Σ Γ (tInd i u' args') (tSort s') ->
  PCUICEquality.cmp_universe_instance_variance (eq_universe Σ) v u u' ->
  ind_args_chain Σ Γ md id u u' args args' ->
  (forall na so X, wf_local Σ (Γ ,, vass na so X) ->
     ind_args_chain Σ (Γ ,, vass na so X) md id u u'
       (map (lift0 1) args) (map (lift0 1) args')) ->
  Chain Σ Γ (tInd i u args) (tInd i u' args').
Proof.
  intros hd hv tL tR cmp ach hlift.
  pose proof (ComputationalSoundness.annotated_ind_node_sort w hd tL) as tL0.
  pose proof (ComputationalSoundness.annotated_ind_node_sort w hd tR) as tR0.
  destruct (comparison_ind_args_normalization w norm hd tL) as [n hn].
  destruct (comparison_ind_args_normalization w norm hd tR) as [m hm].
  pose proof (normal_ctx_bridge_refl (Σ := Σ) (typing_wf_local tL)) as bridge.
  destruct (PCUICNormalSound.ind_var_some _ _ _ _ hv) as [hmov _].
  destruct (joint_comparison_induction w norm inj hComp
    (S (PCUICNormalRenaming.nf_size (el_args u (ind_declared_telescope md id) n))))
    as [types [terms _]].
  pose proof (el_comparison_below_of_type w norm inj _ types terms) as els.
  assert (eargs : normal_form_eqb Σ (el_args u (ind_declared_telescope md id) n)
    (el_args u' (ind_declared_telescope md id) m) = true).
  { refine (PCUICNormalComparisonSteps.indV_args_comparison w norm inj u u'
      (ind_declared_telescope md id) els terms
      [] [] [] Γ Γ args args' n m bridge (ind_movable_tel _ _ _ hmov) _
      ach hlift _ _ _).
    - intros j l e. destruct j; discriminate e.
    - unfold ind_telescope in hn. rewrite PCUICUnivSubst.rev_subst_instance in hn.
      rewrite <- (subst_telescope_empty 0 (subst_instance u _)) in hn. exact hn.
    - unfold ind_telescope in hm. rewrite PCUICUnivSubst.rev_subst_instance in hm.
      rewrite <- (subst_telescope_empty 0 (subst_instance u' _)) in hm. exact hm.
    - lia. }
  pose proof (normal_derivation_comparison_sound_full w norm inj _ hn) as full.
  cbn [normal_comparison_full_property] in full.
  pose proof (certified_argsV _ hn) as hV. cbn [argsV_of_property] in hV.
  specialize (hV u (ind_declared_telescope md id) full.1 full.2).
  pose proof (PCUICNormalComparisonSteps.masked_instance_cmp_eqb _ _ _ cmp) as masks.
  pose proof (typing_wf_sort w tL0) as wL. pose proof (typing_wf_sort w tR0) as wR.
  assert (upper : ∑ U, wf_sort Σ U ×
    leq_sort (global_ext_constraints Σ) (subst_instance_sort u id.(ind_sort)) U ×
    leq_sort (global_ext_constraints Σ) (subst_instance_sort u' id.(ind_sort)) U).
  { change (wf_sort Σ (subst_instance_sort u id.(ind_sort))) in wL.
    change (wf_sort Σ (subst_instance_sort u' id.(ind_sort))) in wR.
    destruct (ind_sort id) as [| |l]; cbn [subst_instance_sort] in *.
    - exists sSProp. split; [exact wL|split; reflexivity].
    - exists sProp. split; [exact wL|split; reflexivity].
    - eexists (Sort.sup (sType _) (sType _)). split; [exact (wf_sort_sup wL wR)|].
      split; [apply leq_sort_sup_l|apply leq_sort_sup_r]. }
  destruct upper as [U [wU [lU lU']]].
  pose proof (indV_upper w norm inj Γ Γ i u u' args args' md id v n m _ _ U bridge hd hv tL tR
    hn hm masks eargs hV wU lU lU') as cv.
  apply (chain_raise tL0 wU lU).
  apply (chain_cons (existT _ U cv)).
  apply (chain_lower tR0 wU lU').
  apply chain_nil.
Qed.


(** ** The argument facts of two nodes of a movable block

    The executable comparison of two nodes of a movable block decides, entry
    by entry, facts that hold here and under any one binder: the weakened
    family is what the arity entries of a later comparison of forms read
    (TO_REVIEW note 143). *)
Definition entry_goal Γ u u' s s' ty a a' : Type :=
  entry_chain Σ Γ u u' s s' ty a a' ×
  (forall na so X, wf_local Σ (Γ ,, vass na so X) ->
     entry_chain Σ (Γ ,, vass na so X) u u' (map (lift0 1) s) (map (lift0 1) s') ty
       (lift0 1 a) (lift0 1 a')).

Definition args_goal Γ u u' s s' tel args args' : Type :=
  args_chain Σ Γ u u' s s' tel args args' ×
  (forall na so X, wf_local Σ (Γ ,, vass na so X) ->
     args_chain Σ (Γ ,, vass na so X) u u' (map (lift0 1) s) (map (lift0 1) s') tel
       (map (lift0 1) args) (map (lift0 1) args')).

Lemma args_goal_nil Γ u u' s s' : args_goal Γ u u' s s' [] [] [].
Proof. split; [constructor|intros; constructor]. Qed.

Lemma args_goal_cons {Γ u u' s s' d tel a a' args args'} :
  entry_goal Γ u u' s s' d.(decl_type) a a' ->
  args_goal Γ u u' (a :: s) (a' :: s') tel args args' ->
  args_goal Γ u u' s s' (d :: tel) (a :: args) (a' :: args').
Proof.
  intros [e el] [t tl]. split; [constructor; assumption|].
  intros na so X wfX. cbn [map].
  constructor; [exact (el na so X wfX)|exact (tl na so X wfX)].
Qed.

Lemma args_goal_cons_inv {Γ u u' s s' d tel a a' args args'} :
  args_goal Γ u u' s s' (d :: tel) (a :: args) (a' :: args') ->
  entry_goal Γ u u' s s' d.(decl_type) a a' ×
  args_goal Γ u u' (a :: s) (a' :: s') tel args args'.
Proof.
  intros [t tl].
  destruct (PCUICNormalComparisonSteps.args_chain_cons_inv t) as [e t0].
  split; split; [exact e| |exact t0|].
  - intros na so X wfX.
    exact (fst (PCUICNormalComparisonSteps.args_chain_cons_inv (tl na so X wfX))).
  - intros na so X wfX.
    exact (snd (PCUICNormalComparisonSteps.args_chain_cons_inv (tl na so X wfX))).
Qed.

Lemma args_goal_lengths {Γ u u' s s' tel args args'} :
  args_goal Γ u u' s s' tel args args' -> #|args| = #|tel| /\ #|args'| = #|tel|.
Proof.
  intros [t _]. induction t as [|? ? ? ? ? ? ? ? _ _ [ih ih']]; cbn; [split; reflexivity|].
  split; congruence.
Qed.

Lemma entry_goal_sort {Γ u u' s s' ty l a a'} :
  PCUICEraseAnnotations.up_core ty = tSort l ->
  Chain Σ Γ a a' -> entry_goal Γ u u' s s' ty a a'.
Proof.
  intros e ch. unfold entry_goal, entry_chain. rewrite e. split; [intros S _; exact ch|].
  intros na so X wfX S _.
  exact (chain_weakening_0 w (Γ' := [vass na so X]) wfX ch).
Qed.

Lemma entry_goal_sort_inv {Γ u u' s s' ty l a a' S} :
  PCUICEraseAnnotations.up_core ty = tSort l ->
  entry_goal Γ u u' s s' ty a a' -> typing Σ Γ a (tSort S) -> Chain Σ Γ a a'.
Proof.
  intros e [h _] ha. unfold entry_chain in h. rewrite e in h. exact (h S ha).
Qed.

(** An entry is ORDINARY when its declared type, read under its lifts, is
    neither a sort nor an arity over a variable: this is the last case of
    [entry_chain] (TO_REVIEW note 159). *)
Definition entry_other (ty : term) : Prop :=
  match PCUICEraseAnnotations.up_core ty with
  | tSort _ => False
  | tProd _ _ _ D C =>
      match PCUICEraseAnnotations.up_core D with
      | tRel _ =>
          match PCUICEraseAnnotations.up_core C with
          | tSort _ => False
          | _ => True
          end
      | _ => True
      end
  | _ => True
  end.

Lemma entry_goal_other {Γ u u' s s' ty a a' T} :
  entry_other ty -> typing Σ Γ a T -> convSpec0 typing Σ Γ a a' T ->
  entry_goal Γ u u' s s' ty a a'.
Proof.
  intros ho ha cv.
  assert (here : forall T', typing Σ Γ a T' -> convSpec0 typing Σ Γ a a' T')
    by (intros T' ha'; exact (conversion_retype w cv ha')).
  assert (there : forall na so X, wf_local Σ (Γ ,, vass na so X) ->
    forall T', typing Σ (Γ ,, vass na so X) (lift0 1 a) T' ->
      convSpec0 typing Σ (Γ ,, vass na so X) (lift0 1 a) (lift0 1 a') T').
  { intros na so X wfX T' ha'.
    refine (conversion_retype w _ ha').
    exact (weakening_convSpec0 (wfΣ := w) (Γ := Γ) (Γ' := []) (Γ'' := [vass na so X])
      wfX (wf_local_closed_context (typing_wf_local ha)) cv). }
  unfold entry_goal, entry_chain. unfold entry_other in ho.
  destruct (PCUICEraseAnnotations.up_core ty) as [| | | | | ? ? ? D C | | | | | | | | | | | | | ];
    try (split; [exact here|exact there]); try (exfalso; exact ho).
  destruct (PCUICEraseAnnotations.up_core D);
    try (split; [exact here|exact there]).
  destruct (PCUICEraseAnnotations.up_core C);
    try (split; [exact here|exact there]). exfalso; exact ho.
Qed.

Lemma entry_goal_other_inv {Γ u u' s s' ty a a' T} :
  entry_other ty -> entry_goal Γ u u' s s' ty a a' -> typing Σ Γ a T ->
  convSpec0 typing Σ Γ a a' T.
Proof.
  intros ho [h _] ha. revert T ha. unfold entry_chain in h. unfold entry_other in ho.
  destruct (PCUICEraseAnnotations.up_core ty) as [| | | | | ? ? ? D C | | | | | | | | | | | | | ];
    try exact h; try (exfalso; exact ho).
  destruct (PCUICEraseAnnotations.up_core D); try exact h.
  destruct (PCUICEraseAnnotations.up_core C); try exact h. exfalso; exact ho.
Qed.

(** A chain of two nodes gives the facts of their arguments: the chain
    weakens, and the weakened chain is inverted again. *)
Lemma ind_nodes_goal {Γ i u u' args args' md id v s s'} :
  declared_inductive Σ i md id -> ind_var i md id = Some v ->
  typing Σ Γ (tInd i u args) (tSort s) -> typing Σ Γ (tInd i u' args') (tSort s') ->
  Chain Σ Γ (tInd i u args) (tInd i u' args') ->
  PCUICEquality.cmp_universe_instance_variance (eq_universe Σ) v u u' ×
  args_goal Γ u u' [] [] (ind_declared_telescope md id) args args'.
Proof.
  intros hd hv tL tR ch.
  destruct (PCUICNormalComparisonSteps.ind_chain_core_right w norm inj tL hd hv tR
    (C.dn_whnf_ind Σ Γ i u' args') ch) as (u2 & args2 & core2 & cmp & ach).
  cbn [lift_core] in core2. injection core2 as <- <-.
  split; [exact cmp|]. split; [exact ach|].
  intros na so X wfX.
  assert (tLW : typing Σ (Γ ,, vass na so X) (tInd i u (map (lift0 1) args)) (tSort s))
    by exact (weakening Σ Γ [vass na so X] _ _ w wfX tL).
  assert (tRW : typing Σ (Γ ,, vass na so X) (tInd i u' (map (lift0 1) args')) (tSort s'))
    by exact (weakening Σ Γ [vass na so X] _ _ w wfX tR).
  assert (chW : Chain Σ (Γ ,, vass na so X) (tInd i u (map (lift0 1) args))
    (tInd i u' (map (lift0 1) args')))
    by exact (chain_weakening_0 w (Γ' := [vass na so X]) wfX ch).
  destruct (PCUICNormalComparisonSteps.ind_chain_core_right w norm inj tLW hd hv tRW
    (C.dn_whnf_ind Σ _ i u' (map (lift0 1) args')) chW)
    as (u3 & args3 & core3 & _ & ach3).
  cbn [lift_core] in core3. injection core3 as <- <-. exact ach3.
Qed.

Lemma ind_nodes_goal_chain {Γ i u u' args args' md id v s s'} :
  declared_inductive Σ i md id -> ind_var i md id = Some v ->
  typing Σ Γ (tInd i u args) (tSort s) -> typing Σ Γ (tInd i u' args') (tSort s') ->
  PCUICEquality.cmp_universe_instance_variance (eq_universe Σ) v u u' ->
  args_goal Γ u u' [] [] (ind_declared_telescope md id) args args' ->
  Chain Σ Γ (tInd i u args) (tInd i u' args').
Proof.
  intros hd hv tL tR cmp [ach hlift].
  exact (ind_nodes_chain hd hv tL tR cmp ach hlift).
Qed.

(** The cores of two chain related types are chain related. *)
Lemma chain_of_cores {Γ W Z S S'} :
  typing Σ Γ W (tSort S) -> typing Σ Γ Z (tSort S') -> Chain Σ Γ W Z ->
  Chain Σ Γ (lift_core W) (lift_core Z).
Proof.
  intros hW hZ ch.
  eapply chain_trans; [exact (chain_sym (chain_core_left hW (chain_nil _ _ _)))|].
  eapply chain_trans; [exact ch|].
  exact (chain_core_left hZ (chain_nil _ _ _)).
Qed.

(** A tower of lifts over a sort is closed and has no universe free of its
    instance, and a tower over a variable below the bound is not moved. *)
Lemma tower_sort_subst C l v (s : list term) k :
  PCUICEraseAnnotations.up_core C = tSort l -> subst s k (subst_instance v C) = subst_instance v C.
Proof.
  induction C; cbn; intro e; try discriminate e; [reflexivity|].
  f_equal. exact (IHC e).
Qed.

Lemma tower_sort_lift C l v n k :
  PCUICEraseAnnotations.up_core C = tSort l -> lift n k (subst_instance v C) = subst_instance v C.
Proof.
  induction C; cbn; intro e; try discriminate e; [reflexivity|].
  f_equal. exact (IHC e).
Qed.

Lemma tower_sort_core C l v :
  PCUICEraseAnnotations.up_core C = tSort l ->
  PCUICEraseAnnotations.up_core (subst_instance v C) = tSort (subst_instance_sort v l).
Proof.
  induction C; cbn; intro e; try discriminate e.
  - injection e as ->. reflexivity.
  - exact (IHC e).
Qed.

Lemma tower_rel_lift_above D j v n k :
  PCUICEraseAnnotations.up_core D = tRel j -> j < k -> lift n k (subst_instance v D) = subst_instance v D.
Proof.
  induction D; cbn; intros e hj; try discriminate e.
  - injection e as ->. destruct (Nat.leb_spec k j); [lia|reflexivity].
  - f_equal. exact (IHD e hj).
Qed.

Lemma tower_rel_subst_lift D j v (s : list term) :
  PCUICEraseAnnotations.up_core D = tRel j -> j < #|s| ->
  subst0 (map (lift0 1) s) (subst_instance v D) = lift0 1 (subst0 s (subst_instance v D)).
Proof.
  intros e hj. rewrite PCUICLiftSubst.distr_lift_subst.
  rewrite (tower_rel_lift_above D j v 1 (#|s| + 0) e); [lia|reflexivity].
Qed.

(** An arity entry is decided under its binder, at the variable. *)
Definition arity_body Γ na sA sB D C na' sA' sB' D' C' a a' : Type :=
  Chain Σ (Γ ,, vass na sA D)
    (tApp na sA sB (lift0 1 D) (lift 1 1 C) (lift0 1 a) (tRel 0))
    (tApp na' sA' sB' (lift0 1 D') (lift 1 1 C') (lift0 1 a') (tRel 0)).

Lemma arity_body_here {Γ na sA sB D C na' sA' sB' D' C' a a'} :
  (forall s k, subst s k C = C) -> (forall n k, lift n k C = C) ->
  (forall s k, subst s k C' = C') -> (forall n k, lift n k C' = C') ->
  arity_body Γ na sA sB D C na' sA' sB' D' C' a a' ->
  forall x, typing Σ Γ x D ->
    Chain Σ Γ (tApp na sA sB D C a x) (tApp na' sA' sB' D' C' a' x).
Proof.
  intros hs hl hs' hl' body x hx. unfold arity_body in body.
  rewrite hl in body. rewrite hl' in body.
  pose proof (chain_substitution_0 w hx body) as ch.
  cbn in ch. rewrite hs in ch. rewrite hs' in ch.
  rewrite !PCUICLiftSubst.simpl_subst_k in ch; try reflexivity.
  change (0 - 0) with 0 in ch. cbn [nth_error] in ch. rewrite ?PCUICLiftSubst.lift0_id in ch. exact ch.
Qed.

Lemma arity_body_weakening {Γ na sA sB D C na' sA' sB' D' C' a a'} na0 so X :
  (forall n k, lift n k C = C) -> (forall n k, lift n k C' = C') ->
  wf_local Σ (Γ ,, vass na0 so X) ->
  arity_body Γ na sA sB D C na' sA' sB' D' C' a a' ->
  arity_body (Γ ,, vass na0 so X) na sA sB (lift0 1 D) C na' sA' sB' (lift0 1 D') C'
    (lift0 1 a) (lift0 1 a').
Proof.
  intros hl hl' wfX body. unfold arity_body in *.
  rewrite hl in body. rewrite hl' in body. rewrite hl hl'.
  pose proof (chain_weakening w (Γ := Γ) (Γ' := [vass na sA D]) (Γ'' := [vass na0 so X]) wfX body) as ch.
  cbn in ch. rewrite hl in ch. rewrite hl' in ch.
  rewrite !(PCUICLiftSubst.simpl_lift _ 1 0 1 1) in ch; try lia.
  rewrite - !(PCUICLiftSubst.simpl_lift _ 1 0 1 0) in ch; try lia.
  exact ch.
Qed.

(** The arity entries: the declared type, under its lifts, is a product
    from a tower over an earlier variable to a tower over a sort. *)
Lemma entry_goal_arity {Γ u u' s s' ty na sA sB D C j l a a'} :
  PCUICEraseAnnotations.up_core ty = tProd na sA sB D C ->
  PCUICEraseAnnotations.up_core D = tRel j -> PCUICEraseAnnotations.up_core C = tSort l ->
  j < #|s| -> j < #|s'| ->
  arity_body Γ na (subst_instance_sort u sA) (subst_instance_sort u sB)
    (subst0 s (subst_instance u D)) (subst_instance u C)
    na (subst_instance_sort u' sA) (subst_instance_sort u' sB)
    (subst0 s' (subst_instance u' D)) (subst_instance u' C) a a' ->
  entry_goal Γ u u' s s' ty a a'.
Proof.
  intros eT eD eC hj hj' body.
  pose proof (fun v s k => tower_sort_subst C l v s k eC) as hs.
  pose proof (fun v n k => tower_sort_lift C l v n k eC) as hl.
  unfold entry_goal, entry_chain. rewrite eT. cbv beta iota. rewrite eD. cbv beta iota.
  rewrite eC. cbv beta iota. split.
  - intros x S hx. rewrite !hs. rewrite !hs in hx.
    destruct (inversion_App_parts hx) as [_ [_ [_ ha]]].
    exact (arity_body_here (hs u) (hl u) (hs u') (hl u') body x ha).
  - intros na0 so X wfX x S hx. rewrite !hs. rewrite !hs in hx.
    rewrite (tower_rel_subst_lift D j u s eD hj).
    rewrite (tower_rel_subst_lift D j u s eD hj) in hx.
    rewrite (tower_rel_subst_lift D j u' s' eD hj').
    destruct (inversion_App_parts hx) as [_ [_ [_ ha]]].
    exact (arity_body_here (hs u) (hl u) (hs u') (hl u')
      (arity_body_weakening na0 so X (hl u) (hl u') wfX body) x ha).
Qed.

Lemma entry_goal_arity_inv {Γ u u' s s' ty na sA sB D C j l a a' U} :
  PCUICEraseAnnotations.up_core ty = tProd na sA sB D C ->
  PCUICEraseAnnotations.up_core D = tRel j -> PCUICEraseAnnotations.up_core C = tSort l ->
  j < #|s| -> j < #|s'| ->
  typing Σ Γ (tProd na (subst_instance_sort u sA) (subst_instance_sort u sB)
    (subst0 s (subst_instance u D)) (subst_instance u C)) (tSort U) ->
  typing Σ Γ a (tProd na (subst_instance_sort u sA) (subst_instance_sort u sB)
    (subst0 s (subst_instance u D)) (subst_instance u C)) ->
  entry_goal Γ u u' s s' ty a a' ->
  arity_body Γ na (subst_instance_sort u sA) (subst_instance_sort u sB)
    (subst0 s (subst_instance u D)) (subst_instance u C)
    na (subst_instance_sort u' sA) (subst_instance_sort u' sB)
    (subst0 s' (subst_instance u' D)) (subst_instance u' C) a a'.
Proof.
  intros eT eD eC hj hj' hP ha [_ there].
  pose proof (fun v s k => tower_sort_subst C l v s k eC) as hs.
  pose proof (fun v n k => tower_sort_lift C l v n k eC) as hl.
  pose proof (inversion_Prod_codom hP) as hC.
  specialize (there na _ _ (typing_wf_local hC)).
  unfold entry_chain in there. rewrite eT in there. cbv beta iota in there.
  rewrite eD in there. cbv beta iota in there. rewrite eC in there. cbv beta iota in there.
  specialize (there (tRel 0) (subst_instance_sort u l)).
  rewrite !hs in there.
  rewrite (tower_rel_subst_lift D j u s eD hj) in there.
  rewrite (tower_rel_subst_lift D j u' s' eD hj') in there.
  unfold arity_body. rewrite !hl. apply there.
  pose proof (normal_eta_body_typing w Γ _ _ _ _ _ a hC ha) as tb.
  rewrite hl in tb.
  pose proof (PCUICLiftTower.tower_lower hC tb) as tb'.
  rewrite (tower_sort_core C l u eC) in tb'. exact tb'.
Qed.

End ElChains.

(** * Context moves

    A request and its origin live in contexts related by a normal context
    move in both directions (TO_REVIEW note 37): their assumptions may differ
    by lifts along chains, not only by conversion. *)
Section ContextMoves.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}.
Context (w : wf Σ).

Definition ctx_moves (Γ Δ : context) : Type :=
  normal_ctx_move Σ Γ Δ × wf_local Σ Δ.

Lemma ctx_moves_refl {Γ} : wf_local Σ Γ -> ctx_moves Γ Γ.
Proof. intro h. exact (normal_ctx_move_refl h, h). Qed.

Lemma normal_ctx_shape_sym {Γ Δ} : normal_ctx_shape Γ Δ -> normal_ctx_shape Δ Γ.
Proof. intro h. induction h; constructor; [now symmetry|exact IHh]. Qed.

Lemma normal_ctx_shape_trans {Γ Δ Ξ} :
  normal_ctx_shape Γ Δ -> normal_ctx_shape Δ Ξ -> normal_ctx_shape Γ Ξ.
Proof.
  intros h; revert Ξ; induction h as [|d d' Γ Δ e h ih]; intros Ξ h'; depelim h'; constructor;
    [now rewrite e|exact (ih _ h')].
Qed.

Lemma normal_ctx_shape_app {Γ Δ} Θ : normal_ctx_shape Γ Δ -> normal_ctx_shape (Γ ,,, Θ) (Δ ,,, Θ).
Proof.
  intro h. induction Θ as [|d Θ ih]; [exact h|]. constructor; [reflexivity|exact ih].
Qed.

Lemma ctx_moves_sym {Γ Δ} : ctx_moves Γ Δ -> ctx_moves Δ Γ.
Proof.
  intros [[f [b [hw hs]]] hw']. exact ((b, (f, (hw', normal_ctx_shape_sym hs))), hw).
Qed.

Lemma ctx_moves_left_wf {Γ Δ} : ctx_moves Γ Δ -> wf_local Σ Γ.
Proof. intros [[_ [_ [hw _]]] _]. exact hw. Qed.

Lemma ctx_moves_right_wf {Γ Δ} : ctx_moves Γ Δ -> wf_local Σ Δ.
Proof. intros [_ hw]. exact hw. Qed.

Lemma ctx_moves_trans {Γ Δ Ξ} : ctx_moves Γ Δ -> ctx_moves Δ Ξ -> ctx_moves Γ Ξ.
Proof.
  intros [[f [b [hw hs]]] _] [[f' [b' [_ hs']]] hw'].
  exact ((normal_ctx_transport_trans f f', (normal_ctx_transport_trans b' b,
    (hw, normal_ctx_shape_trans hs hs'))), hw').
Qed.

Lemma ctx_moves_typing {Γ Δ t T} : ctx_moves Γ Δ -> typing Σ Δ t T -> typing Σ Γ t T.
Proof. intros [m _]. exact (normal_ctx_move_typing w m). Qed.

Lemma ctx_moves_conv {Γ Δ  t u T} : ctx_moves Γ Δ ->
  convSpec0 typing Σ Δ  t u T -> convSpec0 typing Σ Γ  t u T.
Proof. intros [m _]. exact (normal_ctx_move_conv w m). Qed.

Lemma ctx_moves_bridge {Γ Δ} : ctx_moves Γ Δ -> normal_ctx_bridge Σ Γ Δ.
Proof. intros [m hw]. exists Δ. exact (m, (normal_ctx_data_eq_refl, hw)). Qed.

Lemma ctx_moves_vass_chain {Γ Δ na na' s s' A A'} :
  ctx_moves Γ Δ -> wf_local Σ (Γ ,, vass na s A) -> wf_local Σ (Δ ,, vass na' s' A') ->
  Chain Σ Γ A A' -> ctx_moves (Γ ,, vass na s A) (Δ ,, vass na' s' A').
Proof.
  intros [m _] hl hr ch. exact (normal_ctx_move_vass_chain w m hl hr ch, hr).
Qed.

Lemma ctx_moves_same_extension {Γ Δ} Θ : ctx_moves Γ Δ ->
  wf_local Σ (Δ ,,, Θ) -> ctx_moves (Γ ,,, Θ) (Δ ,,, Θ).
Proof.
  intros [[f [b [hw hs]]] _] hr.
  assert (ext : forall X Y, normal_ctx_transport Σ X Y -> normal_ctx_transport Σ (X ,,, Θ) (Y ,,, Θ)).
  { intros X Y [tw [tt tc]]. split; [|split]; intros *; rewrite <- !app_context_assoc; auto. }
  split; [|exact hr].
  split; [exact (ext _ _ f)|split; [exact (ext _ _ b)|split]].
  - exact (f.1 Θ hr).
  - exact (normal_ctx_shape_app Θ hs).
Qed.

Lemma conv_ctx_shape {Γ Δ} : conv_ctx Σ Γ Δ -> normal_ctx_shape Γ Δ.
Proof.
  intro h. induction h as [|Γ0 Δ0 d d' h ih hd]; constructor; [|exact ih].
  destruct hd; cbn; split; congruence.
Qed.

Lemma ctx_moves_of_conv {Γ Δ} : wf_local Σ Γ -> wf_local Σ Δ -> conv_ctx Σ Γ Δ -> ctx_moves Γ Δ.
Proof.
  intros hl hr c.
  exact ((normal_ctx_transport_conv_ctx w c hl,
    (normal_ctx_transport_conv_ctx w (conv_ctx_sym (wfΣ := w) hl hr c) hr,
    (hl, conv_ctx_shape c))), hr).
Qed.
End ContextMoves.
