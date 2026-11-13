(* Distributed under the terms of the MIT license. *)
(** Normal forms of the arguments of a movable telescope, read through the
    lifts of the declared types (TO_REVIEW note 155). *)

From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICEquality PCUICCumulativitySpec
  PCUICGlobalEnv PCUICWfUniverses PCUICClosedTyp PCUICLiftSubst PCUICUnivSubst
  PCUICConversionBoundary PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingUnique PCUICConversionChain PCUICAnnotatedSpine
  PCUICAnnotatedTypingBoundary PCUICSubstitution PCUICSubslet PCUICTelescopeWf
  PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalForms PCUICNormalFormEquality
  PCUICDeepNormalDeterminism PCUICNormalSyntax PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalSound PCUICChainCollapse PCUICQuotReductRetyping PCUICErasedMovable
  PCUICProductChains PCUICIndCommutation PCUICIndMovable PCUICErasedRaise PCUICErasedArgsChain.
From MetaRocq.PCUIC Require Import PCUICEraseAnnotations PCUICLiftTower.
From MetaRocq.PCUIC Require PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningTyp.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICCtxInst PCUICContextSubst
  PCUICAnnotatedBeta PCUICUnivSubst PCUICLiftSubst.
From Stdlib Require Import Lia.

Set Default Goal Selector "!".

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Import TypingCertificates.
Local Open Scope type_scope.

Ltac prim_type_absurd H :=
  first [rewrite prim_type_equation_1 in H | rewrite prim_type_equation_2 in H
        | rewrite prim_type_equation_3 in H | rewrite prim_type_equation_4 in H | idtac];
  cbn zeta in H; discriminate H.

Section TowerNormal.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
        {Σ : global_env_ext} (wfΣ : wf Σ)
        (hNorm : TypingCertificates.DeepNormalizationIn Σ)
        (hInj : DeepTypeCtorInjStatement Σ).

Lemma leq_sort_sprop {s s'} : leq_sort Σ s s' -> Sort.is_sprop s = Sort.is_sprop s'.
Proof. destruct s, s'; cbn; intro l; try contradiction; reflexivity. Qed.

Lemma eq_sort_sprop {s s'} : eq_sort Σ s s' -> Sort.is_sprop s = Sort.is_sprop s'.
Proof. destruct s, s'; cbn; intro l; try contradiction; reflexivity. Qed.

(** The sort of a tower of lifts over a sort is not [SProp]. *)
Lemma tower_sort_not_sprop T : forall Γ s S,
  Σ ;;; Γ |- T : tSort s -> up_core T = tSort S -> Sort.is_sprop s = false.
Proof.
  induction T; intros Γ s0 S h e; cbn in e; try discriminate e.
  - noconf e.
    assert (h' : Σ ;;; Γ |- tSort u : tSort (Sort.super u)).
    { constructor; [exact (typing_wf_local h)|exact (conv_boundary_Sort_wf h)]. }
    rewrite (eq_sort_sprop (sort_of_type_compare wfΣ hNorm hInj h h')). destruct u; reflexivity.
  - destruct (inversion_tUp h) as [hA [ws' le]].
    assert (h' : Σ ;;; Γ |- tUp s s' T : tSort s') by (constructor; assumption).
    rewrite (eq_sort_sprop (sort_of_type_compare wfΣ hNorm hInj h h')).
    rewrite -(leq_sort_sprop le). exact (IHT _ _ _ hA e).
Qed.

Lemma tower_arity_not_sprop T : forall Γ s na sA sB D C l0,
  Σ ;;; Γ |- T : tSort s -> up_core T = tProd na sA sB D C -> up_core C = tSort l0 ->
  Sort.is_sprop s = false.
Proof.
  induction T; intros Γ s0 na' sA' sB' D C l0 h e eC; cbn in e; try discriminate e.
  - destruct (inversion_tUp h) as [hA [ws' le]].
    assert (h' : Σ ;;; Γ |- tUp s s' T : tSort s') by (constructor; assumption).
    rewrite (eq_sort_sprop (sort_of_type_compare wfΣ hNorm hInj h h')).
    rewrite -(leq_sort_sprop le). exact (IHT _ _ _ _ _ _ _ _ hA e eC).
  - noconf e.
    destruct (PCUICAlphaAdmissible.inversion_tProd h) as [hD hC].
    match type of h with typing _ _ (tProd ?na ?a ?b ?A ?B) _ =>
      assert (h' : Σ ;;; Γ |- tProd na a b A B : tSort (Sort.sort_of_product a b))
        by (constructor; assumption) end.
    rewrite (eq_sort_sprop (sort_of_type_compare wfΣ hNorm hInj h h')).
    pose proof (tower_sort_not_sprop _ _ _ _ hC eC) as hs.
    match goal with |- Sort.is_sprop (Sort.sort_of_product ?a ?b) = false =>
      destruct a, b; cbn in hs |- *; first [reflexivity|discriminate hs] end.
Qed.

(** ** Weak head reduction of a tower over a sort *)

Lemma mkApps_not_up f args s s' T :
  (match f with tUp _ _ _ => False | _ => True end) -> tUp s s' T = mkApps f args -> False.
Proof.
  induction args in f |- *; cbn; intros hf e.
  - subst f. exact hf.
  - eapply IHargs; [|exact e]. exact I.
Qed.

Lemma tower_sort_step T : forall Γ X S,
  whred1 Σ Γ T X -> up_core T = tSort S -> up_core X = tSort S.
Proof.
  induction T; intros Γ X S h e; cbn in e; try discriminate e.
  - exfalso. pose proof (certified_step_not_value_former _ _ _ h) as hs. discriminate hs.
  - revert e. depelim h; intro e'.
    all: try solve [exfalso; eapply mkApps_not_up; [|eassumption]; exact I].
    all: cbn [up_core] in *; first [exact e' | discriminate e' | eapply IHT; eassumption].
Qed.

Lemma tower_sort_red Γ T X S :
  whred Σ Γ T X -> up_core T = tSort S -> up_core X = tSort S.
Proof.
  intro h. unfold whred in h. depind h.
  - auto.
  - intro e. apply IHh2. eapply tower_sort_step; eassumption.
Qed.

Lemma chain_conv {Γ X Y t v} :
  Chain Σ Γ X Y -> convSpec0 typing Σ Γ t v X -> convSpec0 typing Σ Γ t v Y.
Proof.
  intros ch h. exact (conv_chain_with_sortings ch (chain_target_sortings_of wfΣ ch) t v h).
Qed.

(** A weak head normal term at a weak head normal tower over a sort is a
    type: the stuck lifts of the tower are crossed by [dn_normal_at_up]. *)
Lemma tower_sort_whnf_is_type X : forall Γ t n S nX s',
  deep_normal_whnf Σ Γ t n X nX s' -> up_core X = tSort S -> deep_type_whnf Σ Γ t n S.
Proof.
  induction X; intros Γ t0 nf0 S nX s0 h e; cbn in e; try discriminate e.
  - noconf e. exact (sort_typed_whnf_is_type h).
  - unfold deep_normal_whnf in h.
    remember (tUp s s' X) as A eqn:eA. depelim h; try discriminate eA.
    + exfalso. subst A. assumption.
    + noconf eA. eapply IHX; eassumption.
Qed.

(** Model: [sort_typed_normal_is_type]. *)
Lemma tower_sort_normal_is_type {Γ t n T S nT s'} :
  deep_normal Σ Γ t n T nT s' -> up_core T = tSort S -> deep_type Σ Γ t n S.
Proof.
  intros h e. unfold deep_normal in h. depelim h.
  - match goal with h1 : certified_derivation _ (nj_red_type _ _ _ _) |- _ => depelim h1 end.
    match goal with h2 : certified_derivation _ (nj_red_term _ _ _ _ _) |- _ => depelim h2 end.
    pose proof (tower_sort_red _ _ _ _ h1_1 e0) as eX.
    pose proof (chain_to_core t2) as ch; rewrite eX in ch.
    pose proof (chain_retype wfΣ ch t3) as ht.
    eapply dn_type_red.
    + eapply dn_red_type; [exact ht|exact h2_1|exact h2_2|].
      exact (chain_conv ch c0).
    + eapply tower_sort_whnf_is_type; eassumption.
  - exfalso.
    pose proof (tower_sort_not_sprop _ _ _ _ (deep_type_has_type _ _ _ _ _ h) e) as hs.
    discriminate hs.
Qed.

(** ** A tower over a product

    Weak head reduction of a tower of lifts over a product keeps the binder,
    the domain and its sort, and leaves a tower over the same core in the
    codomain ([dn_up_prod] pushes a lift into the codomain). *)
Lemma tower_prod_step T : forall Γ X na a b D C,
  whred1 Σ Γ T X -> up_core T = tProd na a b D C ->
  ∑ b' C', (up_core X = tProd na a b' D C') × (up_core C' = up_core C).
Proof.
  induction T; intros Γ X na0 a0 b0 D0 C0 h e; cbn in e; try discriminate e.
  - revert e. depelim h; intro e'.
    all: try solve [exfalso; eapply mkApps_not_up; [|eassumption]; exact I].
    all: cbn [up_core] in *.
    all: try solve [eexists _, _; split; [exact e'|reflexivity]].
    all: try solve [eapply IHT; eassumption].
    noconf e'. eexists _, _. split; reflexivity.
  - exfalso. pose proof (certified_step_not_value_former _ _ _ h) as hs. discriminate hs.
Qed.

Lemma tower_prod_red Γ T X na a b D C :
  whred Σ Γ T X -> up_core T = tProd na a b D C ->
  ∑ b' C', (up_core X = tProd na a b' D C') × (up_core C' = up_core C).
Proof.
  intro h. unfold whred in h. revert b C. depind h; intros b0 C0 e.
  - eexists _, _. split; [exact e|reflexivity].
  - destruct (tower_prod_step _ _ _ _ _ _ _ _ h1 e) as [b1 [C1 [e1 eC1]]].
    destruct (IHh2 _ _ _ _ _ e1) as [b2 [C2 [e2 eC2]]].
    exists b2, C2. split; [exact e2|]. now rewrite eC2.
Qed.

Lemma tower_prod_whnf X : forall Γ na a b D C,
  certified_derivation Σ (nj_whnf Γ X) -> up_core X = tProd na a b D C ->
  X = tProd na a b D C.
Proof.
  destruct X; intros Γ na0 a0 b0 D0 C0 h e; cbn in e; try discriminate e.
  - exfalso. revert e. depelim h; intro e'.
    all: try solve [eapply mkApps_not_up; [|eassumption]; exact I].
    all: try solve [cbn in e'; discriminate e'].
    + exact (deep_whne_not_up Σ _ _ _ _ h).
    + destruct X; cbn in e'; try discriminate e'.
      * exact (deep_whne_not_up Σ _ _ _ _ h).
      * exact (deep_whne_not_product Σ _ _ _ _ _ _ h).
  - exact e.
Qed.

(** Model: [deep_normal_at_prod_inv].  A normal form at a tower over a
    product whose sort is not [SProp] is a lambda form, read at the product
    the tower reduces to. *)
Lemma deep_normal_at_tower_prod_inv Γ g n T nA sT na a b D C :
  deep_normal Σ Γ g n T nA sT ->
  up_core T = tProd na a b D C ->
  forall l, up_core C = tSort l ->
  ∑ b' C' f1 r nD nC nb,
    (up_core C' = up_core C) ×
    (n = nfLambda r a b' nD nC nb) ×
    convSpec0 typing Σ Γ T (tProd na a b' D C') (tSort sT) ×
    convSpec0 typing Σ Γ g f1 (tProd na a b' D C') ×
    deep_normal Σ (Γ ,, vass na a D)
      (tApp na a b' (lift0 1 D) (lift 1 1 C') (lift0 1 f1) (tRel 0)) nb C' nC b' ×
    typing Σ Γ g (tProd na a b' D C').
Proof.
  intros h e l0 hl. unfold deep_normal in h. revert e. depelim h; intro e'.
  2:{ exfalso.
      match goal with H : certified_derivation _ (nj_type _ _ _ _) |- _ =>
        pose proof (deep_type_has_type Σ _ _ _ _ H) as hT0 end.
      pose proof (tower_arity_not_sprop _ _ _ _ _ _ _ _ _ hT0 e' hl) as X.
      discriminate X. }
  pose proof h1 as hr. depelim hr.
  match goal with H : certified_derivation _ (nj_red _ T _) |- _ =>
    destruct (tower_prod_red _ _ _ _ _ _ _ _ H e') as [b' [C' [eX eC']]] end.
  match goal with H : certified_derivation _ (nj_whnf _ _) |- _ =>
    pose proof (tower_prod_whnf _ _ _ _ _ _ _ H eX) as -> end.
  depelim h2.
  depelim h3; try contradiction.
  all: try (exfalso; match goal with H : _ = prim_type _ _ |- _ => prim_type_absurd H
    | H : prim_type _ _ = _ |- _ => prim_type_absurd H end).
  exists sB, C', t', (binder_relevance na0), nA0, nB, nf.
  repeat split; try reflexivity; assumption.
Qed.

(** ** Two raised families at one domain sort

    The form of [arity_raise_conv] the erased walk needs: the two domains
    are any two convertible types at one sort (two towers of the same lifts
    over convertible cores), not a lift of a variable's value. *)
Lemma arity_raise_conv_e Γ na sD k k' K D D' g g' :
  lift_typing typing Σ Γ (j_vass_s na D sD) ->
  lift_typing typing Σ Γ (j_vass_s na D' sD) ->
  convSpec0 typing Σ Γ D D' (tSort sD) ->
  wf_sort Σ k -> wf_sort Σ k' -> wf_sort Σ K ->
  leq_sort (global_ext_constraints Σ) k K -> leq_sort (global_ext_constraints Σ) k' K ->
  typing Σ Γ g (tProd na sD (Sort.super k) D (tSort k)) ->
  typing Σ Γ g' (tProd na sD (Sort.super k') D' (tSort k')) ->
  convSpec0 typing Σ (Γ ,, vass na sD D)
    (tUp k K (tApp na sD (Sort.super k) (lift0 1 D) (tSort k) (lift0 1 g) (tRel 0)))
    (tUp k' K (tApp na sD (Sort.super k') (lift0 1 D') (tSort k') (lift0 1 g') (tRel 0)))
    (tSort K) ->
  convSpec0 typing Σ Γ
    (tUpA (tProd na sD (Sort.super k) D (tSort k)) K g)
    (tUpA (tProd na sD (Sort.super k') D' (tSort k')) K g')
    (tProd na sD (Sort.super K) D (tSort K)).
Proof.
  intros hjD hjD' cD wk wk' wK lK lK' hg hg' cbody.
  pose proof (vass_s_wf hjD) as wfΓ1.
  pose proof (vass_s_wf hjD') as wfΓ1'.
  pose proof (typing_wf_sort wfΣ (vass_s_sorted hjD)) as wD.
  pose proof (type_Sort Σ _ K wfΓ1 wK) as hSK.
  pose proof (typing_wf_sort wfΣ hSK) as wsK.
  pose proof (type_Prod Σ Γ na _ _ _ _ hjD hSK) as hTJ.
  pose proof (type_Prod Σ Γ na _ _ _ _ hjD' (type_Sort Σ _ K wfΓ1' wK)) as hTJ'.
  pose proof (type_Prod Σ Γ na _ _ _ _ hjD (type_Sort Σ _ k wfΓ1 wk)) as hP.
  pose proof (type_Prod Σ Γ na _ _ _ _ hjD' (type_Sort Σ _ k' wfΓ1' wk')) as hP'.
  assert (hy : Σ ;;; Γ |- tUpA (tProd na sD (Sort.super k) D (tSort k)) K g
                 : tProd na sD (Sort.super K) D (tSort K)).
  { refine (type_UpA Σ Γ na _ (Sort.super k) _ (tSort k) k K _ _ g hg hP eq_refl _ wK lK _).
    - cbn. now rewrite is_propositional_super.
    - cbn. exact hTJ. }
  assert (hy' : Σ ;;; Γ |- tUpA (tProd na sD (Sort.super k') D' (tSort k')) K g'
                 : tProd na sD (Sort.super K) D' (tSort K)).
  { refine (type_UpA Σ Γ na _ (Sort.super k') _ (tSort k') k' K _ _ g' hg' hP' eq_refl _ wK lK' _).
    - cbn. now rewrite is_propositional_super.
    - cbn. exact hTJ'. }
  assert (hy'L : Σ ;;; Γ |- tUpA (tProd na sD (Sort.super k') D' (tSort k')) K g'
                 : tProd na sD (Sort.super K) D (tSort K)).
  { refine (type_Conv _ _ _ _ _ _ hy' hTJ _).
    exact (conv_Prod typing Σ Γ na na D' D (tSort K) (tSort K) sD sD
      (Sort.super K) (Sort.super K) eq_refl (eq_sort_refl sD) wD
      (eq_sort_refl (Sort.super K)) wsK hjD' (conv_Sym _ _ _ _ _ _ cD)
      (conv_Refl typing Σ _ _ _ (type_Sort Σ _ K wfΓ1' wK))). }
  eapply conv_η_fun; [exact hjD|exact hSK|exact hy|exact hy'L|].
  pose proof (type_Rel Σ _ 0 (vass na sD D) wfΓ1 eq_refl) as hRel. cbn in hRel.
  pose proof (typing_closed_context hRel) as hcl1.
  pose proof (weakening Σ Γ [vass na sD D] _ _ wfΣ wfΓ1 hy) as wy. cbn in wy.
  pose proof (weakening Σ Γ [vass na sD D] _ _ wfΣ wfΓ1 hy'L) as wy'. cbn in wy'.
  pose proof (weakening_typing (wfΣ := wfΣ) (Γ := Γ) (Γ' := [vass na sD D])
    (Γ'' := [vass na sD D]) wfΓ1 (type_Sort Σ _ K wfΓ1 wK)) as sJ. cbn in sJ.
  pose proof (typing_wf_local sJ) as wL.
  pose proof (All_local_env_tip wL).2 as jL.
  pose proof (conv_upA_beta typing Σ _ na sD (Sort.super K) _ (tSort K)
    na sD (Sort.super k) _ (tSort k) k K (lift0 1 g) (tRel 0)
    jL sJ hRel eq_refl wy (conv_typing wfΣ _ _ _ _ cbody).1) as b1.
  pose proof (conv_upA_beta typing Σ _ na sD (Sort.super K) _ (tSort K)
    na sD (Sort.super k') _ (tSort k') k' K (lift0 1 g') (tRel 0)
    jL sJ hRel eq_refl wy' (conv_typing wfΣ _ _ _ _ cbody).2) as b1'.
  cbn in b1, b1' |- *.
  eapply conv_Trans; [exact hcl1|exact b1|].
  eapply conv_Trans; [exact hcl1|exact cbody|].
  apply conv_Sym. exact b1'.
Qed.

(** The arity step of the walk.  The two arguments [a], [a'] are known
    through their reducts [f1], [f1'], whose bodies are compared in the
    context of the LOWER domain [Du] with the annotations the normal forms
    carry; the raised nodes are annotated by the raised domains [DJ], [DJ']. *)
Lemma arity_walk_conv Γ na na' sD sa sa' b0 b0' k k' K Du Du' DJ DJ' C0 C0' a a' f1 f1' T :
  lift_typing typing Σ Γ (j_vass_s na DJ sD) ->
  lift_typing typing Σ Γ (j_vass_s na DJ' sD) ->
  convSpec0 typing Σ Γ DJ DJ' (tSort sD) ->
  wf_sort Σ k -> wf_sort Σ k' -> wf_sort Σ K ->
  leq_sort (global_ext_constraints Σ) k K -> leq_sort (global_ext_constraints Σ) k' K ->
  Chain Σ Γ DJ Du ->
  convSpec0 typing Σ Γ a f1 (tProd na sD (Sort.super k) DJ (tSort k)) ->
  convSpec0 typing Σ Γ a' f1' (tProd na sD (Sort.super k') DJ' (tSort k')) ->
  convSpec0 typing Σ (Γ ,, vass na sa Du)
    (tUp k K (tApp na sa b0 (lift0 1 Du) (lift 1 1 C0) (lift0 1 f1) (tRel 0)))
    (tUp k' K (tApp na' sa' b0' (lift0 1 Du') (lift 1 1 C0') (lift0 1 f1') (tRel 0)))
    (tSort K) ->
  Σ ;;; Γ |- tUpA (tProd na sD (Sort.super k) DJ (tSort k)) K a : T ->
  convSpec0 typing Σ Γ
    (tUpA (tProd na sD (Sort.super k) DJ (tSort k)) K a)
    (tUpA (tProd na sD (Sort.super k') DJ' (tSort k')) K a') T.
Proof.
  intros hjD hjD' cD wk wk' wK lK lK' ch ca ca' hU hT.
  pose proof (conv_typing wfΣ _ _ _ _ ca) as [ha hf].
  pose proof (conv_typing wfΣ _ _ _ _ ca') as [ha' hf'].
  pose proof (vass_s_wf hjD) as wfJ.
  pose proof (vass_s_wf hjD') as wfJ'.
  pose proof (normal_swap_conv wfΣ (Θ := []) wfJ ch hU) as hUs.
  pose proof (conv_typing wfΣ _ _ _ _ hUs) as [t1 t2].
  destruct (inversion_tUp t1) as [hA1 _].
  destruct (inversion_tUp t2) as [hA2 _].
  pose proof (normal_eta_body_typing wfΣ Γ na sD (Sort.super k) DJ (tSort k) f1
    (type_Sort Σ _ k wfJ wk) hf) as e1.
  pose proof (normal_eta_body_typing wfΣ Γ na sD (Sort.super k') DJ' (tSort k') f1'
    (type_Sort Σ _ k' wfJ' wk') hf') as e2.
  pose proof (normal_swap_typing wfΣ (Θ := []) wfJ (chain_of_conv cD) e2) as e2s.
  cbn in e1, e2s.
  pose proof (typing_closed_context hA1) as hcl1.
  assert (cbody : convSpec0 typing Σ (Γ ,, vass na sD DJ)
    (tUp k K (tApp na sD (Sort.super k) (lift0 1 DJ) (tSort k) (lift0 1 f1) (tRel 0)))
    (tUp k' K (tApp na sD (Sort.super k') (lift0 1 DJ') (tSort k') (lift0 1 f1') (tRel 0)))
    (tSort K)).
  { eapply conv_Trans; [exact hcl1| |].
    - eapply conv_Up; [exact wk|exact wK|exact wk|exact wK|apply eq_sort_refl|apply eq_sort_refl|exact lK|exact lK|].
      exact (app_annotations_conv wfΣ hNorm hInj _ _ _ _ _ _ _ _ _ _ _ _ _ _ e1 hA1).
    - eapply conv_Trans; [exact hcl1|exact hUs|].
      eapply conv_Up; [exact wk'|exact wK|exact wk'|exact wK|apply eq_sort_refl|apply eq_sort_refl|exact lK'|exact lK'|].
      exact (app_annotations_conv wfΣ hNorm hInj _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA2 e2s). }
  pose proof (arity_raise_conv_e Γ na sD k k' K DJ DJ' f1 f1'
    hjD hjD' cD wk wk' wK lK lK' hf hf' cbody) as cff.
  pose proof (type_Prod Σ Γ na _ _ _ _ hjD (type_Sort Σ _ k wfJ wk)) as hP.
  pose proof (type_Prod Σ Γ na _ _ _ _ hjD' (type_Sort Σ _ k' wfJ' wk')) as hP'.
  pose proof (type_Prod Σ Γ na _ _ _ _ hjD (type_Sort Σ _ K wfJ wK)) as hTJ.
  pose proof (type_Prod Σ Γ na _ _ _ _ hjD' (type_Sort Σ _ K wfJ' wK)) as hTJ'.
  assert (up : forall g, Σ ;;; Γ |- g : tProd na sD (Sort.super k) DJ (tSort k) ->
    Σ ;;; Γ |- tUpA (tProd na sD (Sort.super k) DJ (tSort k)) K g
      : tProd na sD (Sort.super K) DJ (tSort K)).
  { intros g hg.
    refine (type_UpA Σ Γ na _ (Sort.super k) _ (tSort k) k K _ _ g hg hP eq_refl _ wK lK _).
    - cbn. now rewrite is_propositional_super.
    - cbn. exact hTJ. }
  assert (up' : forall g, Σ ;;; Γ |- g : tProd na sD (Sort.super k') DJ' (tSort k') ->
    Σ ;;; Γ |- tUpA (tProd na sD (Sort.super k') DJ' (tSort k')) K g
      : tProd na sD (Sort.super K) DJ' (tSort K)).
  { intros g hg.
    refine (type_UpA Σ Γ na _ (Sort.super k') _ (tSort k') k' K _ _ g hg hP' eq_refl _ wK lK' _).
    - cbn. now rewrite is_propositional_super.
    - cbn. exact hTJ'. }
  pose proof (typing_closed_context ha) as hcl.
  pose proof (conv_UpA typing Σ Γ _ _ K K a f1 _ (up _ ha) (up _ hf)
    (conv_Refl typing Σ Γ _ _ hP) ltac:(reflexivity) ca) as c1.
  pose proof (conv_UpA typing Σ Γ _ _ K K a' f1' _ (up' _ ha') (up' _ hf')
    (conv_Refl typing Σ Γ _ _ hP') ltac:(reflexivity) ca') as c2.
  cbn in c1, c2.
  pose proof (conv_typing wfΣ _ _ _ _ cff).2 as hR.
  pose proof (conversion_retype wfΣ (conv_Sym _ _ _ _ _ _ c2) hR) as c2'.
  refine (conversion_retype wfΣ _ hT).
  eapply conv_Trans; [exact hcl|exact c1|].
  eapply conv_Trans; [exact hcl|exact cff|exact c2'].
Qed.

(** ** The erased walk *)

Lemma up_core_subst_inst_sort T : forall σ k0 w l0,
  up_core T = tSort l0 -> up_core (subst σ k0 T@[w]) = tSort (subst_instance_sort w l0).
Proof.
  induction T; intros σ k0 w l0 e; cbn in e; try discriminate e.
  all: first [solve [injection e as ->; reflexivity] | cbn; eauto].
Qed.

Lemma up_core_subst_inst_prod T : forall σ k0 w na0 sA sB D C,
  up_core T = tProd na0 sA sB D C ->
  up_core (subst σ k0 T@[w]) =
  tProd na0 (subst_instance_sort w sA) (subst_instance_sort w sB)
    (subst σ k0 D@[w]) (subst σ (S k0) C@[w]).
Proof.
  induction T; intros σ k0 w nx ax bx Dx Cx e; cbn in e; try discriminate e.
  all: first [solve [injection e as -> -> -> -> ->; reflexivity] | cbn; eauto].
Qed.

Lemma el_arg_sort u ty a l : up_core ty = tSort l ->
  el_arg u ty a = nfEl (subst_instance_sort u l) a.
Proof. unfold el_arg. now intros ->. Qed.

Lemma el_arg_rel u ty a j : up_core ty = tRel j -> el_arg u ty a = a.
Proof. unfold el_arg. now intros ->. Qed.

Lemma el_arg_arity u ty r a b nD nC nb na sA sB D C j l :
  up_core ty = tProd na sA sB D C -> up_core D = tRel j -> up_core C = tSort l ->
  el_arg u ty (nfLambda r a b nD nC nb) = nfElFam (subst_instance_sort u l) nb.
Proof. unfold el_arg. intros -> -> ->. reflexivity. Qed.

Lemma el_arg_atom u ty a :
  first_order 0 (ea ty) = true -> el_arg u ty a = a.
Proof.
  rewrite -ea_up_core. unfold el_arg.
  destruct (up_core ty); cbn; try discriminate; intros; reflexivity.
Qed.

Lemma ctx_inst_cons_inv Γ y ys na sd T (tel : context) :
  ctx_inst (typing Σ) Γ (y :: ys) (vass na sd T :: tel) ->
  (Σ ;;; Γ |- y : T) × ctx_inst (typing Σ) Γ ys (subst_telescope [y] 0 tel).
Proof. intro h. depelim h. split; assumption. Qed.

(** What the walk reads at an arity entry: the canonical product the
    raised node is annotated with, and the chains reaching it. *)
Lemma arity_entry_canon Γ ty s sJ na0 sA sB D C j l lA x w uJ Su SJ :
  up_core ty = tProd na0 sA sB D C -> up_core D = tRel j -> up_core C = tSort l ->
  Σ ;;; Γ |- subst s 0 ty@[w] : tSort Su ->
  Σ ;;; Γ |- subst sJ 0 ty@[uJ] : tSort SJ ->
  nth_error s j = Some x ->
  nth_error sJ j = Some (tUp (subst_instance_sort w lA) (subst_instance_sort uJ lA) x) ->
  Σ ;;; Γ |- x : tSort (subst_instance_sort w lA) ->
  wf_sort Σ (subst_instance_sort uJ lA) ->
  leq_sort (global_ext_constraints Σ) (subst_instance_sort w lA) (subst_instance_sort uJ lA) ->
  lift_typing typing Σ Γ (j_vass_s na0 (subst0 sJ D@[uJ]) (subst_instance_sort uJ sA)) ×
  wf_sort Σ (subst_instance_sort w l) × wf_sort Σ (subst_instance_sort uJ l) ×
  Chain Σ Γ (subst s 0 D@[w]) x ×
  Chain Σ Γ (subst s 0 D@[w]) (subst0 sJ D@[uJ]) ×
  Chain Σ Γ (subst s 0 ty@[w])
    (tProd na0 (subst_instance_sort uJ sA) (Sort.super (subst_instance_sort w l))
       (subst0 sJ D@[uJ]) (tSort (subst_instance_sort w l))).
Proof.
  intros ec cD cC hTu hTJ hx hy tx wA hl.
  destruct (along_typed ty _ _ _ _ _ hTu) as [Pu hPu].
  rewrite ec subst_inst_prod in hPu.
  destruct (PCUICAlphaAdmissible.inversion_tProd hPu) as [hjDu hCu].
  destruct (along_typed ty _ _ _ _ _ hTJ) as [PJ hPJ].
  rewrite ec subst_inst_prod in hPJ.
  destruct (PCUICAlphaAdmissible.inversion_tProd hPJ) as [hjDJ hCJ].
  pose proof (vass_s_wf hjDu) as wfu.
  pose proof (vass_s_wf hjDJ) as wfJ.
  destruct (along_typed C _ _ _ _ _ hCu) as [Qu hQu].
  rewrite cC subst_inst_sort in hQu.
  pose proof (sort_typing_wf_sort _ _ _ hQu) as wlu.
  destruct (along_typed C _ _ _ _ _ hCJ) as [QJ hQJ].
  rewrite cC subst_inst_sort in hQJ.
  pose proof (sort_typing_wf_sort _ _ _ hQJ) as wlJ.
  pose proof (along_chain_to C _ _ _ _ _ hCu) as chCu.
  rewrite cC subst_inst_sort in chCu.
  pose proof (prod_cod_chain_of wfΣ hNorm hInj hjDu chCu _ _ hCu
    (type_Sort Σ _ (subst_instance_sort w l) wfu wlu)) as ch1.
  assert (c1 : Chain Σ Γ (subst s 0 D@[w]) x).
  { pose proof (along_chain_to D _ _ _ _ _ (vass_s_sorted hjDu)) as c.
    rewrite cD in c. change (subst s 0 (tRel j)@[w]) with (subst0 s (tRel j)) in c.
    rewrite (subst0_rel_nth _ _ _ hx) in c. exact c. }
  assert (c2 : Chain Σ Γ (tUp (subst_instance_sort w lA) (subst_instance_sort uJ lA) x)
                 (subst sJ 0 D@[uJ])).
  { pose proof (along_chain_from D _ _ _ _ _ (vass_s_sorted hjDJ)) as c.
    rewrite cD in c. change (subst sJ 0 (tRel j)@[uJ]) with (subst0 sJ (tRel j)) in c.
    rewrite (subst0_rel_nth _ _ _ hy) in c. exact c. }
  pose proof (chain_trans c1 (chain_raise tx wA hl c2)) as chD.
  pose proof (prod_dom_chain_of wfΣ hNorm hInj wlu chD _ _ hjDu (vass_s_sorted hjDJ)) as ch2.
  pose proof (along_chain_to ty _ _ _ _ _ hTu) as ch0.
  rewrite ec subst_inst_prod in ch0.
  exact (hjDJ, (wlu, (wlJ, (c1, (chD, chain_trans ch0 (chain_trans ch1 ch2)))))).
Qed.

Section WalkE.
Context (u u' uJ : Instance.t).
Context (hleq : forall l : sort,
  leq_sort (global_ext_constraints Σ) (subst_instance_sort u l) (subst_instance_sort uJ l)).
Context (hleq' : forall l : sort,
  leq_sort (global_ext_constraints Σ) (subst_instance_sort u' l) (subst_instance_sort uJ l)).

(** The two argument lists walked so far ([s], [s']) and their raised forms
    ([sJ], [sJ']), along the ERASED declared types of their entries
    ([pre]): the two arguments of a sort entry are types whose lifts are
    convertible. *)
Inductive walk_inv (Γ Δ : context) :
    list term -> list term -> list term -> list term -> list term -> Type :=
| walk_inv_nil : walk_inv Γ Δ [] [] [] [] []
| walk_inv_cons ty x x' y y' pre s s' sJ sJ' :
    walk_inv Γ Δ pre s s' sJ sJ' ->
    (forall l, ty = tSort l ->
       typing Σ Γ x (tSort (subst_instance_sort u l)) ×
       typing Σ Δ x' (tSort (subst_instance_sort u' l)) ×
       wf_sort Σ (subst_instance_sort uJ l) ×
       (y = tUp (subst_instance_sort u l) (subst_instance_sort uJ l) x) ×
       (y' = tUp (subst_instance_sort u' l) (subst_instance_sort uJ l) x') ×
       convSpec0 typing Σ Γ y y' (tSort (subst_instance_sort uJ l))) ->
    walk_inv Γ Δ (ty :: pre) (x :: s) (x' :: s') (y :: sJ) (y' :: sJ').

Lemma walk_inv_nth Γ Δ pre s s' sJ sJ' j lA :
  walk_inv Γ Δ pre s s' sJ sJ' -> nth_error pre j = Some (tSort lA) ->
  ∑ x x', (nth_error s j = Some x) × (nth_error s' j = Some x') ×
    (nth_error sJ j = Some (tUp (subst_instance_sort u lA) (subst_instance_sort uJ lA) x)) ×
    (nth_error sJ' j = Some (tUp (subst_instance_sort u' lA) (subst_instance_sort uJ lA) x')) ×
    typing Σ Γ x (tSort (subst_instance_sort u lA)) ×
    typing Σ Δ x' (tSort (subst_instance_sort u' lA)) ×
    wf_sort Σ (subst_instance_sort uJ lA) ×
    convSpec0 typing Σ Γ
      (tUp (subst_instance_sort u lA) (subst_instance_sort uJ lA) x)
      (tUp (subst_instance_sort u' lA) (subst_instance_sort uJ lA) x')
      (tSort (subst_instance_sort uJ lA)).
Proof.
  intro h. induction h in j |- *; destruct j; cbn; try discriminate.
  - intro e. injection e as ->.
    destruct (p _ eq_refl) as (tx & tx' & w & -> & -> & c).
    exists x, x'.
    exact (eq_refl, (eq_refl, (eq_refl, (eq_refl, (tx, (tx', (w, c))))))).
  - apply IHh.
Qed.

(** Model: [indV_args_walk].  The declared types are read through
    [up_core]; the raised argument lists are known to be typed (this is
    [movable_ctx_inst]), and that typing replaces the sort data the old
    test stored ([entry_sort_ok]). *)
Lemma indV_args_walk (tel : context) :
  forall pre s s' sJ sJ' Γ Δ args args' n m,
    normal_ctx_bridge Σ Γ Δ ->
    movable_tel pre tel = true ->
    walk_inv Γ Δ pre s s' sJ sJ' ->
    ctx_inst (typing Σ) Γ (raise_args_from u uJ sJ tel args)
      (subst_telescope sJ 0 (subst_instance uJ tel)) ->
    ctx_inst (typing Σ) Γ (raise_args_from u' uJ sJ' tel args')
      (subst_telescope sJ' 0 (subst_instance uJ tel)) ->
    deep_args Σ Γ args (subst_telescope s 0 (subst_instance u tel)) n ->
    deep_args Σ Δ args' (subst_telescope s' 0 (subst_instance u' tel)) m ->
    normal_form_eqb Σ (el_args u tel n) (el_args u' tel m) = true ->
    argsV_sound (Σ := Σ) (el_args u tel n) ->
    All2 (fun x y => forall T, typing Σ Γ x T -> convSpec0 typing Σ Γ x y T)
      (raise_args_from u uJ sJ tel args) (raise_args_from u' uJ sJ' tel args').
Proof.
  induction tel as [|d tel0 ih];
    intros pre s s' sJ sJ' Γ Δ args args' n m hbr hm hinv hcJ hcJ' ha hb e hV.
  - cbn in ha, hb. unfold deep_args in ha, hb. depelim ha. depelim hb. constructor.
  - cbn [movable_tel] in hm. apply andb_true_iff in hm as [hd hm].
    destruct d as [na [b|] ty sd]; cbn in hd, hm; [discriminate|].
    destruct (deep_args_tel_cons_inv _ _ _ _ _ _ _ _ _ ha)
      as (a & rest & nh & nr & nA & -> & -> & ha2 & ha3).
    destruct (deep_args_tel_cons_inv _ _ _ _ _ _ _ _ _ hb)
      as (a' & rest' & mh & mr & mA & -> & -> & hb2 & hb3).
    rewrite subst_instance_cons subst_telescope_cons in hcJ.
    rewrite subst_instance_cons subst_telescope_cons in hcJ'.
    cbn [el_args raise_args_from decl_type] in *.
    remember (raise_arg u uJ sJ ty a) as y eqn:ey.
    remember (raise_arg u' uJ sJ' ty a') as y' eqn:ey'.
    destruct (ctx_inst_cons_inv _ _ _ _ _ _ _ hcJ) as [hy hcJ2].
    destruct (ctx_inst_cons_inv _ _ _ _ _ _ _ hcJ') as [hy' hcJ2'].
    cbn in hy, hy'.
    rewrite -(subst_app_telescope [y] sJ 0) in hcJ2.
    rewrite -(subst_app_telescope [y'] sJ' 0) in hcJ2'.
    cbn [normal_form_eqb] in e. apply andb_true_iff in e as [eh er].
    cbn [argsV_sound] in hV. destruct hV as [[hN hE] hVr].
    pose proof (certified_no_el _ ha2) as hne. cbn [no_el_property] in hne.
    pose proof (normal_derivation_typing Σ _ ha2) as tya. cbn [normalization_typing] in tya.
    pose proof (normal_derivation_typing Σ _ hb2) as tyb. cbn [normalization_typing] in tyb.
    destruct (annotated_typing_boundary tya) as [Su hTu].
    destruct (annotated_typing_boundary tyb) as [Su' hTuΔ].
    pose proof (normal_ctx_bridge_typing wfΣ hbr hTuΔ) as hTu'.
    destruct (annotated_typing_boundary hy) as [SJ hTJ].
    destruct (annotated_typing_boundary hy') as [SJ' hTJ'].
    destruct (entry_movable_inv _ _ hd)
      as [[[[l e]|[j [lA [e hj]]]]|[n0 [a0 [b0 [j [l [lA [e hj]]]]]]]]|[hfo hns]].
    + (* a sort *)
      pose proof (shape_sort wfΣ hNorm hInj hTu l e) as ec.
      rewrite (raise_arg_sort _ _ _ _ _ _ ec) in ey.
      rewrite (raise_arg_sort _ _ _ _ _ _ ec) in ey'. subst y y'.
      rewrite (el_arg_sort u _ _ _ ec) (el_arg_sort u' _ _ _ ec) in eh.
      rewrite (el_arg_sort u _ _ _ ec) in hE.
      cbn [nf_strip_el normal_form_eqb] in eh, hE.
      pose proof (tower_sort_normal_is_type ha2 (up_core_subst_inst_sort ty s 0 u l ec)) as hta.
      pose proof (tower_sort_normal_is_type hb2 (up_core_subst_inst_sort ty s' 0 u' l ec)) as htb.
      destruct (along_typed ty _ _ _ _ _ hTJ) as [S0 h0].
      rewrite ec subst_inst_sort in h0.
      pose proof (sort_typing_wf_sort _ _ _ h0) as w.
      destruct (hE Γ Δ _ _ _ _ _ hbr hta htb eh) as [_ hU].
      specialize (hU _ w (hleq _) (hleq' _)).
      pose proof (along_lower ty _ _ _ _ _ _ hTu tya) as tya0.
      rewrite ec subst_inst_sort in tya0.
      pose proof (along_lower ty _ _ _ _ _ _ hTuΔ tyb) as tyb0.
      rewrite ec subst_inst_sort in tyb0.
      constructor.
      * intros T hT.
        pose proof (conv_typing wfΣ _ _ _ _ hU).1 as ht'.
        exact (conversion_along_conv_path Γ _ _ _ _
          (typing_unique_path wfΣ Γ _ _ _ ht' hT) hU).
      * eapply (ih (ea ty :: pre) (a :: s) (a' :: s') (_ :: sJ) (_ :: sJ')); try eassumption.
        constructor; [exact hinv|]. intros l0 e0. rewrite e in e0. injection e0 as <-.
        exact (tya0, (tyb0, (w, (eq_refl, (eq_refl, hU))))).
    + (* an earlier variable *)
      pose proof (shape_rel wfΣ hNorm hInj hTu j e) as ec.
      rewrite (raise_arg_rel _ _ _ _ _ _ ec) in ey.
      rewrite (raise_arg_rel _ _ _ _ _ _ ec) in ey'. subst y y'.
      rewrite (el_arg_rel u _ _ _ ec) (el_arg_rel u' _ _ _ ec) in eh.
      rewrite (el_arg_rel u _ _ _ ec) in hN.
      rewrite (nf_strip_el_id _ hne) in hN.
      constructor.
      * intros T hT. exact (hN Γ Δ _ _ _ _ _ _ _ _ _ T hbr ha2 hb2 eh hT).
      * eapply (ih (ea ty :: pre) (a :: s) (a' :: s') (_ :: sJ) (_ :: sJ')); try eassumption.
        constructor; [exact hinv|]. intros l0 e0. rewrite e in e0. discriminate e0.
    + (* an arity over an earlier sort entry *)
      destruct (shape_prod wfΣ hNorm hInj hTu _ _ _ _ _ e) as [na0 [sA [sB [D [C [ec [eD eC]]]]]]].
      destruct (walk_inv_nth _ _ _ _ _ _ _ _ _ hinv hj)
        as (x & x' & hx & hx' & hyx & hyx' & tx & tx' & wA & cX).
      pose proof (normal_ctx_bridge_typing wfΣ hbr tx') as tx'Γ.
      destruct (along_typed ty _ _ _ _ _ hTu) as [Pu hPu].
      rewrite ec subst_inst_prod in hPu.
      destruct (PCUICAlphaAdmissible.inversion_tProd hPu) as [hjDu hCu].
      pose proof (shape_rel wfΣ hNorm hInj (vass_s_sorted hjDu) j eD) as cD.
      pose proof (shape_sort wfΣ hNorm hInj hCu l eC) as cC.
      destruct (arity_entry_canon Γ ty s sJ na0 sA sB D C j l lA x u uJ Su SJ
        ec cD cC hTu hTJ hx hyx tx wA (hleq lA))
        as (hjDJ & wlu & wlJ & c1 & chD & chT).
      destruct (arity_entry_canon Γ ty s' sJ' na0 sA sB D C j l lA x' u' uJ Su' SJ'
        ec cD cC hTu' hTJ' hx' hyx' tx'Γ wA (hleq' lA))
        as (hjDJ' & wlu' & _ & c1' & chD' & chT').
      rewrite (raise_arg_arity _ _ _ _ _ _ _ _ _ _ _ _ ec cD cC) in ey.
      rewrite (raise_arg_arity _ _ _ _ _ _ _ _ _ _ _ _ ec cD cC) in ey'. subst y y'.
      pose proof (up_core_subst_inst_sort C s 1 u l cC) as ecC.
      pose proof (up_core_subst_inst_sort C s' 1 u' l cC) as ecC'.
      destruct (deep_normal_at_tower_prod_inv _ _ _ _ _ _ _ _ _ _ _ ha2
        (up_core_subst_inst_prod ty s 0 u _ _ _ _ _ ec) _ ecC)
        as (b1 & C1 & f1 & r & nD & nC & nb & eC1 & -> & cT & cg & hbody & hg).
      destruct (deep_normal_at_tower_prod_inv _ _ _ _ _ _ _ _ _ _ _ hb2
        (up_core_subst_inst_prod ty s' 0 u' _ _ _ _ _ ec) _ ecC')
        as (b1' & C1' & f1' & r' & mD & mC & mb & eC1' & -> & cT' & cg' & hbody' & hg').
      rewrite (el_arg_arity u _ _ _ _ _ _ _ _ _ _ _ _ _ _ ec cD cC)
        (el_arg_arity u' _ _ _ _ _ _ _ _ _ _ _ _ _ _ ec cD cC) in eh.
      rewrite (el_arg_arity u _ _ _ _ _ _ _ _ _ _ _ _ _ _ ec cD cC) in hE.
      cbn [nf_strip_el normal_form_eqb] in eh, hE.
      rewrite ecC in eC1. rewrite ecC' in eC1'.
      pose proof (tower_sort_normal_is_type hbody eC1) as htL.
      pose proof (tower_sort_normal_is_type hbody' eC1') as htR.
      pose proof (typing_wf_local (deep_type_has_type Σ _ _ _ _ htL)) as wfL.
      pose proof (typing_wf_local (deep_type_has_type Σ _ _ _ _ htR)) as wfR.
      assert (ch : Chain Σ Γ (subst s 0 D@[u]) (subst s' 0 D@[u'])).
      { refine (chain_trans c1 (chain_raise tx wA (hleq lA) (chain_cons _ _))).
        - exists (subst_instance_sort uJ lA). exact cX.
        - exact (chain_trans (chain_sym (chain_raise tx'Γ wA (hleq' lA) (chain_nil _ _ _)))
            (chain_sym c1')). }
      pose proof (normal_ctx_bridge_vass_chain wfΣ hbr wfL wfR ch) as hbr1.
      destruct (hE _ _ _ _ _ _ _ hbr1 htL htR eh) as [_ hU].
      specialize (hU _ wlJ (hleq _) (hleq' _)).
      pose proof (chain_conv (chain_trans (chain_sym (chain_of_conv cT)) chT) cg) as ca.
      pose proof (chain_conv (chain_trans (chain_sym (chain_of_conv
        (normal_ctx_bridge_conv wfΣ hbr cT'))) chT') (normal_ctx_bridge_conv wfΣ hbr cg')) as ca'.
      assert (cDJ : convSpec0 typing Σ Γ (subst0 sJ D@[uJ]) (subst0 sJ' D@[uJ])
        (tSort (subst_instance_sort uJ sA))).
      { refine (tower_inst_conv wfΣ uJ uJ (fun l0 => eq_sort_refl _) (fun _ h => h)
          D Γ sJ sJ' 0 _ _ (vass_s_sorted hjDJ)).
        intros S0 h. rewrite cD in h |- *.
        change (subst sJ 0 (tRel j)@[uJ]) with (subst0 sJ (tRel j)) in h |- *.
        change (subst sJ' 0 (tRel j)@[uJ]) with (subst0 sJ' (tRel j)).
        rewrite (subst0_rel_nth _ _ _ hyx) in h |- *. rewrite (subst0_rel_nth _ _ _ hyx').
        exact (conversion_retype wfΣ cX h). }
      constructor.
      * intros T hT.
        exact (arity_walk_conv Γ na0 na0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T
          hjDJ hjDJ' cDJ wlu wlu' wlJ (hleq l) (hleq' l) (chain_sym chD) ca ca' hU hT).
      * eapply (ih (ea ty :: pre) (a :: s) (a' :: s') (_ :: sJ) (_ :: sJ')); try eassumption.
        constructor; [exact hinv|]. intros l0 e0. rewrite e in e0. discriminate e0.
    + (* an argument free closed node *)
      rewrite (raise_arg_atom _ _ _ _ _ hfo) in ey.
      rewrite (raise_arg_atom _ _ _ _ _ hfo) in ey'. subst y y'.
      rewrite (el_arg_atom u _ _ hfo) (el_arg_atom u' _ _ hfo) in eh.
      rewrite (el_arg_atom u _ _ hfo) in hN.
      rewrite (nf_strip_el_id _ hne) in hN.
      constructor.
      * intros T hT. exact (hN Γ Δ _ _ _ _ _ _ _ _ _ T hbr ha2 hb2 eh hT).
      * eapply (ih (ea ty :: pre) (a :: s) (a' :: s') (_ :: sJ) (_ :: sJ')); try eassumption.
        constructor; [exact hinv|]. intros l0 e0. destruct (hns _ e0).
Qed.

End WalkE.

End TowerNormal.
End AbstractPositivity.
