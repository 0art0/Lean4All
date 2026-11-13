(* Distributed under the terms of the MIT license. *)
(** Chains of products from chains of their domains or codomains. *)

From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICEquality PCUICCumulativitySpec
  PCUICGlobalEnv PCUICWfUniverses PCUICClosedTyp PCUICLiftSubst PCUICUnivSubst
  PCUICConversionBoundary PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingUnique PCUICConversionChain PCUICAnnotatedSpine
  PCUICAnnotatedTypingBoundary PCUICSubstitution PCUICSubslet PCUICTelescopeWf
  PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICDeepNormalDeterminism PCUICNormalSyntax PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalSound PCUICChainCollapse PCUICQuotReductRetyping PCUICErasedMovable.
From MetaRocq.PCUIC Require Import PCUICEraseAnnotations PCUICLiftTower.
From MetaRocq.PCUIC Require PCUICAlphaAdmissible.
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".

(** * Chains of products from chains of their parts

    A chain between two domains, or between two codomains, gives a chain
    between the products: a conversion step is the congruence [conv_Prod], a
    lift of the domain is [conv_up_dom], a lift of the codomain is
    [conv_up_Prod] taken at the sort of the lifted product.  The stored
    sorts are compared by unicity of sorts, hence the two assumptions. *)

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Section ProductChains.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
        {Σ : global_env_ext} (wfΣ : wf Σ)
        (hNorm : TypingCertificates.DeepNormalizationIn Σ)
        (hInj : DeepTypeCtorInjStatement Σ).

Lemma vass_s_sorted {Γ} {na : aname} {A s} :
  lift_typing typing Σ Γ (j_vass_s na A s) -> Σ ;;; Γ |- A : tSort s.
Proof. intros (_ & s0 & hA & b). destruct b as [[e r]]. cbn in e. subst s0. exact hA. Qed.

Lemma vass_s_rel {Γ} {na : aname} {A s} :
  lift_typing typing Σ Γ (j_vass_s na A s) -> relevance_of_sort s = na.(binder_relevance).
Proof. intros (_ & s0 & hA & b). destruct b as [[e r]]. cbn in e, r. subst s0. exact r. Qed.

Lemma vass_s_intro {Γ} {na : aname} {A s} :
  Σ ;;; Γ |- A : tSort s -> relevance_of_sort s = na.(binder_relevance) ->
  lift_typing typing Σ Γ (j_vass_s na A s).
Proof.
  intros h r. split; [exact tt|]. exists s. split; [exact h|].
  constructor. split; cbn; [reflexivity|exact r].
Qed.

Lemma vass_s_wf {Γ} {na : aname} {A s} :
  lift_typing typing Σ Γ (j_vass_s na A s) -> wf_local Σ (Γ ,, vass na s A).
Proof.
  intro h. apply All_local_env_snoc; [exact (typing_wf_local (vass_s_sorted h))|exact h].
Qed.

Lemma vass_s_resort {Γ} {na : aname} {A s s'} :
  lift_typing typing Σ Γ (j_vass_s na A s) -> Σ ;;; Γ |- A : tSort s' ->
  lift_typing typing Σ Γ (j_vass_s na A s').
Proof.
  intros h h'. apply (vass_s_intro h').
  rewrite -(vass_s_rel h).
  exact (eq_sym (compare_sort_relevance
    (sort_of_type_compare wfΣ hNorm hInj (vass_s_sorted h) h'))).
Qed.

(** ** The codomain *)

Lemma cod_resort {Γ} {na : aname} {sA A B sB sB'} :
  lift_typing typing Σ Γ (j_vass_s na A sA) ->
  Σ ;;; Γ ,, vass na sA A |- B : tSort sB ->
  Σ ;;; Γ ,, vass na sA A |- B : tSort sB' ->
  cstep Σ Γ (tProd na sA sB A B) (tProd na sA sB' A B).
Proof.
  intros hA hB hB'. eexists.
  refine (conv_Prod typing Σ Γ na na A A B B sA sA sB sB' _ _ _ _ _ hA _ _).
  - reflexivity.
  - reflexivity.
  - exact (typing_wf_sort wfΣ (vass_s_sorted hA)).
  - exact (sort_of_type_compare wfΣ hNorm hInj hB hB').
  - exact (typing_wf_sort wfΣ hB').
  - exact (conv_Refl typing Σ Γ _ _ (vass_s_sorted hA)).
  - exact (conv_Refl typing Σ _ _ _ hB).
Qed.

Lemma cod_raise {Γ} {na : aname} {sA A B s0 s1} :
  lift_typing typing Σ Γ (j_vass_s na A sA) ->
  Σ ;;; Γ ,, vass na sA A |- B : tSort s0 ->
  wf_sort Σ s1 -> leq_sort (global_ext_constraints Σ) s0 s1 ->
  Chain Σ Γ (tProd na sA s0 A B) (tProd na sA s1 A (tUp s0 s1 B)).
Proof.
  intros hA hB w l.
  set (S' := Sort.sort_of_product sA s1).
  pose proof (type_Up _ _ _ _ _ hB w l) as hB1.
  pose proof (type_Prod Σ Γ na _ _ _ _ hA hB) as hP0.
  pose proof (type_Prod Σ Γ na _ _ _ _ hA hB1) as hP1.
  pose proof (typing_wf_sort wfΣ hP1) as wS.
  pose proof (typing_wf_sort wfΣ (vass_s_sorted hA)) as wA.
  assert (l0 : leq_sort (global_ext_constraints Σ) (Sort.sort_of_product sA s0) S').
  { apply leq_sort_product_mon; [reflexivity|exact l]. }
  assert (l1 : leq_sort (global_ext_constraints Σ) s1 S') by apply leq_sort_product.
  refine (chain_raise hP0 wS l0 _).
  refine (chain_cons (existT _ _ (conv_up_Prod typing Σ Γ na A B sA s0 S' hA hB wS l0)) _).
  assert (c2 : convSpec0 typing Σ Γ (tProd na sA S' A (tUp s0 S' B))
            (tProd na sA S' A (tUp s1 S' (tUp s0 s1 B))) (tSort (Sort.sort_of_product sA S'))).
  { refine (conv_Prod typing Σ Γ na na A A _ _ sA sA S' S' _ _ wA _ wS hA _ _);
      try reflexivity.
    - exact (conv_Refl typing Σ Γ _ _ (vass_s_sorted hA)).
    - exact (conv_Sym _ _ _ _ _ _ (conv_up_up typing Σ _ B s0 s1 S' hB w wS l l1)). }
  refine (chain_cons (existT _ _ c2) _).
  refine (chain_cons (existT _ _ (conv_Sym _ _ _ _ _ _
    (conv_up_Prod typing Σ Γ na A (tUp s0 s1 B) sA s1 S' hA hB1 wS _))) _);
    [reflexivity|].
  refine (chain_lower hP1 wS _ (chain_nil _ _ _)). reflexivity.
Qed.

Lemma prod_cod_chain_of {Γ} {na : aname} {sA A B B'} :
  lift_typing typing Σ Γ (j_vass_s na A sA) ->
  Chain Σ (Γ ,, vass na sA A) B B' ->
  forall sB sB',
  Σ ;;; Γ ,, vass na sA A |- B : tSort sB ->
  Σ ;;; Γ ,, vass na sA A |- B' : tSort sB' ->
  Chain Σ Γ (tProd na sA sB A B) (tProd na sA sB' A B').
Proof.
  intros hA ch.
  pose proof (typing_wf_sort wfΣ (vass_s_sorted hA)) as wA.
  induction ch as [B|B X B' [r st] ch IH|B s0 s1 B' h w l ch IH|B s0 s1 B' h w l ch IH];
    intros sB sB' hB hB'.
  - exact (chain_cons (cod_resort hA hB hB') (chain_nil _ _ _)).
  - destruct (conv_typing wfΣ _ _ _ _ st) as [hBr hXr].
    refine (chain_cons (cod_resort hA hB hBr) _).
    refine (chain_cons (existT _ _ (conv_Prod typing Σ Γ na na A A B X sA sA r r
      _ _ wA _ (typing_wf_sort wfΣ hBr) hA
      (conv_Refl typing Σ Γ _ _ (vass_s_sorted hA)) st)) (IH _ _ hXr hB')); reflexivity.
  - refine (chain_cons (cod_resort hA hB h) _).
    exact (chain_trans (cod_raise hA h w l) (IH _ _ (type_Up _ _ _ _ _ h w l) hB')).
  - refine (chain_cons (cod_resort hA hB (type_Up _ _ _ _ _ h w l)) _).
    exact (chain_trans (chain_sym (cod_raise hA h w l)) (IH _ _ h hB')).
Qed.

(** ** The domain, under a codomain that is a sort *)

Lemma dom_resort {Γ} {na : aname} {sA sA' A k} :
  wf_sort Σ k ->
  lift_typing typing Σ Γ (j_vass_s na A sA) -> Σ ;;; Γ |- A : tSort sA' ->
  cstep Σ Γ (tProd na sA (Sort.super k) A (tSort k)) (tProd na sA' (Sort.super k) A (tSort k)).
Proof.
  intros wk hA hA'. eexists.
  refine (conv_Prod typing Σ Γ na na A A _ _ sA sA' _ _ _ _ _ _ _ hA _ _).
  - reflexivity.
  - exact (sort_of_type_compare wfΣ hNorm hInj (vass_s_sorted hA) hA').
  - exact (typing_wf_sort wfΣ hA').
  - reflexivity.
  - now apply wf_sort_super.
  - exact (conv_Refl typing Σ Γ _ _ (vass_s_sorted hA)).
  - exact (conv_Refl typing Σ _ _ _ (type_Sort Σ _ k (vass_s_wf hA) wk)).
Qed.

Lemma prod_dom_chain_of {Γ} {na : aname} {k A A'} :
  wf_sort Σ k ->
  Chain Σ Γ A A' ->
  forall sA sA',
  lift_typing typing Σ Γ (j_vass_s na A sA) -> Σ ;;; Γ |- A' : tSort sA' ->
  Chain Σ Γ (tProd na sA (Sort.super k) A (tSort k)) (tProd na sA' (Sort.super k) A' (tSort k)).
Proof.
  intros wk ch.
  assert (wsk : wf_sort Σ (Sort.super k)) by now apply wf_sort_super.
  induction ch as [A|A X A' [r st] ch IH|A s0 s1 A' h w l ch IH|A s0 s1 A' h w l ch IH];
    intros sA sA' hA hA'.
  - exact (chain_cons (dom_resort wk hA hA') (chain_nil _ _ _)).
  - destruct (conv_typing wfΣ _ _ _ _ st) as [hAr hXr].
    pose proof (vass_s_resort hA hAr) as hjr.
    refine (chain_cons (dom_resort wk hA hAr) _).
    refine (chain_cons (existT _ _ (conv_Prod typing Σ Γ na na A X _ _ r r _ _
      _ _ (typing_wf_sort wfΣ hAr) _ wsk hjr st
      (conv_Refl typing Σ _ _ _ (type_Sort Σ _ k (vass_s_wf hjr) wk)))) _); try reflexivity.
    refine (IH _ _ (vass_s_intro hXr _) hA').
    exact (vass_s_rel hjr).
  - pose proof (vass_s_resort hA h) as hj0.
    pose proof (lift_typing_vass_up hj0 w l) as hj1.
    pose proof (type_Sort Σ _ k (vass_s_wf hj0) wk) as hB0.
    pose proof (type_Sort Σ _ k (vass_s_wf hj1) wk) as hB1.
    pose proof (type_Prod Σ Γ na _ _ _ _ hj0 hB0) as hP0.
    pose proof (typing_wf_sort wfΣ (type_Prod Σ Γ na _ _ _ _ hj1 hB1)) as wP1.
    refine (chain_cons (dom_resort wk hA h) _).
    refine (chain_raise hP0 wP1 (sort_of_product_mono_dom _ _ _ _ l) _).
    refine (chain_cons (existT _ _ (conv_Sym _ _ _ _ _ _
      (conv_up_dom typing Σ Γ na A (tSort k) s0 s1 (Sort.super k) hj0 hB0 hB1 w wP1 l))) _).
    exact (IH _ _ hj1 hA').
  - pose proof (type_Up _ _ _ _ _ h w l) as hU.
    pose proof (vass_s_resort hA hU) as hj1.
    assert (hj0 : lift_typing typing Σ Γ (j_vass_s na A s0)).
    { apply (vass_s_intro h). rewrite -(vass_s_rel hj1). exact (leq_relevance_eq l). }
    pose proof (type_Sort Σ _ k (vass_s_wf hj0) wk) as hB0.
    pose proof (type_Sort Σ _ k (vass_s_wf hj1) wk) as hB1.
    pose proof (type_Prod Σ Γ na _ _ _ _ hj0 hB0) as hP0.
    pose proof (typing_wf_sort wfΣ (type_Prod Σ Γ na _ _ _ _ hj1 hB1)) as wP1.
    refine (chain_cons (dom_resort wk hA hU) _).
    refine (chain_cons (existT _ _
      (conv_up_dom typing Σ Γ na A (tSort k) s0 s1 (Sort.super k) hj0 hB0 hB1 w wP1 l)) _).
    refine (chain_lower hP0 wP1 (sort_of_product_mono_dom _ _ _ _ l) _).
    exact (IH _ _ hj0 hA').
Qed.

End ProductChains.
End AbstractPositivity.
