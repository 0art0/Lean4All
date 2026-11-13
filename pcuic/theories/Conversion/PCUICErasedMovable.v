(* Distributed under the terms of the MIT license. *)
(** Movability read on the erasure: the three obligations of TO_REVIEW
    note 150, proved before any definition changes.

    A1 [app_annotations_chain]: two typed applications of the same head to
    the same argument, as types, are related by a chain whatever their
    stored annotations are. *)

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
  PCUICNormalInjectivity PCUICNormalSound PCUICChainCollapse PCUICQuotReductRetyping.
From MetaRocq.PCUIC Require Import PCUICEraseAnnotations PCUICLiftTower.
From MetaRocq.PCUIC Require PCUICAlphaAdmissible.
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Section ErasedMovable.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ).

(** Obligation A1.  The two products are both types of the head, so they are
    chain related ([typing_unique]); [conv_app_step] then compares the two
    nodes at the left codomain, and [conversion_retype] at the given sort. *)
Lemma app_annotations_conv Γ na sA sB A B na' sA' sB' A' B' f a s :
  Σ ;;; Γ |- tApp na sA sB A B f a : tSort s ->
  Σ ;;; Γ |- tApp na' sA' sB' A' B' f a : tSort s ->
  convSpec0 typing Σ Γ (tApp na sA sB A B f a) (tApp na' sA' sB' A' B' f a) (tSort s).
Proof.
  intros h h'.
  destruct (inversion_App_parts h) as [_ [_ [hf ha]]].
  destruct (inversion_App_parts h') as [_ [_ [hf' _]]].
  pose proof (conv_app_step wfΣ hNorm hInj (na'' := na') h hf'
    (typing_unique wfΣ Γ f _ _ hf hf')
    (conv_Refl typing Σ Γ _ _ hf) (conv_Refl typing Σ Γ _ _ ha)) as c.
  exact (conversion_retype wfΣ c h).
Qed.

Lemma app_annotations_chain Γ na sA sB A B na' sA' sB' A' B' f a s s' :
  Σ ;;; Γ |- tApp na sA sB A B f a : tSort s ->
  Σ ;;; Γ |- tApp na' sA' sB' A' B' f a : tSort s' ->
  Chain Σ Γ (tApp na sA sB A B f a) (tApp na' sA' sB' A' B' f a).
Proof.
  intros h h'.
  destruct (inversion_App_parts h) as [_ [_ [hf ha]]].
  destruct (inversion_App_parts h') as [_ [_ [hf' _]]].
  pose proof (conv_app_step wfΣ hNorm hInj (na'' := na') h hf'
    (typing_unique wfΣ Γ f _ _ hf hf')
    (conv_Refl typing Σ Γ _ _ hf) (conv_Refl typing Σ Γ _ _ ha)) as c.
  exact (chain_of_conv (conversion_retype wfΣ c h)).
Qed.

(** ** A typed type with a first order erasure has no arity lift on its spine

    [ea] erases the arity lifts [tUpA] as well as the lifts [tUp].  An arity
    lift is typed at a product, and a product is not chain related to a sort
    ([chain_prod_sort_absurd]): under the lifts at its root, a term typed at
    a sort is not an arity lift.  So the shape the erasure shows is the shape
    of the core. *)
Lemma ea_up_core T : ea (up_core T) = ea T.
Proof. induction T; try reflexivity. cbn. assumption. Qed.

Lemma up_core_not_up T s s' A : up_core T = tUp s s' A -> False.
Proof. induction T; try discriminate. cbn. assumption. Qed.

Lemma upA_not_sorted {Γ T s' f s} : Σ ;;; Γ |- tUpA T s' f : tSort s -> False.
Proof.
  intro h.
  destruct (PCUICAlphaAdmissible.inversion_tUpA h)
    as (na & sA & sB & A & B & s1 & sT & sU & e & hg & hT & hc & hws & hle & hU).
  subst T.
  pose proof (type_UpA _ _ _ _ _ _ _ _ _ _ _ _ hg hT hc (PCUICTyping.typing_tUpA_relevant h) hws hle hU) as h2.
  pose proof (typing_unique wfΣ _ _ _ _ h2 h) as ch. cbn [PCUICAst.arity_up] in ch, hU.
  exact (chain_prod_sort_absurd wfΣ hNorm hInj hU ch).
Qed.

Lemma sorted_ea_sort {Γ T s l} :
  Σ ;;; Γ |- T : tSort s -> ea T = tSort l -> up_core T = tSort l.
Proof.
  intros h e. rewrite -ea_up_core in e.
  destruct (up_core_typed h) as [s0 h0].
  destruct (up_core T) eqn:E; cbn in e; try discriminate e;
    try solve [exfalso; exact (up_core_not_up _ _ _ _ E)];
    try solve [exfalso; exact (upA_not_sorted h0)].
  exact e.
Qed.

Lemma sorted_ea_rel {Γ T s j} :
  Σ ;;; Γ |- T : tSort s -> ea T = tRel j -> up_core T = tRel j.
Proof.
  intros h e. rewrite -ea_up_core in e.
  destruct (up_core_typed h) as [s0 h0].
  destruct (up_core T) eqn:E; cbn in e; try discriminate e;
    try solve [exfalso; exact (up_core_not_up _ _ _ _ E)];
    try solve [exfalso; exact (upA_not_sorted h0)].
  exact e.
Qed.

Lemma sorted_ea_arity {Γ T s n a b j l} :
  Σ ;;; Γ |- T : tSort s -> ea T = tProd n a b (tRel j) (tSort l) ->
  ∑ na sA sB D C, (up_core T = tProd na sA sB D C) × (up_core D = tRel j) × (up_core C = tSort l).
Proof.
  intros h e. rewrite -ea_up_core in e.
  destruct (up_core_typed h) as [s0 h0].
  destruct (up_core T) eqn:E; cbn in e; try discriminate e;
    try solve [exfalso; exact (up_core_not_up _ _ _ _ E)];
    try solve [exfalso; exact (upA_not_sorted h0)].
  injection e as _ _ _ eD eC.
  destruct (PCUICAlphaAdmissible.inversion_tProd h0) as [hD hC].
  do 5 eexists. split; [reflexivity|]. split.
  - exact (sorted_ea_rel (unlift_TypUniv hD) eD).
  - exact (sorted_ea_sort hC eC).
Qed.


End ErasedMovable.
End AbstractPositivity.
