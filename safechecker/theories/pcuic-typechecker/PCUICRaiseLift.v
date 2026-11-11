(* Distributed under the terms of the MIT license. *)
(** * Raises are lifts

    A raise [Raise Γ X A] changes only the final sort of an arity.  This file
    shows that a raise which is not a chain factors through a syntactic
    arity: its source chains to an arity [P] whose lift [arity_up P b]
    chains to its target.  A term of type [X] therefore reaches [A] under
    one lift node, [tUp] at a sort and [tUpA] at a product, without eta
    expansion.  It also shows that raises are closed under the lift of
    their target. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICConversionChain PCUICConversionBoundary PCUICAlphaAdmissible PCUICWfUniverses
  PCUICSubstitution PCUICSubslet PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalSound PCUICNormalInjectivity
  PCUICNormalComparisonInduction PCUICChainCollapse PCUICArityRaise PCUICRaiseJoin
  PCUICComputationalNormalSound.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionElChains.
From Stdlib Require Import ssreflect.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Import TypingCertificates.

Section RaiseLift.
Context {pc : PositivityCriterion} {pst : PositivityStable}.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ).

(** A raise is a chain, or factors through the lift of a syntactic arity. *)
Definition raise_factor Γ X A :=
  ∑ P a b sP, (arity_concl P = Some a) × wf_sort Σ b ×
    leq_sort (global_ext_constraints Σ) a b ×
    typing Σ Γ P (tSort sP) ×
    typing Σ Γ (arity_up P b) (tSort (arity_up_sort P b)) ×
    Chain Σ Γ X P × Chain Σ Γ (arity_up P b) A.

Lemma raise_lift_form {Γ X A} : Raise Σ Γ X A ->
  forall sX sA, typing Σ Γ X (tSort sX) -> typing Σ Γ A (tSort sA) ->
  Chain Σ Γ X A + raise_factor Γ X A.
Proof.
  intro r.
  induction r as [Γ X A c|Γ X A a b c c' w l|Γ X A na sD sX D X' na' sD' sA D' A' c cd c' r IH];
    intros sX0 sA0 hX hA.
  - left. exact c.
  - right. pose proof (typing_wf_local hX) as wΓ.
    destruct (chain_target_sorted_any wfΣ c sX0 hX) as [sa ha].
    pose proof (conv_boundary_Sort_wf ha) as wa.
    exists (tSort a), a, b, (Sort.super a). cbn [arity_concl arity_up arity_up_sort].
    repeat split.
    + exact w.
    + exact l.
    + exact (type_Sort Σ Γ a wΓ wa).
    + exact (type_Sort Σ Γ b wΓ w).
    + exact c.
    + exact c'.
  - destruct (chain_target_sorted_any wfΣ c sX0 hX) as [s1 h1].
    destruct (chain_target_sorted_any wfΣ (chain_sym c') sA0 hA) as [s2 h2].
    destruct (inversion_tProd h1) as [ltD hX'0].
    destruct (inversion_tProd h2) as [ltD' hA'].
    pose proof (normal_ctx_transport_vass_chain (na' := na) (s' := sD) wfΣ (typing_wf_local hA') cd) as trX.
    pose proof (fst (snd trX) [] _ _ hX'0) as hX'.
    destruct (IH _ _ hX' hA') as [cod|(P1 & a & b & sP1 & hc & wb & l & hP1 & hU1 & c1 & c2)].
    + left.
      pose proof (product_chain_lifted wfΣ hNorm hInj hComparison h2 h1
        (prod_chain_relevance wfΣ hNorm hInj h2 h1 cd) cd hX' (chain_sym cod)) as back.
      exact (chain_trans c (chain_trans (chain_sym back) c')).
    + right.
      pose proof (type_Prod Σ _ na' D' P1 sD' sP1 ltD' hP1) as hP.
      pose proof (type_Prod Σ _ na' D' (arity_up P1 b) sD' (arity_up_sort P1 b) ltD' hU1) as hU.
      exists (tProd na' sD' sP1 D' P1), a, b, (Sort.sort_of_product sD' sP1).
      cbn [arity_concl arity_up arity_up_sort].
      repeat split.
      * exact hc.
      * exact wb.
      * exact l.
      * exact hP.
      * exact hU.
      * pose proof (product_chain_lifted wfΣ hNorm hInj hComparison hP h1
          (prod_chain_relevance wfΣ hNorm hInj hP h1 cd) cd hX' (chain_sym c1)) as back.
        exact (chain_trans c (chain_sym back)).
      * exact (chain_trans (product_chain_lifted wfΣ hNorm hInj hComparison hU h2
          eq_refl (chain_nil Σ Γ _) hA' c2) c').
Qed.

(** The sort of a typed syntactic arity is not propositional, and so is
    every codomain sort stored in it: each is compared, by uniqueness of the
    sort of a type, with the successor of a sort or with the sort of a
    product whose codomain is such an arity.  This is the side condition of
    [type_UpA] (TO_REVIEW note 112). *)
Lemma arity_sort_nonpropositional P : forall Γ a sP, arity_concl P = Some a ->
  typing Σ Γ P (tSort sP) -> Sort.is_propositional sP = false.
Proof.
  induction P; intros Γ a sP hc hP; cbn [arity_concl] in hc; try discriminate hc.
  - pose proof (sort_of_type_compare wfΣ hNorm hInj hP
      (type_Sort Σ Γ _ (typing_wf_local hP) (typing_sort_wf wfΣ hP))) as c.
    match type of c with eq_sort _ _ (Sort.super ?k) => destruct sP, k; cbn in c |- *; easy end.
  - destruct (inversion_tProd hP) as [ltD cod].
    pose proof (IHP2 _ _ _ hc cod) as hcod.
    pose proof (sort_of_type_compare wfΣ hNorm hInj hP (type_Prod Σ _ _ _ _ _ _ ltD cod)) as c.
    match type of c with eq_sort _ _ (Sort.sort_of_product ?k1 ?k2) =>
      destruct sP, k1, k2; cbn in c, hcod |- *; easy end.
Qed.

Lemma typed_arity_relevant P : forall Γ a sP, arity_concl P = Some a ->
  typing Σ Γ P (tSort sP) -> arity_relevant P.
Proof.
  induction P; intros Γ a sP hc hP; cbn [arity_concl] in hc; try discriminate hc; [reflexivity|].
  destruct (inversion_tProd hP) as [ltD cod]. cbn [arity_relevant].
  rw (arity_sort_nonpropositional _ _ _ _ hc cod). exact (IHP2 _ _ _ hc cod).
Qed.

(** A term reaches every type raised from its type under at most one lift
    node, which the translation to Template erases. *)
Theorem raise_lift {Γ t X A sA} :
  typing Σ Γ t X -> typing Σ Γ A (tSort sA) -> Raise Σ Γ X A ->
  ∑ t', typing Σ Γ t' A × ((t' = t) + (∑ P b, t' = up_at P b t)).
Proof.
  intros ht hA r.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) ht) as [sX hX].
  destruct (raise_lift_form r _ _ hX hA) as [c|(P & a & b & sP & hc & wb & l & hP & hU & c1 & c2)].
  - exists t. split; [exact (chain_retype wfΣ c ht)|left; reflexivity].
  - exists (up_at P b t). split; [|right; exists P, b; reflexivity].
    exact (chain_retype wfΣ c2 (ComputationalSoundness.type_up_at (chain_retype wfΣ c1 ht) hP hc
      (typed_arity_relevant _ _ _ _ hc hP) wb l hU)).
Qed.

(** Raises are closed under the lift of their target. *)
Lemma raise_arity_up P : forall Γ X s s' sX sP,
  typing Σ Γ X (tSort sX) -> typing Σ Γ P (tSort sP) -> arity_concl P = Some s ->
  wf_sort Σ s' -> leq_sort (global_ext_constraints Σ) s s' ->
  Raise Σ Γ X P -> Raise Σ Γ X (arity_up P s').
Proof.
  induction P; intros Γ X cS tS sX0 sP0 hX hP hc wtS lss r; cbn [arity_concl] in hc;
    try discriminate.
  - injection hc as ->. cbn [arity_up].
    exact (raise_up wfΣ hNorm hInj (typing_wf_local hX) (conv_boundary_Sort_wf hP) wtS lss
      (chain_nil Σ Γ _) r).
  - cbn [arity_up].
    destruct (inversion_tProd hP) as [ltA hB].
    pose proof (typing_wf_local hB) as wA.
    remember (tProd na sA sB P1 P2) as Q eqn:eQ.
    destruct r as [X Q c|X Q a b c c' w l'|X Q nb sE sY E Y nb' sE' sB0 E' B0 c cd c' r]; subst Q.
    + refine (raise_prod _ _ _ _ na sA sB P1 P2 na sA (arity_up_sort P2 tS) P1 (arity_up P2 tS)
        c (chain_nil Σ Γ _) (chain_nil Σ Γ _) _).
      exact (IHP2 _ P2 _ tS _ _ hB hB hc wtS lss (raise_refl Σ _ P2)).
    + exfalso. exact (chain_prod_sort_absurd wfΣ hNorm hInj (typing_wf_local hX) w (chain_sym c')).
    + destruct (chain_target_sorted_any wfΣ c _ hX) as [s1 h1].
      destruct (inversion_tProd h1) as [ltE hY].
      pose proof (raise_prod _ _ _ _ nb sE sY E Y nb' sE' sB0 E' B0
        (chain_nil Σ Γ _) cd c' r) as r0.
      destruct (raise_prod_codomain wfΣ hNorm hInj h1 hP (typing_wf_local hY) r0) as [cAE rYB].
      pose proof (raise_move_vass wfΣ wA cAE rYB) as rYB'.
      pose proof (normal_ctx_transport_vass_chain (na' := nb) (s' := sE) wfΣ wA cAE) as tr.
      pose proof (fst (snd tr) [] _ _ hY) as hY'.
      refine (raise_prod _ _ _ _ nb sE sY E Y na sA (arity_up_sort P2 tS) P1 (arity_up P2 tS)
        c cAE (chain_nil Σ Γ _) _).
      exact (IHP2 _ Y _ tS _ _ hY' hB hc wtS lss rYB').
Qed.

End RaiseLift.
