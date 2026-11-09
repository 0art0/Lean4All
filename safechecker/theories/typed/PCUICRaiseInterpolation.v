(* Distributed under the terms of the MIT license. *)
(** * Interpolating raises (plan step 2 (iii))

    A raise [Raise Γ X T] changes only the final sorts of an arity.  This file
    proves that raises are antisymmetric up to chains, that a term whose type
    is a sort reaches every larger sort through a lift, and that a type lying
    between two instances [X {0 := a}] and [T {0 := a}] of a raise under a
    binder is itself an instance of a type lying between [X] and [T].  The
    reader uses these facts to elaborate a term at any type between its
    inferred and its assigned type without eta expansion. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICConversionChain PCUICConversionBoundary PCUICAlphaAdmissible PCUICWfUniverses
  PCUICSubstitution PCUICSubslet PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalSound PCUICNormalInjectivity
  PCUICNormalComparisonInduction PCUICChainCollapse PCUICArityRaise PCUICRaiseJoin.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionElChains.
From Stdlib Require Import ssreflect.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Import TypingCertificates.

Section Interpolation.
Context {pc : PositivityCriterion} {pst : PositivityStable}.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ).

Lemma chain_sort_eq {Γ a b} : wf_local Σ Γ -> wf_sort Σ a -> wf_sort Σ b ->
  compare_sort Σ Conv a b -> Chain Σ Γ (tSort a) (tSort b).
Proof.
  intros wΓ wa wb e.
  exact (chain_cons (Sort.super b; cumul_Sort _ _ _ _ _ _ wΓ wa wb e) (chain_nil Σ Γ _)).
Qed.

(** Every sorted type has a weak head normal form it chains to. *)
Lemma type_whnf_chain {Γ P s} : typing Σ Γ P (tSort s) ->
  ∑ H, Chain Σ Γ P H × whnf Σ Γ H × typing Σ Γ H (tSort s).
Proof.
  intro h.
  destruct (comparison_type_normalization wfΣ hNorm h) as [n cert].
  destruct (deep_type_reduction_certificate _ _ _ _ _ cert) as [H [red _]].
  destruct (deep_red_type_cumul red) as [cv wh].
  exists H. split; [exact (chain_cons (s; cv) (chain_nil Σ Γ H))|split; [exact wh|]].
  exact (cumul_typing wfΣ _ Conv _ _ _ cv).2.
Qed.

(** Raises are antisymmetric up to chains. *)
Lemma raise_antisym {Γ X P sX sP} :
  typing Σ Γ X (tSort sX) -> typing Σ Γ P (tSort sP) ->
  Raise Σ Γ X P -> Raise Σ Γ P X -> Chain Σ Γ X P.
Proof.
  intros hX hP r. revert sX sP hX hP.
  induction r as [Γ X A c|Γ X A a b c c' w l|Γ X A na sD sX D X' na' sD' sA D' A' c cd c' r IH];
    intros sX0 sP hX hP back.
  - exact c.
  - pose proof (typing_wf_local hX) as wΓ.
    destruct (chain_target_sorted_any wfΣ c sX0 hX) as [sa ha].
    pose proof (conv_boundary_Sort_wf ha) as wa.
    pose proof (raise_chain_right Σ (raise_chain_left Σ c' back) c) as rba.
    destruct (raise_from_sort wfΣ hNorm hInj wΓ w rba) as [d [cda [wd lbd]]].
    pose proof (chain_sorts wfΣ hNorm hInj wΓ wd cda) as eda.
    assert (eab : compare_sort Σ Conv a b).
    { apply leq_sort_antisym; [exact l|]. etransitivity; [exact lbd|]. now apply eq_leq_sort. }
    exact (chain_trans c (chain_trans (chain_sort_eq wΓ wa w eab) c')).
  - destruct (chain_target_sorted_any wfΣ c sX0 hX) as [s1 h1].
    destruct (chain_target_sorted_any wfΣ (chain_sym c') sP hP) as [s2 h2].
    pose proof (raise_chain_right Σ (raise_chain_left Σ c' back) c) as rb.
    destruct (inversion_tProd h1) as [ltD hX'].
    destruct (inversion_tProd h2) as [ltD' hA'].
    pose proof (typing_wf_local hA') as wD'.
    destruct (raise_prod_codomain wfΣ hNorm hInj h2 h1 wD' rb) as [cDD' rb'].
    pose proof (normal_ctx_transport_vass_chain (na' := na) (s' := sD) wfΣ wD' (chain_sym cDD')) as tr.
    pose proof (fst (snd tr) [] _ _ hX') as hX'2.
    pose proof (IH _ _ hX'2 hA' rb') as cod.
    pose proof (normal_ctx_transport_vass_chain (na' := na') (s' := sD') wfΣ (typing_wf_local hX') cDD') as tr'.
    pose proof (chain_transport tr' [] cod) as cod'.
    pose proof (fst (snd tr') [] _ _ hA') as hA'2.
    eapply chain_trans; [exact c|]. eapply chain_trans; [|exact c'].
    exact (product_chain_lifted wfΣ hNorm hInj hComparison h1 h2 (prod_chain_relevance wfΣ hNorm hInj h1 h2 cDD')
      cDD' hA'2 cod').
Qed.

(** A term whose type is a sort reaches every type raised from it by a lift. *)
Lemma interpolate_sort {Γ t X x P} :
  typing Σ Γ t X -> Chain Σ Γ X (tSort x) -> Raise Σ Γ X P ->
  ∑ c, typing Σ Γ (tUp x c t) P.
Proof.
  intros ht cx r.
  pose proof (chain_retype wfΣ cx ht) as htx.
  pose proof (typing_wf_sort wfΣ htx) as wx.
  destruct (raise_from_sort wfΣ hNorm hInj (typing_wf_local ht) wx
    (raise_chain_left Σ (chain_sym cx) r)) as [c [cc [wc l]]].
  exists c. exact (chain_retype wfΣ cc (type_Up Σ Γ t x c htx wc l)).
Qed.

(** A term reaches every type between its type and a chained one. *)
Lemma interpolate_chain {Γ X P T sX sP} :
  typing Σ Γ X (tSort sX) -> typing Σ Γ P (tSort sP) ->
  Raise Σ Γ X P -> Raise Σ Γ P T -> Chain Σ Γ X T -> Chain Σ Γ X P.
Proof.
  intros hX hP r r' c. exact (raise_antisym hX hP r (raise_chain_right Σ r' (chain_sym c))).
Qed.

Lemma subst_sorted {Γ Γ' Δ s t u} : subslet Σ Γ s Γ' ->
  typing Σ (Γ ,,, Γ' ,,, Δ) t (tSort u) ->
  typing Σ (Γ ,,, subst_context s 0 Δ) (subst s #|Δ| t) (tSort u).
Proof.
  intros hs h.
  exact (substitution_prop hs (substitution_wf_local hs (typing_wf_local h)) h).
Qed.

(** A type between two instances of a raise is an instance of a type between
    its two sides. *)
Lemma raise_interpolate {Γ Γ' Δ s B' B P sB' sB sP} :
  subslet Σ Γ s Γ' ->
  typing Σ (Γ ,,, Γ' ,,, Δ) B' (tSort sB') -> typing Σ (Γ ,,, Γ' ,,, Δ) B (tSort sB) ->
  typing Σ (Γ ,,, subst_context s 0 Δ) P (tSort sP) ->
  Raise Σ (Γ ,,, Γ' ,,, Δ) B' B ->
  Raise Σ (Γ ,,, subst_context s 0 Δ) (subst s #|Δ| B') P ->
  Raise Σ (Γ ,,, subst_context s 0 Δ) P (subst s #|Δ| B) ->
  ∑ Pb sPb, typing Σ (Γ ,,, Γ' ,,, Δ) Pb (tSort sPb) ×
    Raise Σ (Γ ,,, Γ' ,,, Δ) B' Pb × Raise Σ (Γ ,,, Γ' ,,, Δ) Pb B ×
    Chain Σ (Γ ,,, subst_context s 0 Δ) (subst s #|Δ| Pb) P.
Proof.
  intros hs hB' hB hP r. remember (Γ ,,, Γ' ,,, Δ) as G eqn:eG.
  revert Δ eG sB' sB P sP hB' hB hP.
  induction r as [G X A c|G X A a b c c' w l|G X A na sD sX D X' na' sD' sA D' A' c cd c' r IH];
    intros Δ eG sB'0 sB0 P0 sP0 hB' hB hP r1 r2; subst G.
  - exists X, sB'0. split; [exact hB'|split; [exact (raise_chain _ _ _ _ (chain_nil _ _ _))|
      split; [exact (raise_chain _ _ _ _ c)|]]].
    exact (interpolate_chain (subst_sorted hs hB') hP r1 r2 (chain_substitution wfΣ hs c)).
  - pose proof (typing_wf_local hP) as wΓσ.
    destruct (chain_target_sorted_any wfΣ c _ hB') as [sa ha].
    pose proof (conv_boundary_Sort_wf ha) as wa.
    pose proof (chain_substitution wfΣ hs c) as cσ. cbn in cσ.
    destruct (raise_from_sort wfΣ hNorm hInj wΓσ wa (raise_chain_left Σ (chain_sym cσ) r1))
      as [p [cp [wp lap]]].
    pose proof (chain_substitution wfΣ hs c') as c'σ. cbn in c'σ.
    destruct (raise_to_sort wfΣ hNorm hInj wΓσ w (raise_chain_right Σ r2 (chain_sym c'σ)))
      as [q [cq lqb]].
    pose proof (chain_sorts wfΣ hNorm hInj wΓσ wp (chain_trans cp cq)) as e.
    exists (tSort p), (Sort.super p).
    split; [exact (type_Sort Σ _ p (typing_wf_local hB') wp)|split; [|split]].
    + exact (raise_sort _ _ _ _ a p c (chain_nil _ _ _) wp lap).
    + refine (raise_sort _ _ _ _ p b (chain_nil _ _ _) c' w _).
      etransitivity; [|exact lqb]. now apply eq_leq_sort.
    + cbn. exact cp.
  - destruct (chain_target_sorted_any wfΣ c _ hB') as [s1 h1].
    destruct (chain_target_sorted_any wfΣ (chain_sym c') _ hB) as [s2 h2].
    pose proof (subst_sorted hs h1) as hσ1. pose proof (subst_sorted hs h2) as hσ2.
    cbn [subst] in hσ1, hσ2.
    pose proof (chain_substitution wfΣ hs c) as cσ. cbn [subst] in cσ.
    pose proof (chain_substitution wfΣ hs c') as c'σ. cbn [subst] in c'σ.
    destruct (type_whnf_chain hP) as [H [cPH [whH hH]]].
    pose proof (raise_chain_right Σ (raise_chain_left Σ (chain_sym cσ) r1) cPH) as r1'.
    destruct (raise_prod_source wfΣ hNorm hInj hσ1 hH whH r1') as (nP & sP1 & sP2 & DP & P1 & ->).
    pose proof (raise_chain_right Σ (raise_chain_left Σ (chain_sym cPH) r2) (chain_sym c'σ)) as r2'.
    pose proof (typing_wf_local (snd (inversion_tProd hσ1))) as wDσ.
    pose proof (typing_wf_local (snd (inversion_tProd hH))) as wPσ.
    pose proof (typing_wf_local (snd (inversion_tProd hσ2))) as wD'σ.
    destruct (raise_prod_codomain wfΣ hNorm hInj hσ1 hH wDσ r1') as [cPD rX1].
    destruct (raise_prod_codomain wfΣ hNorm hInj hH hσ2 wPσ r2') as [cDP rP1].
    pose proof (raise_move_vass wfΣ wD'σ (chain_trans cDP cPD) rX1) as rX1'.
    pose proof (raise_move_vass wfΣ wD'σ cDP rP1) as rP1'.
    pose proof (normal_ctx_transport_vass_chain (na' := nP) (s' := sP1) wfΣ wD'σ cDP) as trP.
    pose proof (fst (snd trP) [] _ _ (snd (inversion_tProd hH))) as hP1.
    destruct (inversion_tProd h2) as [ltD' hA'].
    pose proof (normal_ctx_transport_vass_chain (na' := na) (s' := sD) wfΣ (typing_wf_local hA') cd) as trX.
    pose proof (fst (snd trX) [] _ _ (snd (inversion_tProd h1))) as hX'.
    specialize (IH (Δ ,, vass na' sD' D') eq_refl).
    change (Δ ,, vass na' sD' D') with (vass na' sD' D' :: Δ) in IH.
    rewrite subst_context_snoc in IH. cbn [length subst_decl map_decl decl_type vass] in IH.
    rewrite Nat.add_0_r in IH.
    destruct (IH _ _ P1 _ hX' hA' hP1 rX1' rP1') as [Pb1 [sPb1 [hPb1 [rXPb1 [rPb1A cPb1]]]]].
    pose proof (type_Prod Σ _ na' D' Pb1 sD' sPb1 ltD' hPb1) as hPb.
    exists (tProd na' sD' sPb1 D' Pb1), (Sort.sort_of_product sD' sPb1).
    split; [exact hPb|split; [|split]].
    + exact (raise_prod _ _ _ _ na sD sX D X' na' sD' sPb1 D' Pb1 c cd (chain_nil _ _ _) rXPb1).
    + exact (raise_prod _ _ _ _ na' sD' sPb1 D' Pb1 na' sD' sA D' A'
        (chain_nil _ _ _) (chain_nil _ _ _) c' rPb1A).
    + pose proof (subst_sorted hs hPb) as hσPb. cbn [subst] in hσPb |- *.
      eapply chain_trans; [|exact (chain_sym cPH)].
      exact (product_chain_lifted wfΣ hNorm hInj hComparison hσPb hH
        (prod_chain_relevance wfΣ hNorm hInj hσPb hH cDP) cDP hP1 cPb1).
Qed.

(** A type between a product and a product of the same domain is a product
    whose codomain lies between theirs. *)
Lemma interpolate_product {Γ na sa sX sb A Xb B P sP s1 s2} :
  typing Σ Γ (tProd na sa sX A Xb) (tSort s1) -> typing Σ Γ (tProd na sa sb A B) (tSort s2) ->
  typing Σ Γ P (tSort sP) ->
  Raise Σ Γ (tProd na sa sX A Xb) P -> Raise Σ Γ P (tProd na sa sb A B) ->
  ∑ P1 sP1, typing Σ (Γ ,, vass na sa A) P1 (tSort sP1) ×
    Raise Σ (Γ ,, vass na sa A) Xb P1 × Raise Σ (Γ ,, vass na sa A) P1 B ×
    Chain Σ Γ (tProd na sa sP1 A P1) P.
Proof.
  intros h1 h2 hP r1 r2.
  destruct (type_whnf_chain hP) as [H [cPH [whH hH]]].
  pose proof (raise_chain_right Σ r1 cPH) as r1'.
  destruct (raise_prod_source wfΣ hNorm hInj h1 hH whH r1') as (nP & sP1 & sP2 & DP & P1 & ->).
  pose proof (raise_chain_left Σ (chain_sym cPH) r2) as r2'.
  pose proof (typing_wf_local (snd (inversion_tProd h1))) as wA.
  pose proof (typing_wf_local (snd (inversion_tProd hH))) as wP.
  destruct (raise_prod_codomain wfΣ hNorm hInj h1 hH wA r1') as [cPA rX1].
  destruct (raise_prod_codomain wfΣ hNorm hInj hH h2 wP r2') as [cAP rP1].
  pose proof (raise_move_vass wfΣ wA cAP rP1) as rP1'.
  pose proof (normal_ctx_transport_vass_chain (na' := nP) (s' := sP1) wfΣ wA cAP) as tr.
  pose proof (fst (snd tr) [] _ _ (snd (inversion_tProd hH))) as hP1.
  destruct (inversion_tProd h1) as [ltA _].
  pose proof (type_Prod Σ _ na A P1 sa _ ltA hP1) as hQ.
  exists P1, sP2. split; [exact hP1|split; [exact rX1|split; [exact rP1'|]]].
  eapply chain_trans; [|exact (chain_sym cPH)].
  exact (product_chain_lifted wfΣ hNorm hInj hComparison hQ hH
    (prod_chain_relevance wfΣ hNorm hInj hQ hH cAP) cAP hP1 (chain_nil _ _ _)).
Qed.
End Interpolation.
