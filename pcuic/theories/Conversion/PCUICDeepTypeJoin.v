(* Distributed under the terms of the MIT license. *)
(** Compatibility assembly from active deep normalization. Product-chain
   injectivity and type agreement use the direct sort-coherence proofs in
   [PCUICTypeJoin]; their coherence producer still assumes normalization.
   The older weak-head propagation helpers remain for shape and iota
   consumers. Longer notes: [proof-commentary.md#pcuicdeeptypejoin]. *)

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction
     PCUICLiftSubst PCUICUnivSubst PCUICEquality PCUICCumulativitySpec PCUICTyping
     PCUICGlobalEnv PCUICCumulTypingCore PCUICClosedTyp PCUICContextConversionTyp
     PCUICValidity PCUICValidityCase PCUICValidityFull PCUICWfUniverses
     PCUICSortRelevance PCUICIndSpine PCUICTelescopeChain.
From MetaRocq.PCUIC Require PCUICTypeJoin PCUICInjectivity PCUICRelevanceUnique
     PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require PCUICChainProdInj PCUICAlgoConvReduction.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormal PCUICNormalReduction
     PCUICNormalInjectivity PCUICNormalComplete PCUICNormalSound PCUICNormalDet.

From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section DeepTypeJoin.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context {norm : DeepNormalizationIn Σ}.
Context (hTest : IrrelevantCaseTestConsistent Σ).
Context (hInj : DeepTypeCtorInjStatement Σ).
Context (gaps : CumulTypingStatement Σ).
Context (htel : PCUICTypeJoin.ind_telescope_let_free Σ).

Local Abbreviation spec Γ t u A := (cumulSpec0 typing Σ Γ Conv t u A).

(** Compatibility producer for the explicit sort-coherence obligation.
    The direct chain and type-agreement proofs in [PCUICTypeJoin] do not
    normalize chain nodes. This producer still assumes normalization and
    must be replaced to close soundness without it. *)
Lemma sort_coherence_deep : PCUICTypeJoin.SortCoherence Σ.
Proof using wfΣ norm.
  intros Γ A s s' h h'.
  destruct (deep_type_normalization_in Γ A s h) as [n hn].
  destruct (deep_type_normalization_in Γ A s' h') as [n' hn'].
  apply normal_sort_eqb_spec. exact (deep_type_unique hn hn').2.
Qed.

(** ** Weak head normal forms of types *)

Lemma type_whnf {Γ X s} :
  typing Σ Γ X (tSort s) ->
  ∑ X', whred Σ Γ X X' × whnf Σ Γ X' × spec Γ X X' (tSort s).
Proof using norm.
  intro h. destruct (deep_type_normalization_in Γ X s h) as [nX d].
  unfold deep_type in d. depelim d. depelim d1.
  exists A'. exact (d1_1, (d1_2, c)).
Qed.

Lemma whnf_red_self {Γ X X'} : whnf Σ Γ X -> whred Σ Γ X X' -> X' = X.
Proof using wfΣ hTest.
  intros w r. unfold whred in r. depelim r; [reflexivity|].
  exfalso. exact (deep_whnf_nostep hTest w r1).
Qed.

Lemma whred_sorted {Γ X X' s} :
  typing Σ Γ X (tSort s) -> whred Σ Γ X X' -> whnf Σ Γ X' ->
  typing Σ Γ X' (tSort s) × spec Γ X X' (tSort s).
Proof using wfΣ norm hTest.
  intros h r w.
  destruct (normalize_type_with_certificate Γ X s h) as [X'' [[[r' w'] ht] c]].
  pose proof (e := deep_whnf_unique hTest r' w' r w). subst X''.
  exact (ht, c).
Qed.

(** One conversion step at a sort, read at the two weak head normal forms. *)
Lemma conv_agree_deep {Γ X Y s} :
  spec Γ X Y (tSort s) ->
  ∑ X' Y', whred Σ Γ X X' × whnf Σ Γ X' × whred Σ Γ Y Y' × whnf Σ Γ Y'
    × deep_type_ctor_agree Σ Γ Conv X' Y'.
Proof using wfΣ norm hInj gaps.
  intro hc.
  destruct (cumulSpec0_typing_of_boundary Σ wfΣ gaps _ _ _ _ _ hc) as [hX hY].
  destruct (type_whnf hX) as [X' [rX [wX cX]]].
  destruct (type_whnf hY) as [Y' [rY [wY cY]]].
  pose proof (hX' := (cumulSpec0_typing_of_boundary Σ wfΣ gaps _ _ _ _ _ cX).2).
  pose proof (hY' := (cumulSpec0_typing_of_boundary Σ wfΣ gaps _ _ _ _ _ cY).2).
  pose proof (cl := wf_local_closed_context (typing_wf_local hX)).
  pose proof (c := cumul_Trans typing Σ Γ Conv X' X Y' (tSort s) cl
                     (cumul_Sym typing Σ Γ Conv _ _ _ cX)
                     (cumul_Trans typing Σ Γ Conv X Y Y' (tSort s) cl hc cY)).
  exists X', Y'. exact (rX, (wX, (rY, (wY, hInj Γ Conv X' Y' s s s wX wY hX' hY' c)))).
Qed.

(** ** Propagating an invariant along a chain *)

Lemma chain_propagate_deep {Γ} (I : term -> Type)
  (hI : forall X Y, deep_type_ctor_agree Σ Γ Conv X Y -> I X -> I Y)
  {X T} (ch : Chain Σ Γ X T) :
  forall X', whred Σ Γ X X' -> whnf Σ Γ X' -> I X' ->
  ∑ T', whred Σ Γ T T' × whnf Σ Γ T' × I T'.
Proof using wfΣ norm hTest hInj gaps.
  induction ch as [X|X Z T st ch IH]; intros X' rX wX iX.
  - exists X'. exact (rX, (wX, iX)).
  - destruct st as [ss hc].
    destruct (conv_agree_deep hc) as [X'' [Z' [rX'' [wX'' [rZ [wZ ag]]]]]].
    pose proof (e := deep_whnf_unique hTest rX'' wX'' rX wX). subst X''.
    exact (IH Z' rZ wZ (hI X' Z' ag iX)).
Qed.

(** ** Sorts *)

Theorem chain_sort_compare_deep : PCUICTypeJoin.chain_sort_compare Σ.
Proof using wfΣ norm hTest hInj gaps.
  intros Γ a b ch.
  set (I := fun X => ∑ sx, (X = tSort sx) × compare_sort Σ Conv a sx).
  assert (hI : forall X Y, deep_type_ctor_agree Σ Γ Conv X Y -> I X -> I Y).
  { intros X Y ag [sx [eX cs]].
    destruct ag as [s1 s2 w1 w2 cs2|na na' A A' B B' sA sB _ _ _|i u u' args args' sI md id _ _ _ _ _|A B sN hne _ _].
    - noconf eX. exists s2. split; [reflexivity|]. etransitivity; [exact cs|exact cs2].
    - discriminate eX.
    - exfalso. destruct args using rev_ind; [discriminate eX|].
      rw mkApps_app in eX. discriminate eX.
    - exfalso. subst A. exact (deep_whne_not_sort _ _ _ hne). }
  assert (ra : compare_sort Σ Conv a a) by reflexivity.
  destruct (chain_propagate_deep I hI ch (tSort a) (dn_red_refl Σ Γ _)
              (dn_whnf_sort Σ Γ a) (a; (eq_refl, ra)))
    as [T' [rT [wT [sx [eT cs]]]]].
  subst T'.
  pose proof (e := whnf_red_self (dn_whnf_sort Σ Γ b) rT). noconf e. exact cs.
Qed.

(** ** Products *)

Lemma prod_chain_agree_deep {Γ na0 A0 D0 A B} :
  deep_type_ctor_agree Σ Γ Conv A B ->
  PCUICInjectivity.prod_chain_inv (Σ := Σ) Γ na0 A0 D0 A ->
  PCUICInjectivity.prod_chain_inv (Σ := Σ) Γ na0 A0 D0 B.
Proof using wfΣ gaps.
  intros ag [nx [Ax [Bx [eA [chA [move chB]]]]]].
  destruct ag as [s1 s2 _ _ _|n1 n2 a1 a2 b1 b2 sd sc ea hd hcod|i u u' args args' sI md id _ _ _ _ _|A B sN hne _ _].
  - discriminate eA.
  - noconf eA.
    (* the agreement's components come sorted, so their typings are read off
       the relation itself rather than from endpoint typing *)
    pose proof (ha2 := sconv_right hd).
    pose proof (wfΓ := typing_wf_local ha2).
    pose proof (wfx := typing_wf_local (sconv_left hcod)).
    exists n2, a2, b2. split; [reflexivity|]. split.
    + eapply chain_cons; [|exact chA]. exists sd.
      apply cumul_Sym. exact (sconv_conv hd).
    + split.
      * intros pb t u U h.
        exact (move pb t u U
                 (context_cumulativity_cumulSpec0
                    (PCUICInjectivity.cumul_ctx_vass wfΓ ea (sconv_conv hd) ha2)
                    wfx h)).
      * eapply chain_snoc; [exact chB|]. exists sc.
        exact (move _ _ _ _ (sconv_conv hcod)).
  - exfalso. destruct args using rev_ind; [discriminate eA|].
    rw mkApps_app in eA. discriminate eA.
  - exfalso. subst A. exact (deep_whne_not_product _ _ _ _ _ hne).
Qed.

Theorem chain_tProd_inj_deep : chain_tProd_inj Σ.
Proof using wfΣ norm hInj gaps.
  exact (PCUICTypeJoin.chain_tProd_inj_of_sort_coherence gaps sort_coherence_deep
    (PCUICInjectivity.type_ctor_inj_of_deep hInj)).
Qed.

(** A sort or an applied inductive does not chain-convert to a product. *)
Theorem chain_rigid_not_tProd_deep : chain_rigid_not_tProd Σ.
Proof using wfΣ norm hTest hInj gaps.
  intros Γ C na A B hrig ch.
  set (I := fun X : term => (∑ ps, X = tSort ps) + (∑ i u l, X = mkApps (tInd i u) l)).
  assert (hI : forall X Y, deep_type_ctor_agree Σ Γ Conv X Y -> I X -> I Y).
  { intros X Y ag iX.
    destruct ag as [s1 s2 _ _ _|n1 n2 a1 a2 b1 b2 sd sc _ _ _|i u u' args args' sI md id _ _ _ _ _|X' Y' sN hne _ _].
    - left. exists s2. reflexivity.
    - exfalso. destruct iX as [[ps e]|[i [u [l e]]]]; [discriminate e|].
      destruct l using rev_ind; [discriminate e|]. rw mkApps_app in e. discriminate e.
    - right. exists i, u', args'. reflexivity.
    - exfalso. destruct iX as [[ps e]|[i [u [l e]]]]; subst X'.
      + exact (deep_whne_not_sort _ _ _ hne).
      + pose proof (deep_whne_not_whnf_former hne) as e.
        rw head_mkApps in e. discriminate e. }
  assert (wC : whnf Σ Γ C).
  { destruct hrig as [[ps ->]|[i [u [l ->]]]]; [apply dn_whnf_sort|apply dn_whnf_ind]. }
  destruct (chain_propagate_deep I hI ch C (dn_red_refl Σ Γ _) wC hrig)
    as [T' [rT [wT iT]]].
  pose proof (e := whnf_red_self (dn_whnf_prod Σ Γ na A B) rT). subst T'.
  destruct iT as [[ps e]|[i [u [l e]]]]; [discriminate e|].
  destruct l using rev_ind; [discriminate e|]. rw mkApps_app in e. discriminate e.
Qed.

Definition telescope_chain_app_deep : telescope_chain_app Σ :=
  telescope_chain_app_of (wfΣ := wfΣ) gaps chain_rigid_not_tProd_deep chain_tProd_inj_deep.

(** ** Applied inductives *)

Theorem ind_type_inj_deep : PCUICTypeJoin.ind_type_inj Σ.
Proof using hInj.
  intros Γ i u u' args args' s s' S hs hs' hconv.
  pose proof (ag := hInj Γ Conv _ _ s s' S (dn_whnf_ind Σ Γ _ _ _)
                      (dn_whnf_ind Σ Γ _ _ _) hs hs' hconv).
  remember (mkApps (tInd i u) args) as X eqn:eX.
  remember (mkApps (tInd i u') args') as Y eqn:eY.
  destruct ag as [s1 s2 _ _ _|n1 n2 a1 a2 b1 b2 sd sc _ _ _|i0 u0 u0' args0 args0' sA md id decli _ _ hcmp sp|X' Y' sN hne _ _].
  - exfalso. destruct args using rev_ind; [discriminate eX|].
    rw mkApps_app in eX. discriminate eX.
  - exfalso. destruct args using rev_ind; [discriminate eX|].
    rw mkApps_app in eX. discriminate eX.
  - destruct (mkApps_nApp_inj (tInd i u) (tInd i0 u0) args args0 eq_refl (eq_sym eX)) as [ei ea].
    noconf ei. subst args0.
    destruct (mkApps_nApp_inj (tInd i u') (tInd i u0') args' args0' eq_refl (eq_sym eY)) as [ei' ea'].
    noconf ei'. subst args0'.
    exists md, id, sA. exact (decli, (hcmp, sp)).
  - exfalso. subst X'. pose proof (deep_whne_not_whnf_former hne) as e.
    rw head_mkApps in e. discriminate e.
Qed.

(** A telescope over a sort, walked by zeta steps: it chain-converts to a
    product when it has an assumption, and to its sort otherwise. *)
Lemma telescope_sort_chain {Γ} (n : nat) :
  forall Δ ps s, #|Δ| <= n ->
  typing Σ Γ (it_mkProd_or_LetIn Δ (tSort ps)) (tSort s) ->
  ((context_assumptions Δ = 0) -> Chain Σ Γ (it_mkProd_or_LetIn Δ (tSort ps)) (tSort ps))
  × ((context_assumptions Δ <> 0) ->
     ∑ nb Ab Bb, Chain Σ Γ (it_mkProd_or_LetIn Δ (tSort ps)) (tProd nb Ab Bb)).
Proof using wfΣ gaps.
  pose proof (hLet := letin_sort_inv_of (wfΣ := wfΣ)).
  induction n as [|n IH]; intros Δ ps s hn hX.
  - destruct Δ as [|d Δ']; [|cbn in hn; lia].
    split; [intros _; apply chain_nil|cbn; intro h; lia].
  - destruct Δ as [|d Δ' _] using rev_ind.
    + split; [intros _; apply chain_nil|cbn; intro h; lia].
    + rw it_mkProd_or_LetIn_app in hX |- *.
      rw length_app in hn. cbn in hn.
      rw context_assumptions_app.
      destruct d as [dna [db|] dty]; cbn in hX |- *.
      2:{ split; [intro h; cbn in h; lia|intros _].
          exists dna, dty, (it_mkProd_or_LetIn Δ' (tSort ps)). apply chain_nil. }
      pose proof (hj := inversion_LetIn_decl hX).
      destruct (hLet Γ dna db dty (it_mkProd_or_LetIn Δ' (tSort ps)) s hX) as [sB hB].
      assert (wfext : wf_local Σ (Γ ,, vdef dna db dty)) by exact (typing_wf_local hB).
      assert (hwfsB : wf_sort Σ sB) by (eapply typing_wf_sort; [exact wfΣ|exact hB]).
      assert (hsB : typing Σ (Γ ,, vdef dna db dty) (tSort sB) (tSort (Sort.super sB)))
        by (apply type_Sort; [exact wfext|exact hwfsB]).
      pose proof (hz := cumul_zeta typing Σ Γ Conv dna dty
                          (it_mkProd_or_LetIn Δ' (tSort ps)) db (tSort sB)
                          (Sort.super sB) hj hB hsB).
      cbn in hz.
      pose proof (hsub := (cumulSpec0_typing_of_boundary Σ wfΣ gaps _ _ _ _ _ hz).2).
      rw /subst1 subst_it_mkProd_or_LetIn in hz hsub. cbn in hz, hsub.
      destruct (IH (subst_context [db] 0 Δ') ps sB ltac:(len; lia) hsub) as [h0 h1].
      rw context_assumptions_subst_context in h0, h1. cbn.
      split.
      * intro e. eapply chain_cons; [exists sB; exact hz|]. apply h0. lia.
      * intro e. destruct (h1 ltac:(lia)) as (nb & Ab & Bb & ch).
        exists nb, Ab, Bb. eapply chain_cons; [exists sB; exact hz|exact ch].
Qed.

Lemma ind_app_sort_chain_deep {Γ ind u args mdecl idecl s} :
  declared_inductive Σ ind mdecl idecl ->
  typing Σ Γ (mkApps (tInd ind u) args) (tSort s) ->
  Chain Σ Γ (tSort (idecl.(ind_sort)@[u])) (tSort s).
Proof using wfΣ norm hTest hInj gaps.
  intros decli hs.
  pose proof (hiat := typing_ind_app_type hs ind u args eq_refl).
  destruct (ind_app_arity_spine_chain_from_telescope (wfΣ := wfΣ) telescope_chain_app_deep
              Γ ind u args (tSort s) mdecl idecl decli hiat) as (T' & sp & ch).
  pose proof (harity := ind_type_arity (wfΣ := wfΣ) (u := u) decli).
  pose proof sp as sp'. rw harity in sp'.
  destruct (arity_spine_sort (Σ := Σ) _ sp') as [Δ' eT']. subst T'.
  destruct (ind_app_type_args (wfΣ := wfΣ) decli hiat) as [cu _].
  pose proof (hX := type_arity_spine (wfΣ := wfΣ)
                      (type_Ind Σ Γ ind u mdecl idecl (typing_wf_local hs) decli cu) sp).
  destruct (validity_mod (validity_global_of (wfΣ := wfΣ)) hX) as (_ & sT & hT & _).
  cbn in hT.
  destruct (telescope_sort_chain #|Δ'| Δ' _ sT (le_n _) hT) as [h0 h1].
  destruct (Nat.eq_dec (context_assumptions Δ') 0) as [e0|ne].
  - exact (chain_trans (PCUICRelevanceUnique.chain_sym (h0 e0)) ch).
  - exfalso. destruct (h1 ne) as (nb & Ab & Bb & chP).
    exact (chain_rigid_not_tProd_deep Γ (tSort s) nb Ab Bb (rigid_concl_sort s)
             (PCUICRelevanceUnique.chain_sym (chain_trans (PCUICRelevanceUnique.chain_sym chP) ch))).
Qed.

Lemma ind_chain_collapse_gen {Γ ind mdecl idecl}
  (decli : declared_inductive Σ ind mdecl idecl) {X Y} (ch : Chain Σ Γ X Y) :
  forall sX u args,
    typing Σ Γ X (tSort sX) ->
    whred Σ Γ X (mkApps (tInd ind u) args) ->
    ∑ S, spec Γ X Y (tSort S).
Proof using wfΣ norm hTest hInj gaps.
  induction ch as [X|X Z Y [S1 st] ch IH]; intros sX u args hX rX.
  - exists sX. exact (cumul_Refl typing Σ Γ Conv X (tSort sX) hX).
  - destruct (cumulSpec0_typing_of_boundary Σ wfΣ gaps Γ Conv X Z (tSort S1) st) as [_ hZ1].
    destruct (conv_agree_deep st) as (X' & Z' & rX' & wX' & rZ & wZ & ag).
    pose proof (e := deep_whnf_unique hTest rX' wX' rX (dn_whnf_ind Σ Γ ind u args)).
    subst X'.
    assert (eZ : ∑ u' args', Z' = mkApps (tInd ind u') args').
    { remember (mkApps (tInd ind u) args) as W eqn:eW.
      destruct ag as [s1 s2 _ _ _|n1 n2 a1 a2 b1 b2 sd sc _ _ _|i0 u0 u0' args0 args0' sA md id _ _ _ _ _|X' Y' sN hne _ _].
      - exfalso. destruct args using rev_ind; [discriminate eW|].
        rw mkApps_app in eW. discriminate eW.
      - exfalso. destruct args using rev_ind; [discriminate eW|].
        rw mkApps_app in eW. discriminate eW.
      - destruct (mkApps_nApp_inj (tInd ind u) (tInd i0 u0) args args0 eq_refl (eq_sym eW)) as [ei _].
        noconf ei. exists u0', args0'. reflexivity.
      - exfalso. subst X'. pose proof (deep_whne_not_whnf_former hne) as e.
        rw head_mkApps in e. discriminate e. }
    destruct eZ as (u' & args' & ->).
    destruct (IH S1 u' args' hZ1 rZ) as [S2 hZY].
    destruct (cumulSpec0_typing_of_boundary Σ wfΣ gaps Γ Conv Z Y (tSort S2) hZY) as [hZ2 _].
    pose proof (hZ'1 := (whred_sorted hZ1 rZ wZ).1).
    pose proof (hZ'2 := (whred_sorted hZ2 rZ wZ).1).
    pose proof (cs := chain_sort_compare_deep Γ S1 S2
                        (chain_trans (PCUICRelevanceUnique.chain_sym (ind_app_sort_chain_deep decli hZ'1))
                                     (ind_app_sort_chain_deep decli hZ'2))).
    assert (hS2 : typing Σ Γ (tSort S2) (tSort (Sort.super S2)))
      by exact (type_Sort Σ Γ S2 (typing_wf_local hX) (typing_wf_sort wfΣ hZ'2)).
    pose proof (st2 := cumul_Cumul typing Σ Γ Conv X Z (tSort S1) (tSort S2)
                         (Sort.super S2) st hS2
                         (cumul_Sort typing Σ Γ Conv S1 S2
                            (typing_wf_local hX) (typing_wf_sort wfΣ hZ'1)
                            (typing_wf_sort wfΣ hZ'2) cs)).
    exists S2.
    exact (cumul_Trans typing Σ Γ Conv X Z Y (tSort S2)
             (wf_local_closed_context (typing_wf_local hX)) st2 hZY).
Qed.

Theorem ind_chain_collapse_deep : PCUICTypeJoin.ind_chain_collapse_stmt Σ.
Proof using wfΣ norm hTest hInj gaps.
  intros Γ ind mdecl idecl u args Y s decli h ch.
  exact (ind_chain_collapse_gen decli ch s u args h (dn_red_refl Σ Γ _)).
Qed.

(** ** Uniqueness of types *)

Theorem typing_join_deep : PCUICTypeJoin.type_join Σ.
Proof using wfΣ norm hInj gaps htel.
  pose proof (hP1 := PCUICInjectivity.type_ctor_inj_of_deep hInj).
  exact (PCUICTypeJoin.typing_join gaps htel
    (PCUICTypeJoin.chain_sort_compare_of_sort_coherence gaps sort_coherence_deep hP1)
    (PCUICTypeJoin.chain_tProd_inj_of_sort_coherence gaps sort_coherence_deep hP1)
    (PCUICTypeJoin.ind_chain_collapse_of_sort_coherence gaps sort_coherence_deep)
    (PCUICTypeJoin.ind_type_inj_of_property_one hP1)).
Qed.

Theorem deep_type_agree : DeepTypeAgree Σ.
Proof using wfΣ norm hInj gaps htel.
  exact (PCUICTypeJoin.type_agreement_of_sort_coherence gaps sort_coherence_deep
    (PCUICInjectivity.type_ctor_inj_of_deep hInj) htel).
Qed.

(** Proofs: a type convertible to a proposition lives only in [sProp]. *)
Theorem deep_proof_agree : DeepProofAgree Σ.
Proof using wfΣ norm hTest hInj gaps htel.
  intros Γ A B S c hA s' hB.
  destruct (deep_type_agree Γ A B _ _ _ hA hB c) as [S' cs].
  pose proof (e := chain_sort_compare_deep Γ _ _
                     (chain_cons (S'; cs) (chain_nil Σ Γ _))).
  destruct s'; cbn in e |- *; try reflexivity; exfalso; exact e.
Qed.

(** ** The irrelevant iota residue of head-step soundness *)

Theorem iota_irrel_indices_case_deep :
  PCUICAlgoConvReduction.iota_irrel_indices_case Σ.
Proof using wfΣ norm hTest hInj gaps htel.
  intros Γ ci mdecl idecl cdecl p br c ind1 ind2 ps s predctx ptm cbty
    hd hside hret hc1 hc2 hirr hconv.
  pose proof (wfΓ := typing_wf_local hc1).
  (* the two scrutinee types *)
  destruct (deep_type_agree Γ c c _ _ _ hc2 hc1 (cumul_Refl typing Σ Γ Conv c _ hc2))
    as [S21 c21].
  split.
  - destruct hirr as [s1 [hI1 r1]].
    destruct s1; cbn in r1; try discriminate r1.
    destruct (validity_mod (validity_global_of (wfΣ := wfΣ)) hc2) as (_ & s2 & hI2 & _).
    cbn in hI2.
    pose proof (hp := deep_proof_agree Γ _ _ S21 (cumul_Sym typing Σ Γ Conv _ _ _ c21) hI1 s2 hI2).
    exists s2. split; [exact hI2|].
    destruct s2; cbn in hp |- *; try discriminate hp; reflexivity.
  - (* the two conclusion types of the match *)
    pose proof (ch := PCUICTypeJoin.case_type_join_of ind_type_inj_deep gaps htel
                        Γ ci p c mdecl idecl ind2 ind1 ps hd hside hret hc2 hc1 (S21; c21)).
    destruct (PCUICChainProdInj.pred_spine_typed (c := c) wfΓ hd hside hc2 hret)
      as (_ & hT2 & _).
    destruct (PCUICTypeJoin.chain_collapse gaps htel chain_sort_compare_deep
                chain_tProd_inj_deep ind_chain_collapse_deep ind_type_inj_deep hT2 ch)
      as [S cT].
    pose proof (wext := typing_wf_local ((cumulSpec0_typing_of_boundary Σ wfΣ gaps _ _ _ _ _ hconv).1)).
    pose proof (cTw := PCUICWeakeningTyp.weakening_cumulSpec0_0 (Γ' := cbty.1) wext
                         (wf_local_closed_context wfΓ) cT).
    cbn in cTw.
    pose proof (hL1 := (cumulSpec0_typing_of_boundary Σ wfΣ gaps _ _ _ _ _ cTw).2).
    pose proof (ca := deep_conv_align gaps deep_type_agree hL1 hconv).
    exists S.
    exact (cumul_Trans typing Σ _ Conv _ _ _ (tSort S) (wf_local_closed_context wext) cTw ca).
Qed.

End DeepTypeJoin.
