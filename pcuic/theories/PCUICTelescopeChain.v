(* Distributed under the terms of the MIT license. *)
(** Reduce [telescope_chain_app] to product injectivity along chains,
   rigid-head no-confusion, and sorting under lets. [PCUICInjectivity]
   supplies the first two from constructor injectivity; this file proves the
   let case and assembles the telescope walk. Longer notes:
   [proof-commentary.md#pcuictelescopechain]. *)

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
     PCUICUnivSubst PCUICTyping PCUICGlobalEnv PCUICCumulativitySpec
     PCUICInduction PCUICSubslet PCUICSubstitution PCUICClosed
     PCUICOnFreeVars PCUICOnFreeVarsSpec PCUICClosedTyp PCUICSigmaCalculus
     PCUICValidity PCUICValidityCase PCUICValidityProj PCUICValidityFull
     PCUICIndSpine PCUICCumulTypingCore PCUICInstTyp PCUICInstDef
     PCUICWeakeningTyp PCUICContextConversionTyp PCUICSubstCongr.
From MetaRocq.PCUIC Require Import PCUICSortRelevance PCUICWfUniverses.

From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags) (Σ : global_env_ext).

(* ========================================================================== *)
(** * The three facts                                                         *)
(* ========================================================================== *)

Definition chain_rigid_not_tProd {cf} (Σ : global_env_ext) : Type :=
  forall Γ C na A B,
    rigid_concl C -> Chain Σ Γ C (tProd na A B) -> False.

(** The two relations are CHAINS and not single conversions, and they have to
    be: each step of the chain relates its domains at a sort of its own, and
    [cumul_Trans] composes only at a fixed index, which is the whole reason
    [Chain] exists.  What the consumer does with them is iterate, and both
    iterations are below. *)
Definition chain_tProd_inj {cf} (Σ : global_env_ext) : Type :=
  forall Γ na0 A0 D0 na A B s0 s,
    Σ ;;; Γ |- tProd na0 A0 D0 : tSort s0 ->
    Σ ;;; Γ |- tProd na A B : tSort s ->
    Chain Σ Γ (tProd na0 A0 D0) (tProd na A B) ->
    Chain Σ Γ A A0 × Chain Σ (Γ ,, vass na0 A0) D0 B.

Definition letin_sort_inv {cf} (Σ : global_env_ext) : Type :=
  forall Γ na b A D s,
    Σ ;;; Γ |- tLetIn na b A D : tSort s ->
    ∑ s', Σ ;;; Γ ,, vdef na b A |- D : tSort s'.

Section TelescopeChain.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** The converse of [letin_sort_inv], which the decorated chain needs: a
    [tLetIn] whose body is a type is a type, at the SAME sort. [type_LetIn]
    gives it at [tLetIn na b A (tSort s)], and that zeta-converts to
    [tSort s], so one [type_Cumul] finishes. No endpoint typing is used. *)
Lemma letin_sort_intro {Γ} {na : aname} {b A D s} :
  lift_typing typing Σ Γ (j_vdef na b A) ->
  Σ ;;; Γ ,, vdef na b A |- D : tSort s ->
  Σ ;;; Γ |- tLetIn na b A D : tSort s.
Proof using wfΣ.
  intros hj hD.
  pose proof (wfext := typing_wf_local hD).
  assert (hws : wf_sort Σ s) by (eapply typing_wf_sort; [exact wfΣ|exact hD]).
  assert (hsort : Σ ;;; Γ ,, vdef na b A |- tSort s : tSort (Sort.super s))
    by (apply type_Sort; [exact wfext|exact hws]).
  assert (hsup : Σ ;;; Γ ,, vdef na b A
                 |- tSort (Sort.super s) : tSort (Sort.super (Sort.super s)))
    by (apply type_Sort; [exact wfext|now apply wf_sort_super]).
  pose proof (hz := cumul_zeta typing Σ Γ Conv na A (tSort s) b
                      (tSort (Sort.super s)) (Sort.super (Sort.super s))
                      hj hsort hsup).
  cbn in hz.
  eapply type_Cumul; [eapply type_LetIn; [exact hj|exact hD]| |exact hz].
  apply type_Sort; [exact (typing_wf_local (unlift_TermTyp hj))|exact hws].
Qed.

(** The LEFT end of a chain is a type as soon as the right end is: either the
    chain is empty, or its first step is at a sort and
    [PCUICCumulTypingCore.cumulSpec0_typing_of_boundary] types both sides there. *)
Lemma chain_left_typed (gaps : CumulTypingStatement Σ) {Γ X Y s} :
  Σ ;;; Γ |- Y : tSort s ->
  Chain Σ Γ X Y ->
  ∑ s0, Σ ;;; Γ |- X : tSort s0.
Proof using wfΣ.
  intros hY ch. destruct ch as [X|X Y' Z [s1 st] ch].
  - now exists s.
  - exists s1. exact (fst (cumulSpec0_typing_of_boundary Σ wfΣ gaps Γ Conv X Y' (tSort s1) st)).
Qed.

(** Retyping along a chain: each step is a [Conv] conversion at a sort, and
    [cumulSpec0_typing_of_boundary] types its right-hand side there, which is the second
    premise [type_Cumul] wants. *)
Lemma chain_target_sortings_of (gaps : CumulTypingStatement Σ) {Γ X Y}
    (ch : Chain Σ Γ X Y) : chain_target_sortings ch.
Proof using wfΣ.
  induction ch as [X|X Y Z [s st] ch IH]; cbn.
  - exact tt.
  - split; [|exact IH].
    exact (snd (cumulSpec0_typing_of_boundary Σ wfΣ gaps Γ Conv X Y (tSort s) st)).
Qed.

Lemma type_chain (gaps : CumulTypingStatement Σ) {Γ t A B} :
  Σ ;;; Γ |- t : A -> Chain Σ Γ A B -> Σ ;;; Γ |- t : B.
Proof using wfΣ.
  intros ht ch.
  exact (type_chain_with_sortings ch (chain_target_sortings_of gaps ch) t ht).
Qed.

(** Substituting the last variable into a chain, step by step.  A sort is
    closed, so the index of each step is unchanged and the result is a chain
    again. *)
Lemma chain_subst0 {Γ} {na : aname} {A0 a X Y} :
  Σ ;;; Γ |- a : A0 -> wf_local Σ (Γ ,, vass na A0) ->
  Chain Σ (Γ ,, vass na A0) X Y ->
  Chain Σ Γ (X {0 := a}) (Y {0 := a}).
Proof using wfΣ.
  intros ha wfext ch. induction ch as [X|X X' Y [s1 st] ch ih].
  - apply chain_nil.
  - eapply chain_cons; [|exact ih]. exists s1.
    exact (substitution_cumulSpec0_0 (Γ' := [vass na A0])
             (subslet_ass_tip ha) wfext st).
Defined.

(** Substitution uses the same chain operation above and preserves its
    decoration without specification endpoint typing. *)
Lemma chain_target_sortings_subst0 {Γ na A0 a X Y}
    (ha : Σ ;;; Γ |- a : A0) (wfext : wf_local Σ (Γ ,, vass na A0))
    (ch : Chain Σ (Γ ,, vass na A0) X Y) :
  chain_target_sortings ch ->
  chain_target_sortings (chain_subst0 ha wfext ch).
Proof using wfΣ.
  induction ch as [X|X X' Y [s st] ch IH]; cbn.
  - intros _. exact tt.
  - intros [hX' hch]. split; [|exact (IH hch)].
    exact (substitution0 hX' ha).
Qed.

(** [rigid_concl] survives a substitution. *)
Lemma rigid_concl_subst {l k C} : rigid_concl C -> rigid_concl (subst l k C).
Proof using Type.
  intros [[ps ->]|[ind [u [args ->]]]].
  - exact (rigid_concl_sort ps).
  - rw subst_mkApps /=. exact (rigid_concl_ind ind u _).
Qed.

(* ========================================================================== *)
(** * The reduction                                                           *)
(* ========================================================================== *)

End TelescopeChain.

(* ========================================================================== *)
(** * [letin_sort_inv]                                                        *)
(*                                                                            *)
(*  A [tLetIn] typed at a sort has its body typed at a sort.  [type_LetIn]     *)
(*  types the body at SOME [A0], and the let is typed at [tLetIn na b A A0],   *)
(*  chain-related to the sort.  One [cumul_zeta] step turns that into a chain  *)
(*  from [A0 {0 := b}] in [Γ]; weakening moves it under the let; and in the   *)
(*  extended context [A0] is convertible to [lift0 1 (A0 {0 := b})], the let   *)
(*  variable being convertible to its own body by [cumul_rel].  That last     *)
(*  conversion is the substitution congruence of Typing/PCUICSubstCongr.v at  *)
(*  the identity against the substitution that expands the let, which         *)
(*  [usubst] admits.                                                          *)
(* ========================================================================== *)

Lemma letin_type_chain {cf} {Σ : global_env_ext} {Γ t T} (H : Σ ;;; Γ |- t : T) :
  forall na b A D, t = tLetIn na b A D ->
  ∑ A0, lift_typing typing Σ Γ (j_vdef na b A)
        × (Σ ;;; Γ ,, vdef na b A |- D : A0)
        × Chain Σ Γ (tLetIn na b A A0) T.
Proof.
  induction H; intros na0 b0 A1 D0 Eq; try discriminate.
  - noconf Eq. eexists. split; [eassumption|]. split; [eassumption|].
    apply chain_nil.
  - destruct (IHtyping1 na0 b0 A1 D0 Eq) as (A2 & hj & hD & ch).
    exists A2. split; [exact hj|]. split; [exact hD|].
    eapply chain_snoc; [exact ch|]. eexists. eassumption.
Qed.

Section LetInSort.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** Weakening a chain by one declaration. *)
Lemma chain_weaken1 {Γ d X Y} :
  wf_local Σ (Γ ,, d) -> Chain Σ Γ X Y ->
  Chain Σ (Γ ,, d) (lift0 1 X) (lift0 1 Y).
Proof using wfΣ.
  intros wf ch. induction ch as [X|X Y Z [S st] ch IH].
  - apply chain_nil.
  - eapply chain_cons; [|exact IH]. exists S.
    pose proof (h := weakening_cumulSpec0 (Γ := Γ) (Γ' := []) (Γ'' := [d]) wf
                       (wf_local_closed_context (All_local_env_tip wf).1) st).
    cbn in h. exact h.
Qed.

(** In the context extended by a let, a type is convertible to the same type
    with the let variable expanded. *)
Lemma let_unfold_conv {Γ na b A T s} :
  Σ ;;; Γ ,, vdef na b A |- T : tSort s ->
  @cumulSpec0 cf typing Σ (Γ ,, vdef na b A) Conv T (lift0 1 (T {0 := b}))
    (tSort s).
Proof using wfΣ.
  intro hT.
  pose proof (wfΓ' := typing_wf_local hT).
  destruct ((All_local_env_tip wfΓ').2) as (hbty & _). cbn in hbty.
  set (Γ' := Γ ,, vdef na b A) in *.
  (* the identity substitution, on the left *)
  assert (hid : Σ ;;; Γ' ⊢ ids : Γ').
  { split.
    - intros x decl hnth. rw subst_ids.
      exact (type_Rel Σ Γ' x decl wfΓ' hnth).
    - intros x decl hnth bb hbb. left. exists x, decl.
      split; [reflexivity|]. split; [exact hnth|]. rw hbb. cbn. split.
      + f_equal. sigma. reflexivity.
      + sigma. reflexivity. }
  (* the substitution that expands the let variable, on the right; [usubst]
     admits it by its second clause *)
  assert (hexp : Σ ;;; Γ' ⊢ (lift0 1 b ⋅ ↑) : Γ').
  { split.
    - intros [|x] decl hnth.
      + cbn in hnth. noconf hnth. cbn.
        replace ((lift0 1 A).[lift0 1 b ⋅ ↑]) with (lift0 1 A)
          by (sigma; reflexivity).
        exact (weakening Σ Γ [vdef na b A] b A wfΣ wfΓ' hbty).
      + cbn.
        replace ((lift0 (S (S x)) (decl_type decl)).[lift0 1 b ⋅ ↑])
          with (lift0 (S (S x)) (decl_type decl)) by (sigma; reflexivity).
        exact (type_Rel Σ Γ' (S x) decl wfΓ' hnth).
    - intros [|x] decl hnth bb hbb.
      + right. cbn in hnth. noconf hnth. cbn in hbb. noconf hbb. cbn.
        sigma. reflexivity.
      + left. exists (S x), decl. split; [reflexivity|].
        split; [exact hnth|]. rw hbb. cbn. split.
        * f_equal. sigma. reflexivity.
        * sigma. reflexivity. }
  (* pointwise, the two agree: the let variable by [cumul_rel], every other
     variable by reflexivity *)
  assert (hcs : conv_subst (Σ := Σ) Γ' Γ' ids (lift0 1 b ⋅ ↑) Γ' Γ').
  { constructor; try exact wfΓ'; try exact hid; try exact hexp;
      try exact (cumul_ctx_pb_refl wfΓ').
    intros [|x] decl hnth.
    - cbn in hnth. noconf hnth. cbn. rw subst_ids.
      exact (cumul_rel typing Σ Γ' Conv 0 b (vdef na b A) wfΓ' eq_refl eq_refl).
    - cbn. rw subst_ids. apply cumul_Refl.
      exact (type_Rel Σ Γ' (S x) decl wfΓ' hnth). }
  pose proof (h := typing_subst_congr (wfΣ := wfΣ) hT Γ' Γ' Γ' ids _ hcs).
  rw !subst_ids in h. cbn in h.
  replace (lift0 1 (T {0 := b})) with (T.[lift0 1 b ⋅ ↑]); [exact h|].
  rw /subst1 subst0_inst. sigma.
  apply inst_ext. intros [|n]; cbn; [reflexivity|].
  rw /subst_compose /=. sigma. reflexivity.
Qed.

Theorem letin_sort_inv_of (gaps : CumulTypingStatement Σ) : letin_sort_inv Σ.
Proof using wfΣ.
  intros Γ na b A D s h.
  destruct (letin_type_chain h na b A D eq_refl) as (A0 & hj & hD & ch).
  destruct (validity_mod (validity_global_of (wfΣ := wfΣ)) hD)
    as (_ & s0 & hA0 & _). cbn in hA0.
  pose proof (wfΓ' := typing_wf_local hA0).
  pose proof (wfs0 := typing_wf_sort wfΣ hA0).
  (* the let's type contracts to [A0 {0 := b}], so that is chain-related to
     the sort in [Γ] *)
  pose proof (hz := cumul_zeta typing Σ Γ Conv na A A0 b (tSort s0)
                      (Sort.super s0) hj hA0 (type_Sort Σ _ _ wfΓ' wfs0)).
  pose proof (ch1 := chain_cons
                (existT _ s0 (cumul_Sym typing Σ Γ Conv _ _ _ hz)
                   : cstep Σ Γ (A0 {0 := b}) (tLetIn na b A A0)) ch).
  (* under the let, and back to [A0] itself by expanding the let variable *)
  pose proof (ch2 := chain_weaken1 wfΓ' ch1). cbn in ch2.
  pose proof (ch3 := chain_cons (existT _ s0 (let_unfold_conv hA0)
                                   : cstep Σ _ _ _) ch2).
  exists s. exact (type_chain gaps hD ch3).
Qed.

End LetInSort.

Section TelescopeChainApp.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** The telescope is peeled at its OUTERMOST binder, which is the LAST entry of
    [Δ], so the induction is [ctx_length_rev_ind], exactly as in
    [PCUICValidityCase.arity_spine_it_mkProd_or_LetIn_sort].  Only ONE binder
    is peeled per argument, so the assumption case does not recurse; the
    definition case does, because a [tLetIn] consumes no argument. *)
Theorem telescope_chain_app_of
  (gaps : CumulTypingStatement Σ)
  (hRigid : @chain_rigid_not_tProd cf Σ)
  (hInj : @chain_tProd_inj cf Σ) :
  telescope_chain_app Σ.
Proof using wfΣ.
  pose proof (hLet := letin_sort_inv_of (wfΣ := wfΣ) gaps).
  unfold telescope_chain_app.
  intros Γ Δ C na A B s a rc ch hprod ha.
  revert C rc ch.
  induction Δ using PCUICInduction.ctx_length_rev_ind; intros C rc ch.
  - (* the telescope is the codomain itself, so the second disjunct is
       impossible, and a rigid codomain does not chain-convert to a product *)
    cbn in ch. exfalso.
    destruct rc as [rc|hass].
    2:{ cbn in hass. exact (hass eq_refl). }
    exact (hRigid Γ C na A B rc ch).
  - rename Γ0 into Δ0. rename X into IH.
    rw it_mkProd_or_LetIn_app /= /mkProd_or_LetIn /= in ch |- *.
    (* the telescope is a type: the chain's first step is at a sort *)
    destruct (chain_left_typed gaps hprod ch) as [s0 hX0].
    destruct d as [na0 [b0|] A0]; cbn in hX0, ch |- *.
    + (* a DEFINITION.  The binder's own judgement is invertible; the body's
         sort is [letin_sort_inv], and with the two of them [cumul_zeta] read
         backwards moves the chain to the zeta-reduct, which is a telescope
         again over a codomain that is still rigid. *)
      pose proof (hj := inversion_LetIn_decl hX0).
      destruct (hLet Γ na0 b0 A0 (it_mkProd_or_LetIn Δ0 C) s0 hX0) as [sB hB].
      assert (wfext : wf_local Σ (Γ ,, vdef na0 b0 A0))
        by exact (typing_wf_local hB).
      assert (hwfsB : wf_sort Σ sB)
        by (eapply typing_wf_sort; [exact wfΣ|exact hB]).
      assert (hsB : Σ ;;; Γ ,, vdef na0 b0 A0 |- tSort sB : tSort (Sort.super sB))
        by (apply type_Sort; [exact wfext|exact hwfsB]).
      pose proof (hz := cumul_zeta typing Σ Γ Conv na0 A0
                          (it_mkProd_or_LetIn Δ0 C) b0 (tSort sB)
                          (Sort.super sB) hj hB hsB).
      cbn in hz.
      pose proof (hz' := cumul_Sym typing Σ Γ Conv _ _ (tSort sB) hz).
      pose proof (ch' := chain_cons
                           (X := (it_mkProd_or_LetIn Δ0 C) {0 := b0})
                           (sB; hz') ch).
      rw /subst1 subst_it_mkProd_or_LetIn in ch'.
      assert (rc' : rigid_concl (subst [b0] (#|Δ0| + 0) C)
                    + (context_assumptions (subst_context [b0] 0 Δ0) <> 0)).
      { destruct rc as [rcc|hass];
          [left; exact (rigid_concl_subst rcc)|right].
        rw context_assumptions_subst_context.
        rw context_assumptions_app in hass. cbn in hass. lia. }
      destruct (IH (subst_context [b0] 0 Δ0)
                  ltac:(now rw subst_context_length) _
                  rc' ch') as [T1 [sp1 ch1]].
      exists T1. split; [|exact ch1].
      eapply arity_spine_def; [exact hj|exact hB|].
      rw /subst1 subst_it_mkProd_or_LetIn. exact sp1.
    + (* an ASSUMPTION.  This is where the argument is consumed, and the only
         place the injectivity is used: the argument is typed at the domain the
         PRODUCT [type_App] used, and the spine needs it at the domain the
         TELESCOPE presents, so the two domains have to be related; and the
         output chain is the codomain relation with the argument substituted
         into it. *)
      destruct (hInj Γ na0 A0 (it_mkProd_or_LetIn Δ0 C) na A B s0 s
                  hX0 hprod ch) as [chdom chcod].
      assert (haA0 : Σ ;;; Γ |- a : A0) by exact (type_chain gaps ha chdom).
      destruct (inversion_Prod_codom hX0) as [s2' hD0].
      assert (wfext : wf_local Σ (Γ ,, vass na0 A0))
        by exact (typing_wf_local hD0).
      exists ((it_mkProd_or_LetIn Δ0 C) {0 := a}). split.
      * eapply arity_spine_ass; [exact hX0|exact haA0|constructor].
      * exact (chain_subst0 haA0 wfext chcod).
Qed.

(* ========================================================================== *)
(** * What falls out                                                          *)
(*                                                                            *)
(*  The chain of reductions the development already has, composed, so that the *)
(*  price of validity's residue is visible in ONE type.                        *)
(* ========================================================================== *)

(** Recover the typed parameter substitution used by projection validity,
    record eta and constructor-spine inversion. *)
Theorem ind_params_of_conversion_facts
  (gaps : CumulTypingStatement Σ)
  (hRigid : @chain_rigid_not_tProd cf Σ)
  (hInj : @chain_tProd_inj cf Σ) :
  @IndParamsStatement cf Σ.
Proof using wfΣ.
  refine (ind_params_subslet (validity_global_of (wfΣ := wfΣ)) _).
  exact (ind_app_arity_spine_from_telescope
           (telescope_chain_app_of gaps hRigid hInj)).
Qed.

End TelescopeChainApp.

