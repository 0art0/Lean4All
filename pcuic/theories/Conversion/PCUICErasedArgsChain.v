(* Distributed under the terms of the MIT license. *)
(** * The entry relation from a conversion of arguments (TO_REVIEW note 152)

    Under instances that agree on every sort, a conversion of the arguments
    of two nodes along the declared telescope gives the entry relation of
    [PCUICErasedEntryChain].  No movability hypothesis and no assumption. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICEquality PCUICCumulativitySpec
  PCUICGlobalEnv PCUICOnFreeVars PCUICWfUniverses PCUICClosedTyp PCUICLiftSubst PCUICUnivSubst
  PCUICConversionBoundary PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingUnique PCUICConversionChain PCUICLiftTower.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalSound PCUICIndMovable PCUICErasedEntryChain.
From MetaRocq.PCUIC Require PCUICAlphaAdmissible.
From MetaRocq.PCUIC Require Import PCUICSubstitution PCUICSubslet PCUICTelescopeWf PCUICContextSubst PCUICCtxInst.
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Section ErasedArgsChain.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ).

Local Notation conv Γ t u A := (convSpec0 typing Σ Γ t u A).

Section Instances.
Context (u u' : Instance.t)
  (heq : forall l : sort, eq_sort Σ (subst_instance_sort u l) (subst_instance_sort u' l))
  (hwf : forall l : sort, wf_sort Σ (subst_instance_sort u l) -> wf_sort Σ (subst_instance_sort u' l)).

(** Two instances of one tower of lifts convert as soon as the cores do. *)
Lemma tower_inst_conv X : forall Γ s s' k S,
  (forall S0, Σ ;;; Γ |- subst s k (up_core X)@[u] : tSort S0 ->
     conv Γ (subst s k (up_core X)@[u]) (subst s' k (up_core X)@[u']) (tSort S0)) ->
  Σ ;;; Γ |- subst s k X@[u] : tSort S ->
  conv Γ (subst s k X@[u]) (subst s' k X@[u']) (tSort S).
Proof.
  induction X; intros Γ0 σ σ' k0 S0 hb hX; try exact (hb S0 hX).
  cbn in hX, hb |- *.
  destruct (inversion_tUp hX) as [hA [w l]].
  pose proof (IHX _ _ _ _ _ hb hA) as c.
  refine (conversion_retype wfΣ _ hX).
  eapply conv_Up.
  - exact (typing_wf_sort wfΣ hA).
  - exact w.
  - apply hwf. exact (typing_wf_sort wfΣ hA).
  - apply hwf. exact w.
  - apply heq.
  - apply heq.
  - exact l.
  - etransitivity; [apply eq_leq_sort; symmetry; apply heq|].
    etransitivity; [exact l|]. apply eq_leq_sort. apply heq.
  - exact c.
Qed.

Lemma subst_rel_conv {Γ s s'} :
  All2 (fun a a' => forall T, Σ ;;; Γ |- a : T -> conv Γ a a' T) s s' ->
  forall j T, Σ ;;; Γ |- subst0 s (tRel j) : T ->
  conv Γ (subst0 s (tRel j)) (subst0 s' (tRel j)) T.
Proof.
  intros hs j T. cbn. rewrite Nat.sub_0_r.
  destruct (nth_error s j) as [t|] eqn:e.
  - destruct (All2_nth_error_Some _ _ hs e) as [t' [e' p]]. rewrite e'.
    rewrite !lift0_id. apply p.
  - assert (e' : nth_error s' j = None).
    { apply nth_error_None. rewrite -(All2_length hs). apply nth_error_None. exact e. }
    rewrite e' (All2_length hs). intro h. exact (conv_Refl typing Σ Γ _ _ h).
Qed.

Lemma entry_chain_of_conv {Γ s s' ty a a'} :
  All2 (fun a a' => forall T, Σ ;;; Γ |- a : T -> conv Γ a a' T) s s' ->
  conv Γ a a' (subst0 s ty@[u]) ->
  entry_chain Σ Γ u u' s s' ty a a'.
Proof.
  intros hs ce. unfold entry_chain.
  assert (hconv : forall T, Σ ;;; Γ |- a : T -> conv Γ a a' T)
    by (intros T hT; exact (conversion_retype wfΣ ce hT)).
  destruct (up_core ty) as [] eqn:E; try exact hconv.
  - intros S hS. eapply chain_cons; [exists S; exact (hconv _ hS)|apply chain_nil].
  - match goal with |- context [up_core ?D] => destruct (up_core D) as [] eqn:ED end; try exact hconv.
    match goal with |- context [up_core ?C] => destruct (up_core C) as [] eqn:EC end; try exact hconv.
    intros x S hS.
    destruct (inversion_App_parts hS) as [hb [hC [hf hx]]].
    eapply chain_cons; [|apply chain_nil]. exists S.
    refine (conversion_retype wfΣ _ hS).
    eapply conv_App.
    + reflexivity.
    + apply heq.
    + apply hwf. exact (typing_wf_sort wfΣ (unlift_TypUniv hb)).
    + apply heq.
    + apply hwf. exact (typing_wf_sort wfΣ hC).
    + exact hb.
    + apply tower_inst_conv; [|exact (unlift_TypUniv hb)].
      rewrite ED. intros S0 h0. exact (subst_rel_conv hs _ _ h0).
    + apply tower_inst_conv; [|exact hC].
      rewrite EC. cbn. intros S0 h0.
      refine (conversion_retype wfΣ _ h0).
      eapply conv_Sort.
      * exact (typing_wf_local h0).
      * exact (sort_typing_wf_sort _ _ _ h0).
      * apply hwf. exact (sort_typing_wf_sort _ _ _ h0).
      * apply heq.
    + exact (hconv _ hf).
    + exact (conv_Refl typing Σ Γ _ _ hx).
Qed.

Lemma args_chain_of_conv {Γ} tel : forall s s' args args',
  All (fun d => decl_body d = None) tel ->
  All2 (fun a a' => forall T, Σ ;;; Γ |- a : T -> conv Γ a a' T) s s' ->
  conv_ctx_inst (fun Δ t w T => conv Δ t w T) Γ args args'
    (subst_telescope s 0 (subst_instance u tel)) ->
  args_chain Σ Γ u u' s s' tel args args'.
Proof.
  induction tel as [|d tel ih]; intros s s' args args' hl hs hc.
  - cbn in hc. depelim hc. constructor.
  - depelim hl.
    destruct d as [na [b|] ty sd]; [discriminate|].
    rewrite PCUICUnivSubst.subst_instance_cons subst_telescope_cons in hc. cbn in hc.
    depelim hc.
    rewrite -(subst_app_telescope [_] s 0) in hc.
    match goal with c : convSpec0 _ _ _ _ _ _ |- _ => rename c into ce end.
    constructor.
    + cbn [decl_type]. exact (entry_chain_of_conv hs ce).
    + apply ih; [assumption| |exact hc].
      constructor; [|exact hs].
      intros T hT. exact (conversion_retype wfΣ ce hT).
Qed.

End Instances.
End ErasedArgsChain.
End AbstractPositivity.
