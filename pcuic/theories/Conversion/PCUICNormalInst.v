(* Distributed under the terms of the MIT license. *)
(** Instantiation of the weak-head machine.

   A weak-head step of the deep machine is preserved by a well-typed
   substitution, except that unfolding a local definition may be absorbed by
   the substitution ([usubst] lets it send a let-bound variable to the
   instance of its body), in which case the two instances are equal. The
   irrelevant-match step depends on a comparison of normal forms; its
   instance is a hypothesis here, discharged by the closure lemma
   ([COMPLETENESS_PLAN.md], section 3.2, step 2). *)

From Stdlib Require Import ssreflect ssrbool.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICCases
     PCUICSigmaCalculus PCUICInstDef PCUICTyping PCUICCumulativitySpec PCUICGlobalEnv
     PCUICOnFreeVars PCUICClosed PCUICClosedTyp PCUICInstConv PCUICInstTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICNormal PCUICNormalRename.

Set Default Goal Selector "!".
Local Open Scope sigma_scope.

Section StepInst.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma isFixApp_inst_mkApps σ mfix idx args :
  isFixApp (mkApps (tFix mfix idx) args).[σ] = true.
Proof using Type. rw inst_mkApps. cbn. unfold isFixApp. now rw head_mkApps. Qed.

(** The instance of the irrelevant-match step, as a hypothesis. *)
Definition irrel_step_inst (Ξ Δ : context) (σ : nat -> term) : Type :=
  forall ci p c brs (d : irrelevant_case_data Σ Ξ ci p c brs) nl nr,
    deep_type Σ (ic_context d) (ic_left d) nl d.(ic_sort) ->
    deep_type Σ (ic_context d) (ic_right d) nr d.(ic_sort) ->
    normal_form_eqb Σ nl nr = true ->
    whred1 Σ Δ (tCase ci p c brs).[σ] (ic_reduct d).[σ].

Definition step_inst_prop (j : normalization_judgment) : Type :=
  match j with
  | nj_step Ξ t u => forall Δ σ, wf_local Σ Δ -> Σ ;;; Δ ⊢ σ : Ξ ->
      irrel_step_inst Ξ Δ σ -> whred1 Σ Δ t.[σ] u.[σ] + (t.[σ] = u.[σ])
  | _ => unit
  end.

(** The recursive argument's inductive is read off the declared type of the
    fixpoint. An instance may expose more products, so only a known
    relevance is preserved. *)
Lemma fix_recursive_inductive_inst σ k mfix idx ind :
  fix_recursive_inductive mfix idx = Some ind ->
  fix_recursive_inductive (map (map_def (inst σ) (inst (up k σ))) mfix) idx = Some ind.
Proof using Type.
  unfold fix_recursive_inductive. rw nth_error_map.
  destruct (nth_error mfix idx) as [[na ty bo ra]|] => //=.
  pose proof (inst_decompose_prod_assum σ [] ty) as hd. cbn in hd.
  rw (inst_ext _ _ (up_0 σ)) in hd. rw hd. clear hd.
  destruct (decompose_prod_assum [] ty) as [ctx concl].
  destruct (decompose_prod_assum [] concl.[up #|ctx| σ]) as [ctx' concl'].
  set (L := smash_context [] ctx).
  destruct (nth_error (List.rev L) ra) as [arg|] eqn:hn => //=.
  pose proof (nth_error_Some_length hn) as hl. rw List.length_rev in hl.
  rw smash_context_app smash_context_acc List.rev_app_distr.
  assert (es : smash_context [] (inst_context σ ctx) = inst_context σ L).
  { rw (inst_smash_context σ [] ctx). reflexivity. }
  rw es. rw nth_error_app1.
  { rw List.length_rev inst_context_length. exact hl. }
  rw (nth_error_rev_inv (inst_context σ L)); [now rw inst_context_length|].
  rw inst_context_length nth_error_inst_context.
  rw (nth_error_rev_inv L) // in hn. rw hn /=.
  generalize (up (#|L| - S (#|L| - S ra)) σ). intro τ.
  destruct (decompose_app (decl_type arg)) as [hd args] eqn:da.
  pose proof (decompose_app_notApp _ _ _ da) as nap.
  eapply decompose_app_inv in da. rw da inst_mkApps.
  cbn. destruct hd => //=. rw decompose_app_mkApps //.
Qed.

Lemma fix_relevance_inst σ k mfix idx r :
  fix_relevance Σ mfix idx = Some r ->
  fix_relevance Σ (map (map_def (inst σ) (inst (up k σ))) mfix) idx = Some r.
Proof using Type.
  unfold fix_relevance.
  destruct (fix_recursive_inductive mfix idx) as [ind|] eqn:e => //.
  now rw (fix_recursive_inductive_inst σ k mfix idx ind e).
Qed.

Theorem normal_derivation_step_inst j (h : normal_derivation Σ j) : step_inst_prop j.
Proof using wfΣ.
  induction h; cbn [step_inst_prop]; try exact tt.
  - intros Δ σ wΔ hσ hirr. left. cbn.
    replace ((b {0 := a}).[σ]) with ((b.[up 1 σ]) {0 := a.[σ]}) by now sigma.
    apply dn_beta.
  - intros Δ σ wΔ hσ hirr. left. cbn.
    replace ((t {0 := b}).[σ]) with ((t.[up 1 σ]) {0 := b.[σ]}) by now sigma.
    apply dn_zeta.
  - intros Δ σ wΔ hσ hirr.
    destruct (nth_error Γ i) as [decl|] eqn:hn; cbn in e; [|discriminate]. injection e as e.
    assert (el : (lift0 (S i) body).[σ] = body.[↑^(S i) ∘s σ]) by now sigma.
    rw el. cbn.
    destruct (hσ.2 i decl hn body e) as [(x' & decl' & ex & hn' & hb & _)|er].
    + left. rw ex.
      destruct (decl_body decl') as [body'|] eqn:eb; cbn in hb; [|discriminate]. injection hb as hb.
      rw -hb. rw -(lift0_rename (S x') body'). apply dn_rel. now rw hn' /= eb.
    + right. exact er.
  - intros Δ σ wΔ hσ hirr. left. cbn.
    rw inst_closed0.
    { rw closedn_subst_instance. exact (declared_constant_closed_body Σ c decl body wfΣ d e). }
    eapply dn_delta; eassumption.
  - intros Δ σ wΔ hσ hirr. left.
    destruct (case_typing_inv t0) as (indices' & ps & mdecl & idecl & hd & hret & hc & hs & hb).
    assert (hpars : forallb (on_free_vars (shiftnP #|Γ| xpred0)) p.(pparams)).
    { pose proof (type_is_open_term hc) as h. move: h.
      rw on_free_vars_mkApps /= forallb_app. now move/andP=> []. }
    destruct (PCUICRenameTyp.case_open_facts_typing (wf_local_closed_context (typing_wf_local hc))
                hd hret hs hb hpars) as [_ _ hbrsf _].
    pose proof (nth_error_all e0 hbrsf) as hbr. cbn in hbr.
    move/andP: hbr => [] hbctx _.
    assert (hclb : closedn_ctx #|p.(pparams)| br.(bcontext)).
    { rw closedn_ctx_on_free_vars. now rw test_context_k_closed_on_free_vars_ctx in hbctx. }
    assert (hskip : #|skipn ci.(ci_npar) args| = context_assumptions br.(bcontext)).
    { rw length_skipn e1. lia. }
    rw (inst_iota_red σ p ci.(ci_npar) args br hskip hclb).
    cbn [inst]. rw inst_mkApps. cbn [inst].
    pose proof (type_inst wΔ hσ t) as t'. rw !inst_mkApps map_app in t'. cbn [inst] in t'.
    pose proof (type_inst wΔ hσ t0) as t0'. cbn [inst] in t0'. rw inst_mkApps in t0'. cbn [inst] in t0'.
    eapply dn_iota; [exact t'|exact t0'|exact e| |].
    + rw nth_error_map e0. reflexivity.
    + cbn. rw length_map e1. reflexivity.
  - intros Δ σ wΔ hσ hirr. left. exact (hirr ci p c brs d nl nr h1 h2 e).
  - intros Δ σ wΔ hσ hirr. left. cbn [inst]. rw !inst_mkApps. cbn [inst].
    eapply dn_cofix_case.
    + pose proof (type_inst wΔ hσ t) as t'. rw inst_mkApps in t'. exact t'.
    + exact e.
    + eapply inst_unfold_cofix. exact e0.
  - intros Δ σ wΔ hσ hirr. left. cbn [inst]. rw !inst_mkApps. cbn [inst].
    eapply dn_cofix_proj. eapply inst_unfold_cofix. exact e.
  - intros Δ σ wΔ hσ hirr. left. cbn [inst]. rw !inst_mkApps. cbn [inst].
    apply dn_proj. rw nth_error_map e. reflexivity.
  - intros Δ σ wΔ hσ hirr. left. cbn [inst]. rw !inst_mkApps map_app. cbn [inst map].
    destruct i as [s0 [hs hrel]].
    eapply dn_fix.
    + eapply inst_unfold_fix. exact e.
    + rw length_map. exact e0.
    + apply fix_relevance_inst. exact e1.
    + apply isConstruct_app_inst. exact e2.
    + exact (type_inst wΔ hσ t).
    + exists s0. exact (type_inst wΔ hσ hs, hrel).
  - intros Δ σ wΔ hσ hirr. cbn [inst]. rw !inst_mkApps. cbn [inst].
    destruct (IHh _ _ wΔ hσ hirr) as [st|eq]; [left|right; now rw eq].
    eapply dn_fix_arg.
    + eapply inst_unfold_fix. exact e.
    + rw length_map. exact e0.
    + exact (type_inst wΔ hσ t).
    + apply fix_relevance_inst. exact e1.
    + exact st.
  - intros Δ σ wΔ hσ hirr. cbn [inst].
    destruct (IHh _ _ wΔ hσ hirr) as [st|eq]; [left|right; now rw eq].
    now apply dn_app.
  - intros Δ σ wΔ hσ hirr. cbn [inst].
    destruct (IHh _ _ wΔ hσ hirr) as [st|eq]; [left|right; now rw eq].
    eapply dn_case; [exact (type_inst wΔ hσ t)|exact e|exact st].
  - intros Δ σ wΔ hσ hirr. cbn [inst].
    destruct (IHh _ _ wΔ hσ hirr) as [st|eq]; [left|right; now rw eq].
    now apply dn_proj_c.
Qed.

Corollary whred1_inst {Ξ Δ σ t u} :
  wf_local Σ Δ -> Σ ;;; Δ ⊢ σ : Ξ -> irrel_step_inst Ξ Δ σ ->
  whred1 Σ Ξ t u -> whred1 Σ Δ t.[σ] u.[σ] + (t.[σ] = u.[σ]).
Proof using wfΣ. intros wΔ hσ hirr h. exact (normal_derivation_step_inst _ h Δ σ wΔ hσ hirr). Qed.

End StepInst.

(* ========================================================================== *)
(** * Composition of typed substitutions                                      *)
(* ========================================================================== *)

Section Compose.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** A renaming by a shift, followed by a substitution. *)
Lemma rename_rshiftk_inst k t ρ : (rename (rshiftk k) t).[ρ] = t.[↑^k ∘s ρ].
Proof using Type. rw rename_inst inst_assoc. apply inst_ext. now rw ren_rshiftk. Qed.

Lemma usubst_compose {Ξ Δ Δ2 σ ρ} :
  usubst Ξ σ Δ -> usubst Δ ρ Δ2 -> usubst Ξ (σ ∘s ρ) Δ2.
Proof using Type.
  intros hσ hρ x decl hn b hb.
  assert (ec : forall t, t.[↑^(S x) ∘s σ].[ρ] = t.[↑^(S x) ∘s (σ ∘s ρ)]).
  { intro t. rw inst_assoc. apply inst_ext. now rw subst_compose_assoc. }
  destruct (hσ x decl hn b hb) as [(x' & decl' & ex & hn' & hb' & ht')|er].
  - destruct (decl_body decl') as [b'|] eqn:eb'; cbn in hb'; [|discriminate].
    injection hb' as hb'.
    destruct (hρ x' decl' hn' b' eb') as [(x2 & decl2 & ex2 & hn2 & hb2 & ht2)|er2].
    + left. exists x2, decl2. unfold subst_compose at 1. rw ex. cbn.
      repeat split; [exact ex2|exact hn2| |].
      * rw hb2. f_equal. rw -ec -hb'.
        exact (eq_sym (rename_rshiftk_inst (S x') b' ρ)).
      * rw ht2. rw -ec -ht'. now rw rename_rshiftk_inst.
    + right. unfold subst_compose at 1. rw ex. cbn. rw er2.
      rw -ec -hb'. exact (eq_sym (rename_rshiftk_inst (S x') b' ρ)).
  - right. unfold subst_compose at 1. rw er. exact (ec b).
Qed.

Lemma well_subst_compose {Ξ Δ Δ2 σ ρ} :
  wf_local Σ Δ2 -> Σ ;;; Δ ⊢ σ : Ξ -> Σ ;;; Δ2 ⊢ ρ : Δ -> Σ ;;; Δ2 ⊢ σ ∘s ρ : Ξ.
Proof using wfΣ.
  intros w2 [hσ uσ] hρ. split; [|exact (usubst_compose uσ hρ.2)].
  intros x decl hn. unfold subst_compose at 1.
  pose proof (type_inst w2 hρ (hσ x decl hn)) as h. now rw inst_assoc in h.
Qed.

End Compose.
