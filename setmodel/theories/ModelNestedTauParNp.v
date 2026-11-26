(* Distributed under the terms of the MIT license. *)
(** Run 135 (A4/A5): the parameter transfer hypotheses [fit_tr], [fit_bwd],
    [gs_tr], [gs_bwd] of [ModelNestedTauNiBlockNp] from syntax: the uniform
    parameters [md'] and the moved parameters [gsrc] mention neither the
    source [kn] nor the target [tg]; the captured context [Cap] is [gsrc]
    renamed. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICInductiveRenaming PCUICInduction.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpNonUniform.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive ModelTelescope ModelFixOk ModelRealizedEnvironment.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelNestedIndexedRealization ModelNestedNewInd.
From MetaRocq.SetModel Require Import NestedMvpCompile NestedMvpTarget NestedMvpNpCapSyn ModelGenericBlockRealization.
From MetaRocq.SetModel Require Import ModelNestedTau ModelNestedTauCopy ModelNestedTauGenv ModelNestedTauCorrNp.

Module ModelNestedTauParNp (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedTauCorrNp.ModelNestedTauCorrNp Z C.
Import L. Import Tau. Import TauCopy. Import TauGenv. Import TauGenvNp.
Set Default Goal Selector "!".

Module TauParNp.

(** The renaming relation of [ModelGenericBlockRealization] (outside of that
    functor, which this chain does not include). *)
Definition np_genv_rename_on (p : inductive -> bool) (f : kername -> kername) (g g' : genv) : SProp :=
  (forall c u v, g.(g_const) c u v ≡ g'.(g_const) c u v) ∧
  (forall ind u v args, p ind ->
     g.(g_ind) ind u v args ≡ g'.(g_ind) (nested_map_inductive f ind) u v args) ∧
  (forall ind k u v args, p ind ->
     g.(g_ctor) ind k u v args ≡ g'.(g_ctor) (nested_map_inductive f ind) k u v args) ∧
  (forall ind k u v pv cv, p ind ->
     g.(g_branch) ind k u v pv cv ≡ g'.(g_branch) (nested_map_inductive f ind) k u v pv cv).

Lemma np_interp_rename_on_box p f g g' v t : np_genv_rename_on p f g g' ->
  ModelSets.Box (forall γ, ind_occ_ok p t -> interp g v γ t ≡ interp g' v γ (nested_map_names f t)).
Proof.
  intros hg.
  induction t using term_forall_list_ind; constructor; intros γ hno;
    destruct hg as [hc [hi [hk hb]]]; cbn in *; rtoProp; try reflexivity.
  - destruct IHt1 as [IHt1], IHt2 as [IHt2].
    destruct Sort.is_propositional.
    + apply propPi_ext; [now apply IHt1|intros a _; now apply IHt2].
    + apply setPi_ext; [now apply IHt1|intros a _; now apply IHt2].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3].
    destruct Sort.is_propositional; [reflexivity|].
    apply lam_ext; [now apply IHt1|intros a _; now apply IHt3].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3].
    refine (trans (IHt3 _ ltac:(assumption)) _). apply interp_ext.
    intros [|j0]; [now apply IHt1|reflexivity].
  - destruct IHt3 as [IHt3], IHt4 as [IHt4].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal2 app (IHt3 γ ltac:(assumption)) (IHt4 γ ltac:(assumption))).
  - now apply hc.
  - refine (trans (hi i u v _ ltac:(assumption)) (fequal (g_ind g' _ u v) _)).
    rewrite map_map. apply map_eqS. solve_all. match goal with hb' : ModelSets.Box _ |- _ => destruct hb' as [h] end. constructor. intros; now apply h.
  - refine (trans (hk i n u v _ ltac:(assumption)) (fequal (g_ctor g' _ n u v) _)).
    rewrite map_map. apply map_eqS. solve_all. match goal with hb' : ModelSets.Box _ |- _ => destruct hb' as [h] end. constructor. intros; now apply h.
  - destruct X as [hpars _]. destruct IHt as [IHt].
    destruct Sort.is_propositional; [reflexivity|].
    change (case_val g v γ ind p0 l (map (interp g v γ) (pparams p0)) (interp g v γ t) ≡
            case_sel (interp g' v γ (nested_map_names f t))
              (mapi (fun k br => interp g' v (ctx_env #|br.(bcontext)|
                (g'.(g_branch) (nested_map_inductive f ind.(ci_ind)) k p0.(puinst) v
                   (map (interp g' v γ) (map (nested_map_names f) p0.(pparams)))
                   (interp g' v γ (nested_map_names f t))) γ) br.(bbody))
                (map (fun b => {| bcontext := map (map_decl (nested_map_names f)) b.(bcontext);
                                  bbody := nested_map_names f b.(bbody) |}) l))).
    assert (epv : map (interp g v γ) (pparams p0) ≡ map (interp g' v γ) (map (nested_map_names f) p0.(pparams))).
    { rewrite map_map. apply map_eqS. solve_all. match goal with hb' : ModelSets.Box _ |- _ => destruct hb' as [h] end. constructor. intros; now apply h. }
    refine (trans (case_val_args _ _ _ _ _ _ _ _ _ _ epv (IHt γ ltac:(assumption))) _).
    unfold case_val. apply fequal. rewrite mapi_map. apply mapi_eqS. solve_all.
    match goal with hb' : ModelSets.Box _ |- _ => destruct hb' as [h] end.
    constructor. intros j. cbn.
    refine (trans (h _ ltac:(assumption)) _). apply interp_ext. intros j0. unfold ctx_env. destruct (j0 <? _); [|reflexivity].
    exact (fequal (fun l => nth j0 l ∅) (hb (ci_ind ind) _ _ _ _ _ ltac:(assumption))).
  - destruct IHt as [IHt].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal (fun x => dnth (proj_arg s) (psnd x)) (IHt γ ltac:(assumption))).
  - have ha := forallb_All _ _ hno. rewrite length_map. apply fix_val_ext.
    + rewrite map_map. apply map_eqS. eapply All_impl; [exact (All_mix X ha)|]. intros d [[[h] _] hd]. constructor.
      unfold test_def in hd; rtoProp. exact (h γ ltac:(assumption)).
    + rewrite map_map. apply nth_map_fun_ext. eapply All_impl; [exact (All_mix X ha)|]. intros d [[_ [h]] hd]. constructor.
      intros vals. unfold test_def in hd; rtoProp. exact (h _ ltac:(assumption)).
 - (* tUp: lifts are semantically the identity *)
    destruct IHt as [IHt]. exact (IHt γ ltac:(assumption)).
 - (* tUpA: an arity lift is its body *)
    destruct IHt2 as [IHt2]. exact (IHt2 γ ltac:(assumption)).
Qed.

Lemma np_interp_rename_on p f g g' v γ t : np_genv_rename_on p f g g' -> ind_occ_ok p t ->
  interp g v γ t ≡ interp g' v γ (nested_map_names f t).
Proof. intros hg hno. destruct (np_interp_rename_on_box p f g g' v t hg) as [h]. exact (h γ hno). Qed.

(** Telescopes over an assumption context, read through a type map. *)
Definition np_map_types (F : term -> term) (T : context) : context :=
  map (fun d => vass d.(decl_name) d.(decl_sort) (F d.(decl_type))) T.

Lemma tsat_map_types g1 v1 g2 v2 F T γ γ' bs :
  Forall (fun d => d.(decl_body) = None) T ->
  (forall d, In d T -> forall δ, interp g1 v1 δ d.(decl_type) ≡ interp g2 v2 δ (F d.(decl_type))) ->
  (forall i, γ i ≡ γ' i) ->
  tsat g1 v1 T γ bs -> tsat g2 v2 (np_map_types F T) γ' bs.
Proof.
  induction T as [|d T IH] in γ, γ', bs |- *; cbn; [intros _ _ _ h; exact h|].
  intros hn hF e. inversion hn as [|? ? hd hT]; subst. rewrite hd.
  intros [h1 h2]. split.
  - exact (transpS (fun X => _ ∈ X) (trans (hF d (or_introl eq_refl) γ) (interp_ext _ _ _ _ _ e)) h1).
  - exact (IH _ _ _ hT (fun d' hd' => hF d' (or_intror hd')) (scons_ext _ _ _ _ (eqS_refl _) e) h2).
Qed.

Lemma tsat_map_types_bwd g1 v1 g2 v2 F T γ γ' bs :
  Forall (fun d => d.(decl_body) = None) T ->
  (forall d, In d T -> forall δ, interp g1 v1 δ d.(decl_type) ≡ interp g2 v2 δ (F d.(decl_type))) ->
  (forall i, γ i ≡ γ' i) ->
  tsat g2 v2 (np_map_types F T) γ' bs -> tsat g1 v1 T γ bs.
Proof.
  induction T as [|d T IH] in γ, γ', bs |- *; cbn; [intros _ _ _ h; exact h|].
  intros hn hF e. inversion hn as [|? ? hd hT]; subst. rewrite hd.
  intros [h1 h2]. split.
  - exact (transpS (fun X => _ ∈ X) (sym (trans (hF d (or_introl eq_refl) γ) (interp_ext _ _ _ _ _ e))) h1).
  - exact (IH _ _ _ hT (fun d' hd' => hF d' (or_intror hd')) (scons_ext _ _ _ _ (eqS_refl _) e) h2).
Qed.

(** The captured context of the np compile is the moved parameters renamed. *)
Lemma np_cap_ren kn tgt md gs u o :
  (forall d, In d gs -> no_ind_occ kn d.(decl_type) /\ no_ind_occ tgt d.(decl_type)) ->
  mvp_np_cap kn tgt md gs tgt u o = np_map_types (nested_map_names (mvp_rename kn tgt)) (List.rev gs).
Proof.
  intros h. rewrite /mvp_np_cap /mvp_lead_fields /np_map_types. apply map_ext_in. intros d hd.
  destruct (h d (proj2 (in_rev _ _) hd)) as [h1 h2].
  rewrite (mvp_view_of_term_constant _ _ _ (no_ind_occ_mvp_rename_target kn tgt _ h1 h2)). reflexivity.
Qed.

Section ParNp.
Context (kn tg : kername) (md md' mt : mutual_inductive_body) (g0 gt : genv) (caps : nat -> nat)
  (gsrc Cap : context) (tgof : genv_target_of tg g0 gt)
  (hptel : mt.(ind_params) = md'.(ind_params))
  (hnpt : #|md'.(ind_params)| = mt.(ind_npars))
  (pa' : Forall (fun d => d.(decl_body) = None) md'.(ind_params))
  (pnoc : forall d, In d md'.(ind_params) -> no_ind_occ kn d.(decl_type) /\ no_ind_occ tg d.(decl_type))
  (ga : Forall (fun d => d.(decl_body) = None) gsrc)
  (gnoc : forall d, In d gsrc -> no_ind_occ kn d.(decl_type) /\ no_ind_occ tg d.(decl_type))
  (hcap : Cap = np_map_types (nested_map_names (mvp_rename kn tg)) (List.rev gsrc)).
Let gn := nested_tau_step_at_np g0 gt kn tg mt md caps.

Let pk (ind : inductive) : bool := negb (kn == ind.(inductive_mind)) && negb (tg == ind.(inductive_mind)).

Lemma np_map_ind_off ind : pk ind -> nested_map_inductive (mvp_rename kn tg) ind = ind.
Proof.
  rewrite /pk /nested_map_inductive /mvp_rename. move=> /andP [h _]. destruct ind as [m i]; cbn in *.
  destruct (eqb_spec m kn) as [->|]; [now rewrite eqb_refl in h|reflexivity].
Qed.

Lemma np_gn_rename : np_genv_rename_on pk (mvp_rename kn tg) gn gt.
Proof.
  destruct (np_step_agree g0 gt kn tg mt md caps) as [_ [ai [ac ab]]].
  destruct tgof as [tc [_ [ti [tk tb]]]].
  split; [|split; [|split]].
  - intros c u v. exact (tc c u v).
  - intros ind u v args hp. rewrite (np_map_ind_off ind hp).
    pose proof (proj1 (andb_prop _ _ hp)) as h1; pose proof (proj2 (andb_prop _ _ hp)) as h2. exact (trans (ai ind u v args h1) (ti ind u v args h2)).
  - intros ind k u v args hp. rewrite (np_map_ind_off ind hp).
    pose proof (proj1 (andb_prop _ _ hp)) as h1; pose proof (proj2 (andb_prop _ _ hp)) as h2. exact (trans (ac ind k u v args h1) (tk ind k u v args h2)).
  - intros ind k u v pv cv hp. rewrite (np_map_ind_off ind hp).
    pose proof (proj1 (andb_prop _ _ hp)) as h1; pose proof (proj2 (andb_prop _ _ hp)) as h2. exact (trans (ab ind k u v pv cv h1) (tb ind k u v pv cv h2)).
Qed.

Lemma np_interp_ren w γ t : no_ind_occ kn t -> no_ind_occ tg t ->
  interp gn w γ t ≡ interp gt w γ (nested_map_names (mvp_rename kn tg) t).
Proof.
  intros h1 h2. apply (np_interp_rename_on pk _ gn gt w γ t np_gn_rename).
  exact (ind_occ_ok_and _ _ t (no_ind_occ_ok kn t h1) (no_ind_occ_ok tg t h2)).
Qed.

Lemma np_tagree_gn_gt w (T : context) : Forall (fun d => d.(decl_body) = None) T ->
  (forall d, In d T -> no_ind_occ kn d.(decl_type) /\ no_ind_occ tg d.(decl_type)) ->
  tagree gn w gt w T.
Proof.
  intros hn hno.
  have hF : forall x, (forall d, In d T -> no_ind_occ x d.(decl_type)) ->
    Forall (fun d => no_ind_occ x d.(decl_type) /\ option_default (no_ind_occ x) d.(decl_body) true) T.
  { intros x h. apply Forall_forall. intros d hd. split; [exact (h d hd)|].
    rewrite (proj1 (Forall_forall _ _) hn d hd). reflexivity. }
  destruct tgof as [tc ta].
  refine (tagree_trans _ _ _ _ _ _ _
    (tagree_noocc gn g0 w kn _ (fun _ _ _ => eqS_refl _) (np_step_agree g0 gt kn tg mt md caps)
       (hF kn (fun d hd => proj1 (hno d hd))))
    (tagree_noocc g0 gt w tg _ tc ta (hF tg (fun d hd => proj2 (hno d hd))))).
Qed.

Lemma np_ptel_eq : ptel mt = ptel md'.
Proof. rewrite /ptel hptel. reflexivity. Qed.

Lemma np_ptel_agree w : tagree gn w gt w (ptel md').
Proof.
  apply np_tagree_gn_gt.
  - rewrite /ptel. apply Forall_rev. exact pa'.
  - intros d hd. exact (pnoc d (proj2 (in_rev _ _) hd)).
Qed.

Lemma np_penv_eq w As0 i : penv gn w md' As0 i ≡ penv gt w mt As0 i.
Proof.
  rewrite /penv np_ptel_eq. exact (tenv_agree _ _ _ _ _ _ _ _ (np_ptel_agree w) (fun _ => eqS_refl _) i).
Qed.

Lemma np_fit_tr w As0 : #|As0| = mt.(ind_npars) -> tsat gn w (ptel md') junk As0 -> pars_fit gt mt w As0.
Proof.
  intros hl h. rewrite -(app_nil_r As0). apply pars_fit_intro; [exact hl|].
  rewrite np_ptel_eq. exact (tsat_agree _ _ _ _ _ _ _ _ (np_ptel_agree w) (fun _ => eqS_refl _) h).
Qed.

Lemma np_fit_bwd w As0 : #|As0| = mt.(ind_npars) -> pars_fit gt mt w As0 -> tsat gn w (ptel md') junk As0.
Proof.
  intros hl [_ h]. rewrite firstn_all2 in h; [lia|].
  rewrite np_ptel_eq in h.
  exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (np_ptel_agree w)) (fun _ => eqS_refl _) h).
Qed.

Lemma np_gs_types w : forall d, In d (List.rev gsrc) -> forall δ,
  interp gn w δ d.(decl_type) ≡ interp gt w δ (nested_map_names (mvp_rename kn tg) d.(decl_type)).
Proof.
  intros d hd δ. destruct (gnoc d (proj2 (in_rev _ _) hd)) as [h1 h2]. exact (np_interp_ren w δ _ h1 h2).
Qed.

Lemma np_gs_tr w As0 Gs : tsat gn w (List.rev gsrc) (penv gn w md' As0) Gs -> tsat gt w Cap (penv gt w mt As0) Gs.
Proof.
  intros h. rewrite hcap. refine (tsat_map_types _ _ _ _ _ _ _ _ _ _ (np_gs_types w) (np_penv_eq w As0) h).
  apply Forall_rev. exact ga.
Qed.

Lemma np_gs_bwd w As0 Gs : tsat gt w Cap (penv gt w mt As0) Gs -> tsat gn w (List.rev gsrc) (penv gn w md' As0) Gs.
Proof.
  rewrite hcap. intros h. refine (tsat_map_types_bwd _ _ _ _ _ _ _ _ _ _ (np_gs_types w) (np_penv_eq w As0) h).
  apply Forall_rev. exact ga.
Qed.

End ParNp.
End TauParNp.
End ModelNestedTauParNp.
