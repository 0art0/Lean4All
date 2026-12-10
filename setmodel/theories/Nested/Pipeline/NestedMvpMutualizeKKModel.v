(** * Run 81: the model of the KK insertion layout.

    Transport of [new_ind_model] across the insertion of a fresh
    declaration just below the new block, and the model steps of
    [mvp_mutualize_kk]. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICPositivityDefault PCUICUnivSubstitutionConv.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelSets ModelPCUICLemmas ModelInterp ModelSound ModelGlobal ModelInductive.
From MetaRocq.SetModel Require Import ModelTypedOccurrences ModelNestedTau.
From MetaRocq.SetModel Require Import ModelNestedTauSourceG ModelNestedBornNp.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedTauSourceG.ModelNestedBornPass.
From MetaRocq.SetModel Require Import SupportedSpec SupportedNestedSpec NestedMvpIContainer
  NestedMvpCompile NestedMvpTarget NestedMvpInfer ModelNestedGenv ModelNestedEnv NestedMvpMutualize
  NestedMvpMutualizeK NestedMvpMutualizeKK.

Module NestedMvpMutualizeKKModel (Import Z : IZFU) (Import C : ChoiceOp Z).
(* Run 141: [ModelNestedBornNp] is the top of the linear chain ([ModelNestedEnv],
   the L6b pass [born_pass_model], the np and born steps), one copy of the model types. *)
Module Import E := ModelNestedBornNp.ModelNestedBornNp Z C.
Import E.TauGenv.
Import L.

Section Insert.
Context {cf : checker_flags} (univs : ContextSet.t) (retro : Retroknowledge.t)
  (kn : kername) (md : mutual_inductive_body) (x : kername × global_decl) (rest : global_declarations).

Let Σ := mk_global_env univs ((kn, InductiveDecl md) :: rest) retro.
Let Σ' := mk_global_env univs ((kn, InductiveDecl md) :: x :: rest) retro.

Lemma kk_ins_declared_name c : declared_name Σ c -> declared_name Σ' c.
Proof.
  rw /declared_name /=. move/orP => [h|h]; apply/orP; [by left|right; apply/orP; by right].
Qed.

Lemma kk_ins_kn : declared_name Σ kn.
Proof. by rw /declared_name /= eqb_refl. Qed.

Lemma kk_ins_minductive (hx : x.1 <> kn) c m :
  declared_minductive Σ' c m -> c = kn -> declared_minductive Σ c m.
Proof.
  unfold declared_minductive; cbn. intros [h|[h|h]] e.
  - now left.
  - subst. exfalso. now apply hx.
  - now right.
Qed.

Lemma kk_ins_inductive (hx : x.1 <> kn) ind m idecl :
  declared_inductive Σ' ind m idecl -> ind.(inductive_mind) = kn -> declared_inductive Σ ind m idecl.
Proof. intros [hdm hn] e. exact (conj (kk_ins_minductive hx _ _ hdm e) hn). Qed.

(** [g] is the interpretation the block was modeled with, [g'] the one
    of the extended environment; they agree on the names of [Σ]. *)
Definition new_ind_model_insert (g g' : genv) (hx : x.1 <> kn)
  (hag : genv_agree (declared_name Σ) g' g) (NI : new_ind_model Σ g kn) : new_ind_model Σ' g' kn.
Proof.
  pose proof (genv_agree_sym _ _ _ hag) as hgf.
  pose proof (fstS (sndS hag)) as hig.
  pose proof (fstS (sndS (sndS hag))) as hkg. pose proof (sndS (sndS (sndS hag))) as hbg.
  have hP : forall ind, ind.(inductive_mind) = kn -> declared_name Σ ind.(inductive_mind)
    by (intros ind ->; exact kk_ins_kn).
  assert (hagree : forall ind m idecl v, declared_inductive Σ ind m idecl -> ind.(inductive_mind) = kn ->
    ind_agree g v g' v m idecl).
  { intros ind m idecl v hd em; exact (ind_agree_closed _ _ _ v m idecl hgf (ni_closed _ _ _ NI ind m idecl hd em)). }
  constructor.
  - intros φ ind m idecl u v args hd' em hinf hu hv hpf.
    have hd := kk_ins_inductive hx _ _ _ hd' em.
    constructor.
    have ha := hagree ind m idecl (subst_instance_valuation u v) hd em.
    refine (trans _ (ind_sem_agree _ _ _ _ _ _ _ _ _ ha)).
    refine (trans (hig ind u v args (hP _ em)) _).
    assert (hpf' : pars_fit g m (subst_instance_valuation u v) args).
    { destruct hpf as [hle hp]. split; [exact hle|].
      exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (fstS ha)) (fun _ => eqS_refl _) hp). }
    destruct (ni_ind _ _ _ NI φ ind m idecl u v args hd em hinf hu hv hpf') as [h]. exact h.
  - intros φ ind m idecl u v args y hd' em hinf hsat hy.
    have hd := kk_ins_inductive hx _ _ _ hd' em.
    constructor.
    have ha := hagree ind m idecl (subst_instance_valuation u v) hd em.
    have hy' := transpS (fun X => y ∈ X) (hig ind u v args (hP _ em)) hy.
    destruct (ni_sub _ _ _ NI φ ind m idecl u v args y hd em hinf hsat hy') as [[[hle hp] [h hpo]]].
    split; [split; [exact hle|]|split; [exact (transpS (fun X => y ∈ X) (ind_sem_agree _ _ _ _ _ _ _ _ _ ha) h)|exact hpo]].
    exact (tsat_agree _ _ _ _ _ _ _ _ (fstS ha) (fun _ => eqS_refl _) hp).
  - intros ind m idecl u v args hd' em hni hpf.
    have hd := kk_ins_inductive hx _ _ _ hd' em.
    constructor.
    have ha := hagree ind m idecl (subst_instance_valuation u v) hd em.
    refine (transpS (fun X => X ∈ _) (sym (hig ind u v args (hP _ em))) _).
    assert (hpf' : pars_fit g m (subst_instance_valuation u v) args).
    { destruct hpf as [hle hp]. split; [exact hle|].
      exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (fstS ha)) (fun _ => eqS_refl _) hp). }
    destruct (ni_empty _ _ _ NI ind m idecl u v args hd em hni hpf') as [h]. exact h.
  - intros ind m idecl u v args y hd' em hc hy.
    have hd := kk_ins_inductive hx _ _ _ hd' em.
    have hy' := transpS (fun X => y ∈ X) (hig ind u v args (hP _ em)) hy.
    exact (ni_noctors _ _ _ NI ind m idecl u v args y hd em hc hy').
  - intros ind k m idecl u v args hd' em.
    have hd := kk_ins_inductive hx _ _ _ hd' em.
    constructor. refine (trans (hkg ind k u v args (hP _ em)) _).
    destruct (ni_ctor _ _ _ NI ind k m idecl u v args hd em) as [h]. exact h.
  - intros ind k m idecl u v pv cv hd' em.
    have hd := kk_ins_inductive hx _ _ _ hd' em.
    constructor.
    have ha := hagree ind m idecl (subst_instance_valuation u v) hd em.
    refine (trans _ (branch_sem_agree _ _ _ _ _ _ _ _ _ _ _ ha)).
    refine (trans (hbg ind k u v pv cv (hP _ em)) _).
    destruct (ni_branch _ _ _ NI ind k m idecl u v pv cv hd em) as [h]. exact h.
  - intros ind m idecl hd' em.
    have hd := kk_ins_inductive hx _ _ _ hd' em.
    exact (ind_closed_impl _ _ _ _ kk_ins_declared_name (ni_closed _ _ _ NI ind m idecl hd em)).
  - intros m hdm'. exact (ni_udecl _ _ _ NI m (kk_ins_minductive hx _ _ hdm' eq_refl)).
  - intros ind m idecl k cdecl v pv hd' em hk hv hps hpv hf.
    have hd := kk_ins_inductive hx _ _ _ hd' em.
    constructor.
    destruct (hagree ind m idecl v hd em) as [hp hc].
    destruct (hc k cdecl hk) as [ht _].
    pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ hp) (fun i => eqS_refl _) hf) as hfr.
    destruct (ni_small _ _ _ NI ind m idecl k cdecl v pv hd em hk hv hps hpv hfr) as [hr].
    exact (tsmall_agree _ _ _ _ _ _ _ _ ht (penv_agree _ _ _ _ _ _ hp) hr).
  - intros ind m idecl s k cdecl hd' em hip hs hel hk.
    exact (ni_single_ctors _ _ _ NI ind m idecl s k cdecl (kk_ins_inductive hx _ _ _ hd' em) em hip hs hel hk).
  - intros ind m idecl s cdecl v pv bs hd' em hip hs hel hk hv hpv hf hbl hbs.
    have hd := kk_ins_inductive hx _ _ _ hd' em.
    constructor. destruct (hagree ind m idecl v hd em) as [hp hc].
    destruct (hc 0 cdecl hk) as [ht _].
    pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ hp) (fun i => eqS_refl _) hf) as hfr.
    pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ ht)
                  (fun i => sym (penv_agree _ _ _ _ _ _ hp i)) hbs) as hbr.
    destruct (ni_single_args _ _ _ NI ind m idecl s cdecl v pv bs hd em hip hs hel hk hv hpv hfr hbl hbr) as [h]. exact h.
  - intros ind m idecl hd' em hirr.
    exact (ni_irr _ _ _ NI ind m idecl (kk_ins_inductive hx _ _ _ hd' em) em hirr).
  - intros ind m idecl hd' em hne.
    exact (ni_proj_rec _ _ _ NI ind m idecl (kk_ins_inductive hx _ _ _ hd' em) em hne).
  - intros ind m idecl cdecl v pv bs hd' em hne hk hv hpv hf hbl hbs j hj hjs.
    have hd := kk_ins_inductive hx _ _ _ hd' em.
    constructor. destruct (hagree ind m idecl v hd em) as [hp hc].
    destruct (hc 0 cdecl hk) as [ht _].
    pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ hp) (fun i => eqS_refl _) hf) as hfr.
    pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ ht)
                  (fun i => sym (penv_agree _ _ _ _ _ _ hp i)) hbs) as hbr.
    destruct (ni_field_prop _ _ _ NI ind m idecl cdecl v pv bs hd em hne hk hv hpv hfr hbl hbr j hj hjs) as [h]. exact h.
  - intros φ m u v P hdm' hsat hu H j a y hy.
    have hdm := kk_ins_minductive hx _ _ hdm' eq_refl.
    have hcl : forall j idecl, nth_error (ind_bodies m) j = Some idecl -> ind_closed (declared_name Σ) m idecl
      by (intros j' idecl hn; exact (ni_closed _ _ _ NI {| inductive_mind := kn; inductive_ind := j' |} m idecl
                                       (conj hdm hn) eq_refl)).
    have H' := rec_step_agree _ _ _ kn m u v P hgf kk_ins_kn hcl H.
    have hy' := transpS (fun X => y ∈ X) (hig {| inductive_mind := kn; inductive_ind := j |} u v a kk_ins_kn) hy.
    exact (ni_rec _ _ _ NI φ m u v P hdm hsat hu H' j a y hy').
  - intros ind m idecl k cdecl q dd Δd ind' u' args' s' hd' em hk hq hb hdc hm.
    exact (ni_recarg _ _ _ NI ind m idecl k cdecl q dd Δd ind' u' args' s' (kk_ins_inductive hx _ _ _ hd' em) em hk hq hb hdc hm).
  - intros ind m idecl hd' em.
    exact (tclosed_impl _ _ _ _ kk_ins_declared_name (ni_idxcl _ _ _ NI ind m idecl (kk_ins_inductive hx _ _ _ hd' em) em)).
  - intros ind m idecl k cdecl v pv bs hd' em hk hv hpv hf hbs.
    have hd := kk_ins_inductive hx _ _ _ hd' em.
    constructor.
    destruct (hagree ind m idecl v hd em) as [hp hc].
    destruct (hc k cdecl hk) as [ht hci].
    pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ hp) (fun i => eqS_refl _) hf) as hfr.
    pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ ht)
                  (fun i => sym (penv_agree _ _ _ _ _ _ hp i)) hbs) as hbr.
    destruct (ni_cidx _ _ _ NI ind m idecl k cdecl v pv bs hd em hk hv hpv hfr hbr) as [hr].
    have hti := tagree_tclosed _ _ _ v _ _ hgf (ni_idxcl _ _ _ NI ind m idecl hd em).
    have hr' := tsat_agree _ _ _ _ _ _ _ _ hti (penv_agree _ _ _ _ _ _ hp) hr.
    refine (transpS (fun l => tsat _ v _ _ l) _ hr').
    unfold cindices. refine (trans (hci _) _). apply map_interp_env.
    exact (tenv_agree _ _ _ _ _ _ _ _ ht (penv_agree _ _ _ _ _ _ hp)).
  - intros φ ind m idecl vr u u' v args hd' em hvr hu hu' hv hirr hpf hpf'.
    have hd := kk_ins_inductive hx _ _ _ hd' em.
    constructor.
    refine (trans (hig ind u v args (hP _ em)) _).
    refine (trans _ (sym (hig ind u' v args (hP _ em)))).
    have ha := hagree ind m idecl (subst_instance_valuation u v) hd em.
    have ha' := hagree ind m idecl (subst_instance_valuation u' v) hd em.
    assert (hq : pars_fit g m (subst_instance_valuation u v) args).
    { destruct hpf as [hle hp]. split; [exact hle|].
      exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (fstS ha)) (fun _ => eqS_refl _) hp). }
    assert (hq' : pars_fit g m (subst_instance_valuation u' v) args).
    { destruct hpf' as [hle hp]. split; [exact hle|].
      exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (fstS ha')) (fun _ => eqS_refl _) hp). }
    destruct (ni_var _ _ _ NI φ ind m idecl vr u u' v args hd em hvr hu hu' hv hirr hq hq') as [h].
    exact h.
Defined.

End Insert.

(** The two τ steps over [g0] and over [gt] differ only off [kn], where
    [g0] and [gt] agree off [tg]. *)
Lemma nested_tau_step_at_base_agree g0 gt kn tg mt caps nb :
  genv_target_of tg g0 gt ->
  genv_agree (fun c => negb (tg == c))
    (nested_tau_step_at gt gt kn tg mt caps nb) (nested_tau_step_at g0 gt kn tg mt caps nb).
Proof.
  intros [hc [_ [hi [hk hb]]]]. split; [|split; [|split]]; cbn.
  - intros c u v _. exact (sym (hc c u v)).
  - intros ind u v args h. destruct (_ == kn); [exact (eqS_refl _)|exact (sym (hi ind u v args h))].
  - intros ind k u v args h. destruct (_ == kn); [exact (eqS_refl _)|exact (sym (hk ind k u v args h))].
  - intros ind k u v pv cv h. destruct (_ == kn); [exact (eqS_refl _)|exact (sym (hb ind k u v pv cv h))].
Qed.

(** A realized environment models each of its blocks. *)
Definition new_ind_model_of_realized {cf : checker_flags} Σ g kn (R : realized_env_model Σ g) :
  new_ind_model Σ g kn.
Proof.
  constructor; intros.
  - eapply (rm_ind _ _ R); eassumption.
  - eapply (rm_sub _ _ R); eassumption.
  - eapply (rm_empty _ _ R); eassumption.
  - eapply (rm_noctors _ _ R); eassumption.
  - eapply (rm_ctor _ _ R); eassumption.
  - eapply (rm_branch _ _ R); eassumption.
  - eapply (rm_closed _ _ R); eassumption.
  - eapply (rm_udecl _ _ R); eassumption.
  - eapply (rm_small _ _ R); eassumption.
  - eapply (rm_single_ctors _ _ R); eassumption.
  - eapply (rm_single_args _ _ R); eassumption.
  - eapply (rm_irr _ _ R); eassumption.
  - eapply (rm_proj_rec _ _ R); eassumption.
  - eapply (rm_field_prop _ _ R); eassumption.
  - eapply (rm_rec _ _ R); eassumption.
  - eapply (rm_recarg _ _ R); eassumption.
  - eapply (rm_idxcl _ _ R); eassumption.
  - eapply (rm_cidx _ _ R); eassumption.
  - eapply (rm_var _ _ R); eassumption.
Defined.

Lemma kk_declared_name_cons_inv univs retro kn d rest c :
  declared_name (mk_global_env univs ((kn, d) :: rest) retro) c ->
  c = kn \/ declared_name (mk_global_env univs rest retro) c.
Proof.
  rw /declared_name /=. move/orP => [h|h]; [left|right; exact h].
  destruct (eqb_spec kn c); [now subst|discriminate].
Qed.

Section KKModel.
Context {orc : NestedMvpInfer.mvp_orc} {ft : NestedMvpCompile.mvp_ftab} {hxf : NestedMvpIContainer.mvp_hxf}.
Context (cs : list kername).

Local Abbreviation mk := (mvp_mutualize_kk cs).

(** A constant is kept verbatim. *)
Theorem mvp_kk_model_const {cf : checker_flags} univs retro rest kn cb (g : genv) :
  let d' := (mk rest).1 in
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs ((kn, ConstantDecl cb) :: d') retro) ->
  (cb.(cst_quot) = None -> cb.(cst_body) <> None) ->
  realized_env_model (mk_global_env univs d' retro) g ->
  realized_env_model (mk_global_env univs (mk ((kn, ConstantDecl cb) :: rest)).1 retro)
    (mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)).
Proof.
  intros d' [hu hdecls] haf0 IH. cbn [mvp_mutualize_kk fst]. fold d'.
  have er := rm_prim_free _ _ IH. cbn in er. subst retro.
  cbn in hdecls. inversion hdecls as [|? ? ? hrest hd]; subst.
  have wfr : wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs d' Retroknowledge.empty)
    by (split; [exact hu|exact hrest]).
  pose proof (kn_fresh _ _ _ _ _ _ hd) as hfresh. pose proof (on_udecl_udecl _ _ _ _ _ _ hd) as hud.
  pose proof (on_global_decl_d _ _ _ _ _ _ hd) as hon. cbn in hud, hon.
  apply (G.realized_cons_const univs Retroknowledge.empty kn cb d' _ _ wfr eq_refl hfresh IH).
  unfold on_constant_decl in hon. destruct hon as [hon [hquot]]. destruct hon as [hbody' [s [hty _]]].
  cbn in hbody', hty.
  destruct (realized_sound_in _ _ (cst_universes cb) _ IH wfr eq_refl) as [snd _].
  destruct (snd [] _ _ hty) as [hwty [_ hhd]].
  have noq : cst_quot cb = None.
  { destruct (cst_quot cb) as [k|] eqn:hk; [|reflexivity].
    destruct (quot_decl_info _ _ _ _ hquot hk) as [_ [hs _]]. cbn in hs. discriminate. }
  destruct (cst_body cb) as [b|] eqn:hb; cbn in hbody'; [|elim (haf0 noq); reflexivity].
  destruct (snd [] _ _ hbody') as [hwb [hsem]].
  split; [exact hud|]. split; [exact hwty|]. split; [intros b' e; rw hb in e; injection e as <-; exact hwb|].
  split; [intros k hk; rw noq in hk; discriminate|].
  split; [constructor; intros hk; rw noq in hk; discriminate|].
  constructor. intros v hv. unfold const_val. rw hb. exact (hsem v (fun _ => ∅) hv ttS).
Qed.

(** A kept block: the τ step at the (possibly renamed) block over Σ′rest, as in K. *)
Theorem mvp_kk_model_kept {cf : checker_flags} {pc : PositivityCriterion} {pst : PositivityStable}
  univs retro rest kn md (g : genv)
  {hup : NestedMvpInfer.mvp_up_sound univs.2} {hpxs : NestedMvpIContainer.mvp_px_sound hxf} :
  let d' := (mk rest).1 in
  let md' := mvp_kk_ren (mk rest).2 kn md in
  let tg := mvp_target_name d' kn in
  mvp_k_replb cs kn md = false ->
  mvp_s2_keys_okb d' kn tg md' = true ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs d' retro) ->
  accepts_production_positivity pc -> fresh_global kn d' ->
  realized_env_model (mk_global_env univs d' retro) g ->
  on_udecl univs md'.(ind_universes) ->
  on_inductive (pc := pc) (lift_typing typing) (mk_global_env univs d' retro, md'.(ind_universes)) kn md' ->
  mvp_closedb (declared_name (mk_global_env ContextSet.empty ((kn, InductiveDecl md') :: d') Retroknowledge.empty)) md' ->
  mvp_tbl_fok d' tg md' kn -> mvp_nested_cap_okb d' kn md' ->
  realized_env_model (mk_global_env univs (mk ((kn, InductiveDecl md) :: rest)).1 retro)
    (nested_tau_step g kn tg (mvp_compile d' kn tg md') (mvp_caps_fn d' kn tg md') #|md'.(ind_bodies)|).
Proof.
  intros d' md' tg hr. rw /= (mvp_kk_step_kept cs _ _ kn md hr) /=.
  exact (nested_tau_cons_checked_gen_c univs retro d' kn md' g).
Qed.

(** A replaced block: its compiled mutual block [tg] by the target step,
    then [kn] itself over [tg :: Σ′rest] by the τ step at [gT] — the τ
    model of [kn] over [kn :: Σ′rest] transported across the insertion. *)
Theorem mvp_kk_model_repl {cf : checker_flags} {pc : PositivityCriterion} {pst : PositivityStable}
  univs retro rest kn md (g : genv)
  {hup : NestedMvpInfer.mvp_up_sound univs.2} {hpxs : NestedMvpIContainer.mvp_px_sound hxf} :
  let d' := (mk rest).1 in
  let md' := mvp_kk_ren (mk rest).2 kn md in
  let tg := mvp_target_name d' kn in
  let mt := mvp_compile d' kn tg md' in
  let gT := block_step g tg mt in
  let Σ0 := mk_global_env univs d' retro in
  mvp_k_replb cs kn md ->
  wf (positivity_criterion := pcuic_positivity_criterion) Σ0 -> accepts_production_positivity pc ->
  realized_env_model Σ0 g -> on_udecl univs md'.(ind_universes) -> fresh_global kn d' ->
  on_inductive (pc := pc) (lift_typing typing) (Σ0, md'.(ind_universes)) kn md' ->
  mvp_closedb (declared_name (mk_global_env ContextSet.empty ((kn, InductiveDecl md') :: d') Retroknowledge.empty)) md' ->
  mvp_tbl_fok d' tg md' kn -> mvp_nested_cap_okb d' kn md' -> mvp_s2_keys_okb d' kn tg md' = true ->
  realized_env_model (mk_global_env univs ((tg, InductiveDecl mt) :: d') retro) gT ×
  realized_env_model (mk_global_env univs (mk ((kn, InductiveDecl md) :: rest)).1 retro)
    (nested_tau_step_at gT gT kn tg mt (mvp_caps_fn d' kn tg md') #|md'.(ind_bodies)|).
Proof.
  intros d' md' tg mt gT Σ0 hr. rw /= (mvp_kk_step_repl cs _ _ kn md hr) /=. fold d' md' tg mt.
  intros wfr acc IH hud fkn onI clo htbl hck hs2.
  have wfg : wf (positivity_criterion := pc) Σ0 := wf_production_transfer acc _ wfr.
  have Rk := nested_tau_cons_checked_gen_c (pc := pc) (pst := pst) (hup := hup) (hpxs := hpxs) univs retro d' kn md' g hs2 wfr acc fkn IH hud onI clo htbl hck.
  move: hck. rw mvp_nested_cap_okb_r30_eq /mvp_nested_cap_okb_r30 /mvp_nested_cap_checksb /mvp_nested_transfer_okb -/tg.
  move=> /andP [/andP [/andP [/andP [/andP [hchk /andP [hmono hcnt]] cls] clt] nop] blk].
  move: hchk => /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [hshape hblk] hpa] hfo] hcv] hord] hsorts] hcopy] hdeps] hidx] hind].
  have hsrc : mvp_source_okb md'
    := mvp_source_okb_of_shape md' hshape (mvp_fields_closed_typed univs retro d' kn md' wfg fkn hud onI).
  have nopi : tau_nopib tg mt xpredT by move: (blk) => /andP [-> _].
  destruct (nested_target_step_cap_gen univs retro d' kn md' g wfr acc IH hud fkn onI
              hsrc hblk hpa hidx hfo hcv hord hsorts hcopy hdeps hs2) as [_ [modeled _]].
  split; [exact modeled|].
  have ne : tg <> kn := mvp_target_name_neq d' kn.
  have ftg : fresh_global tg d' := mvp_target_name_fresh d' kn.
  set (caps := mvp_caps_fn d' kn tg md'). set (nb := #|md'.(ind_bodies)|).
  set (g' := nested_tau_step_at gT gT kn tg mt caps nb).
  have hw : forall c, declared_name (mk_global_env univs ((kn, InductiveDecl md') :: d') retro) c -> negb (tg == c).
  { intros c hc. destruct (eqb_spec tg c) as [e|]; [|reflexivity]. subst c. exfalso.
    destruct (kk_declared_name_cons_inv _ _ _ _ _ _ hc) as [e|h]; [exact (ne e)|].
    exact (declared_name_fresh univs retro tg d' tg ftg h eq_refl). }
  have hag := genv_agree_weaken _ _ _ _ hw (nested_tau_step_at_base_agree g gT kn tg mt caps nb (block_step_target_of g tg mt)).
  have NI := new_ind_model_insert univs retro kn md' (tg, InductiveDecl mt) d' _ g' ne hag
               (new_ind_model_of_realized _ _ kn Rk).
  refine (env_model_cons_ind univs retro kn md' ((tg, InductiveDecl mt) :: d') gT g' _ modeled _ _ NI).
  - constructor; [exact ne|exact fkn].
  - exact (nested_tau_step_at_ok gT gT kn tg mt caps nb (rm_ok _ _ modeled) (rm_ok _ _ modeled) nopi).
  - exact (nested_tau_step_at_agree gT gT kn tg mt caps nb).
Qed.

End KKModel.

End NestedMvpMutualizeKKModel.
