From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.SetModel Require Import SetTheory SetLogic.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import FreshNameInvariance.
From MetaRocq.PCUIC Require PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import NestedFixedPoint ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive ModelTelescope ModelRealizedEnvironment.
From MetaRocq.SetModel Require Import NestedMutualDeclarations ModelNestedGenv SupportedNestedSpec NestedMutualSyntax.
From MetaRocq.SetModel Require Import ModelNestedBetaInst.
From MetaRocq.SetModel Require Import NestedMvpInfer NestedMvpIContainer NestedMvpCompile NestedMvpTarget NestedMvpNonUniform.
From MetaRocq.SetModel Require Import NestedMvpNpCapSyn NestedMvpNpCapSynIx NestedMvpShare NestedMvpShareIx NestedMvpBorn.
From MetaRocq.SetModel Require Import NestedMvpCompileIx NestedMvpIContainerIx NestedMvpOrigIxChecks NestedMvpShareIx NestedMvpBornNoInner.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx.NestedMvpBornTwinsIx.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelGenericBlockRealization ModelNestedTauNewIndG ModelNestedNewInd ModelNestedIndexedRealization.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedTauNewIndG.ModelNestedFieldOkG.
From MetaRocq.SetModel Require Import ModelNestedTau ModelNestedTauCopy ModelNestedTauGenv ModelNestedTauCorr NestedMvpXOracle ModelNestedTauNp.
From MetaRocq.SetModel Require Import ModelNestedBornBlock.
From MetaRocq.SetModel Require Import ModelNestedBornNp ModelNestedBornKbxNp ModelNestedBornKbxTau ModelNestedCapNok ModelNestedKKBornFoldIx NestedMvpBornBeta2 ModelNestedBornBlock NestedMvpBornChecks NestedMvpBornIxK NestedMvpNormGen.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKbxNp.ModelNestedBornKbx MetaRocq.SetModel.Nested.Pipeline.ModelNestedKKBornFoldIx.NestedMvpNormGenUpA MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornBlock.NestedMvpBornInstIx.
From MetaRocq.SetModel Require Import ModelNestedEnvCons NestedMvpNorm NestedMvpNormPass ModelNestedNormBlock NestedMvpNormPassOn NestedMvpZeta NestedMvpZetaTyping ModelNestedZetaBlock ModelNestedEnv.

(** * Run 142: the expression oracles of the born kbx_tau field, discharged

    [born_kbx_tau] ([ModelNestedBornKbxTau.v]) takes the soundness of its
    two expression oracles ([hk_xok], [hk_nok]) as hypotheses.  For the
    typed oracles of the tau route ([mvp_beta_xokw ue rest] and
    [mvp_nokdb rest tg md], the latter without the untyped hit of the
    probes) they hold for the born block [mt := bsh_mt]: the TauSource
    facts [tau_xokw_mem_mt] / [tau_nok_sound_mt] are stated for any target
    block since run 142, and the hole / parameter premises of
    [tau_nok_sound_mt] come from the born layout ([born_bix_mt_orig],
    [bix_mt_npars], [bix_mt_params]) and [tau_direct_small].

    Additive: nothing existing is edited.  No axiom, no admitted statement. *)
Set Default Goal Selector "!".
Module ModelNestedBornOrc (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedCapNok.ModelNestedCapNok Z C.
Import FX FX.BX FX.BX.BF FX.BX.BF.KE FX.BX.BF.KE.KM FX.BX.BF.KE.KM.E FX.BX.BF.KE.KM.E.L FX.BX.BF.KE.KM.E.TauGenv FX.BX.BF.KE.KM.E.TauCorr FX.BX.BF.KE.KM.E.TauSource FX.BX.BF.KE.KM.E.BornTau FX.BX.BF.KE.KM.E.BornHcorr FX.BX.BF.KE.KM.E.BornNp.
Import FX.BX.BF.KE.KM.E.TauGenvNp FX.BX.BF.KE.KM.E.TauCorrNp FX.BX.BF.KE.KM.E.BornCorrR FX.BX.BF.KE.KM.E.BornBlock.

Section BornOrc.
Context {orc : NestedMvpInfer.mvp_orc} {hxf : NestedMvpIContainer.mvp_hxf} {cf : checker_flags}.
Context (sb : bool)
  (ftf : global_declarations -> kername -> kername -> mutual_inductive_body -> mvp_ftab)
  (ft2f : global_declarations -> kername -> kername -> mutual_inductive_body -> mvp_ftab2).
Context (univs : ContextSet.t) (retro : Retroknowledge.t)
  (rest : global_declarations) (kn : kername) (X : mutual_inductive_body) (caps : nat -> nat).
Context {hup : NestedMvpInfer.mvp_up_sound univs.2}.
Let tg := mvp_target_name rest kn.
Let md := mvp_np_md X.
Let B := mvp_kkbx_bshare (orc := orc) sb ftf ft2f rest kn md.
Let mt := B.(bsh_mt).
Let Σt := mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro.
Let Σr := mk_global_env univs rest retro.
Let ftg : fresh_global tg rest := mvp_target_name_fresh rest kn.
Context (wfr : wf Σr) (sht : iblock_shape mt xpredT)
  (mono : X.(ind_universes) = Monomorphic_ctx)
  (nopi : tau_nopib tg mt xpredT = true).

(** The typed membership oracle ([hk_xok] of [born_kbx_tau]). *)
Lemma born_hk_xok ue (hue : mvp_ue_ok ue (global_levels univs)) :
  forall g0, realized_env_model Σr g0 -> realized_env_model Σt (block_step g0 tg mt) ->
  let g' := tau_target_genv_at (block_step g0 tg mt) tg mt caps in
  forall φ v, satisfies v (global_ext_constraints (Σt, φ)) ->
  forall (k : mvp_key) D Y γ x A,
  (mvp_is_app Y = true -> forall i B, nth_error D i = Some B -> mvp_wfu 0 B = true ->
     γ i ∈ interp g' (subst_instance_valuation [] v) junk B) ->
  mvp_beta_xokw ue rest D Y x A = true ->
  interp g' (subst_instance_valuation [] v) γ x ∈ interp g' (subst_instance_valuation [] v) γ A.
Proof.
  intros g0 m0 m g' φ v valid k D Y γ x A hD h.
  exact (TauSource.tau_xokw_mem_mt (ft := ftf rest kn tg md) (hxf := hxf) univs retro rest kn tg md g0 _ caps (hup := hup)
    mt m wfr m0 ftg φ v valid ue hue [] D Y γ x A hD h).
Qed.

(** Run 144: the membership oracle extended by the universe-instance
    comparison of [ModelNestedBetaInst] ([born_xokc ⊇ mvp_beta_xokw]). *)
Lemma born_hk_xokc {hpxs : NestedMvpIContainer.mvp_px_sound hxf} ue (hue : mvp_ue_ok ue (global_levels univs)) :
  forall g0, realized_env_model Σr g0 -> realized_env_model Σt (block_step g0 tg mt) ->
  let g' := tau_target_genv_at (block_step g0 tg mt) tg mt caps in
  forall φ v, satisfies v (global_ext_constraints (Σt, φ)) ->
  forall (k : mvp_key) D Y γ x A,
  (mvp_is_app Y = true -> forall i B, nth_error D i = Some B -> mvp_wfu 0 B = true ->
     γ i ∈ interp g' (subst_instance_valuation [] v) junk B) ->
  born_xokc ue rest D Y x A = true ->
  interp g' (subst_instance_valuation [] v) γ x ∈ interp g' (subst_instance_valuation [] v) γ A.
Proof.
  intros g0 m0 m g' φ v valid k D Y γ x A hD.
  refine (born_xokc_mem Σt hup _ m φ v valid ue hue rest _ g' _ D Y γ x A hD
    (fun x0 A0 => born_hk_xok ue hue g0 m0 m φ v valid k D Y γ x0 A0 hD)
    (fun ea => TauSource.tau_xoku_mem_mt (ft := ftf rest kn tg md) (hxf := hxf) univs retro rest kn tg md g0 _ caps (hup := hup)
      mt m wfr m0 ftg φ v valid ue hue [] D γ x A (hD ea))
    (fun ea => TauSource.tau_xokus_mem_mt (ft := ftf rest kn tg md) (hxf := hxf) univs retro rest kn tg md g0 _ caps (hup := hup)
      mt m wfr m0 ftg φ v valid ue hue [] D γ x A (hD ea))
    (fun ea => TauSource.tau_xokps_mem_mt (ft := ftf rest kn tg md) (hxf := hxf) univs retro rest kn tg md g0 _ caps (hup := hup)
      mt m wfr m0 ftg φ v valid ue hue [] D γ x A (hD ea))
    (fun ea => TauSource.tau_xokcl_mem_mt (ft := ftf rest kn tg md) (hxf := hxf) (hpxs := hpxs) univs retro rest kn tg md g0 _ caps (hup := hup)
      mt m wfr m0 ftg φ v valid ue hue [] D γ x A (hD ea))).
  - intros kd hkd. right. exact hkd.
  - intros Ii u w l hs. cbn [g' tau_target_genv_at g_ind].
    destruct (inductive_mind Ii == tg) eqn:e; [|reflexivity].
    apply eqb_eq in e. exfalso. move: hs. rw e.
    by rw (proj1 (fresh_global_iff_lookup_global_None tg rest) ftg).
Qed.

Lemma born_hk_xoks {hpxs : NestedMvpIContainer.mvp_px_sound hxf} c ue (hue : mvp_ue_ok ue (global_levels univs)) :
  forall g0, realized_env_model Σr g0 -> realized_env_model Σt (block_step g0 tg mt) ->
  let g' := tau_target_genv_at (block_step g0 tg mt) tg mt caps in
  forall φ v, satisfies v (global_ext_constraints (Σt, φ)) ->
  forall (k : mvp_key) D Y γ x A,
  (mvp_is_app Y = true -> forall i B, nth_error D i = Some B -> mvp_wfu 0 B = true ->
     γ i ∈ interp g' (subst_instance_valuation [] v) junk B) ->
  born_xos c ue rest D Y x A = true ->
  interp g' (subst_instance_valuation [] v) γ x ∈ interp g' (subst_instance_valuation [] v) γ A.
Proof. destruct c; [exact (born_hk_xokc ue hue)|exact (born_hk_xok ue hue)]. Qed.

(** The typed conversion oracle ([hk_nok] of [born_kbx_tau]). *)
Lemma born_hk_nok :
  forall g0, realized_env_model Σr g0 -> realized_env_model Σt (block_step g0 tg mt) ->
  let gt := block_step g0 tg mt in let g' := tau_target_genv_at gt tg mt caps in
  forall φ v, satisfies v (global_ext_constraints (Σt, φ)) ->
  forall Bs, #|Bs| = #|md.(ind_params)| -> pars_fit gt mt (subst_instance_valuation [] v) Bs ->
  forall (k : mvp_key) D γ t t',
  (forall i B, nth_error D i = Some B -> mvp_wfc 0 B = true -> γ i ∈ interp g' (subst_instance_valuation [] v) junk B) ->
  (forall i, γ (#|D| + i) ≡ penv gt (subst_instance_valuation [] v) mt Bs i) ->
  mvp_nokdb (ft := ftf rest kn tg md) rest tg md D t t' = true ->
  interp g' (subst_instance_valuation [] v) γ t ≡ interp g' (subst_instance_valuation [] v) γ t'.
Proof.
  intros g0 m0 m gt g' φ v valid Bs Bsl0 fit k D γ t t' mem hP h.
  have hg0 : genv_ok g0 := rm_ok _ _ m0.
  have hgt : genv_ok gt := rm_ok _ _ m.
  have tgof : genv_target_of tg g0 gt := block_step_target_of g0 tg mt.
  have dt : declared_minductive Σt tg mt.
  { rw /declared_minductive /lookup_env /=; now left. }
  have monod : md.(ind_universes) = Monomorphic_ctx := eq_trans (mvp_np_md_universes X) mono.
  have eu : ind_universes mt = Monomorphic_ctx.
  { rw /mt /B (bix_mt_univ (ft := ftf rest kn tg md) (ft2 := ft2f rest kn tg md) sb rest kn tg md). exact monod. }
  have instt : consistent_instance_ext (Σt, φ) mt.(ind_universes) [] by (rw eu; reflexivity).
  have hnpt : ind_npars mt = #|md.(ind_params)| :=
    bix_mt_npars (ft := ftf rest kn tg md) (ft2 := ft2f rest kn tg md) sb rest kn tg md.
  have Bsl : #|Bs| = ind_npars mt by rw hnpt.
  set w := subst_instance_valuation [] v in fit hP mem *.
  have hbt : forall j b, nth_error md.(ind_bodies) j = Some b ->
    nth_error mt.(ind_bodies) j = Some (born_bv (hxf := hxf) tg rest kn md B.(bsh_sh).(msh_ik) B.(bsh_sh).(msh_keys) B.(bsh_sh).(msh_tbl) j b).
  { intros j b hb. exact (born_bix_mt_orig (ft := ftf rest kn tg md) (ft2 := ft2f rest kn tg md) sb rest kn md j b hb). }
  have hhole : forall n j, tInd (mkInd tg j) (abstract_instance mt.(ind_universes)) (container_args (ind_npars mt) n) =
    mvp_hole_ref tg md n j.
  { intros n j. rw /mvp_hole_ref hnpt. reflexivity. }
  refine (TauSource.tau_nok_sound_mt (ft := ftf rest kn tg md) univs retro rest tg md g0 hg0 gt caps mt tgof m wfr m0 ftg
    φ v valid _ (penv gt w mt Bs) _ _ D γ t t' mem hP h).
  - intros j b γ' hp hb.
    have hs := tau_direct_small Σt wfr eq_refl gt hgt tg mt caps nopi sht m dt φ [] instt v valid Bs Bsl fit
      (penv gt w mt Bs) 0 j _ (fun i => ltac:(reflexivity)) (hbt j b hb).
    move: hs. rw (hhole 0 j). cbn [ind_sort born_bv nested_declaration_body mvp_original_body_sh_ix].
    rw /mvp_hole_ref hp /mvp_instance monod. cbn. exact (fun x => x).
  - intros n j b γ' hE hb.
    have hs := tau_direct_small Σt wfr eq_refl gt hgt tg mt caps nopi sht m dt φ [] instt v valid Bs Bsl fit
      γ' n j _ hE (hbt j b hb).
    move: hs. rw (hhole n j). cbn [ind_sort born_bv nested_declaration_body mvp_original_body_sh_ix]. exact (fun x => x).
  - intros γ' ha hcu hγp.
    have emt : mt.(ind_params) = md.(ind_params).
    { rw /mt /B (bix_mt_params (ft := ftf rest kn tg md) (ft2 := ft2f rest kn tg md) sb rest kn tg md).
      exact (tau_params_context md ha). }
    assert (hts : tsat gt w (List.rev md.(ind_params)) junk Bs).
    { pose proof fit as fit0. destruct fit0 as [_ fit1]. rw firstn_all2 in fit1; [lia|]. unfold ptel in fit1. rw emt in fit1. exact fit1. }
    have hall : Forall (fun d => d.(decl_body) = None /\ closedu 0 d.(decl_type)) md.(ind_params).
    { apply Forall_forall. intros d hd. split; [|exact (proj1 (forallb_forall _ _) hcu d hd)].
      have := proj1 (forallb_forall _ _) ha d hd. rw /is_assumption. by destruct (decl_body d). }
    refine (tau_tsat_sat_ctx_g gt hgt [] v _ γ' Bs hall hts _).
    intros i. refine (trans (hγp i) _). unfold penv, ptel. rw emt. reflexivity.
Qed.

(** Run 173: the conversion oracle extended by the capture comparison of
    [ModelNestedCapNok] (δ / β / deep up-strip / certified instance
    comparison); [c = false] is the old oracle. *)
Definition born_nos (c : bool) ue (D : list term) (t t' : term) : bool :=
  born_nosw (ftf rest kn tg md) rest tg md c ue D t t'.

Lemma born_hk_noks {hpxs : NestedMvpIContainer.mvp_px_sound hxf} c ue (hue : mvp_ue_ok ue (global_levels univs)) :
  forall g0, realized_env_model Σr g0 -> realized_env_model Σt (block_step g0 tg mt) ->
  let gt := block_step g0 tg mt in let g' := tau_target_genv_at gt tg mt caps in
  forall φ v, satisfies v (global_ext_constraints (Σt, φ)) ->
  forall Bs, #|Bs| = #|md.(ind_params)| -> pars_fit gt mt (subst_instance_valuation [] v) Bs ->
  forall (k : mvp_key) D γ t t',
  (forall i B, nth_error D i = Some B -> mvp_wfc 0 B = true -> γ i ∈ interp g' (subst_instance_valuation [] v) junk B) ->
  (forall i, γ (#|D| + i) ≡ penv gt (subst_instance_valuation [] v) mt Bs i) ->
  born_nos c ue D t t' = true ->
  interp g' (subst_instance_valuation [] v) γ t ≡ interp g' (subst_instance_valuation [] v) γ t'.
Proof.
  intros g0 m0 m gt g' φ v valid Bs Bsl fit k D γ t t' mem hP h.
  rw /born_nos /born_nosw in h.
  destruct (mvp_nokdb _ _ _ D t t') eqn:h0.
  { exact (born_hk_nok g0 m0 m φ v valid Bs Bsl fit k D γ t t' mem hP h0). }
  destruct c; [|discriminate]. cbn [orb] in h.
  refine (born_capnok_or_sound Σt hup gt m φ v valid ue hue rest _ g' _ _ _ γ _ _ t t' h).
  - intros kd hkd. right. exact hkd.
  - intros Ii u w l hs. cbn [g' tau_target_genv_at g_ind].
    destruct (inductive_mind Ii == tg) eqn:e; [|reflexivity].
    apply eqb_eq in e. exfalso. move: hs. rw e.
    by rw (proj1 (fresh_global_iff_lookup_global_None tg rest) ftg).
  - intros c0 u cb bd γ0 hl hb hf.
    assert (dc : declared_constant Σt c0 cb).
    { rw /declared_constant /=. right. exact (lookup_global_In rest c0 _ hl). }
    destruct (rm_body _ _ m c0 cb bd u (subst_instance_valuation [] v) γ0 dc hb) as [e].
    exact (trans e (sym (tau_free_interp gt tg mt caps [] v 0 _ γ0 hf))).
  - intros Y x A hx.
    exact (born_hk_xoks true ue hue g0 m0 m φ v valid k [] Y γ x A
      (fun _ i B e => ltac:(destruct i; discriminate)) hx).
Qed.

(** Decidable discharges of the key-wise oracle facts of [born_kbx_tau]
    ([hnd], [hk_decl], [hk_inst], [hk_free], [hk_caps]), for any table [T]. *)
Fixpoint born_knodupb (l : list mvp_key) : bool :=
  match l with [] => true | k :: l => negb (existsb (fun k' => k == k') l) && born_knodupb l end.

Lemma born_knodupb_sound l : born_knodupb l = true -> NoDup l.
Proof.
 induction l as [|k l IH]; cbn; [constructor|].
 move=> /andP [hn hl]. constructor; [|exact (IH hl)].
 intros hin. move/negP: hn; apply. apply existsb_exists; exists k; split; [exact hin|apply eqb_refl].
Qed.

Lemma born_hk_decl (T : mvp_btab) : forall k cmd, In k (mvp_bkeys T) -> mvp_container rest k = Some cmd ->
  container_decl_z Σt k.1.1 cmd.
Proof.
 intros k cmd _. rw /mvp_container.
 destruct (lookup_global rest k.1.1) as [[|c]|] eqn:e; try discriminate.
 move=> [= <-].
 have hd : declared_minductive Σt k.1.1 c.
 { rw /declared_minductive /=. right. exact (FreshNameInvariance.lookup_global_In _ _ _ e). }
 (* run 196 (A1r): the guarded image is the zeta image of the declared block *)
 destruct (NestedMvpZeta.mvp_zeta_gd_spec k.1.1 c) as [-> | [_ [hok hz]]]; [left; exact hd|].
 right. exists c. split; [exact hd|split; [exact (NestedMvpZeta.zt_block_recarg_okb_spec _ _ hok)|exact hz]].
Qed.

Definition born_kinstb (T : mvp_btab) : bool :=
  forallb (fun k => match mvp_container rest k with
    | Some cmd => match cmd.(ind_universes) with
      | Monomorphic_ctx => match k.1.2 with [] => true | _ => false end
      | Polymorphic_ctx c =>
        forallb (fun l => LevelSet.subset (Universe.levels l) (global_levels univs)) k.1.2 &&
        (#|k.1.2| =? #|c.1|) && UnivConstraintSet.is_empty c.2 end
    | None => true end) (mvp_bkeys T).

Lemma born_hk_inst (T : mvp_btab) : born_kinstb T = true -> forall φ k cmd, In k (mvp_bkeys T) -> mvp_container rest k = Some cmd ->
  consistent_instance_ext (Σt, φ) cmd.(ind_universes) k.1.2.
Proof.
 move=> /forallb_forall h φ k cmd hk e. move: (h k hk). rw e.
 destruct (ind_universes cmd) as [|c].
 - destruct (k.1.2); [|discriminate]. intros _. reflexivity.
 - move=> /andP [/andP [hl hn] he]. cbn. split; [|split].
   + eapply forallb_impl; [|exact hl]. intros l _ hs.
     apply LevelSet.subset_spec. intros x hx. apply LevelSet.union_spec. right.
     move: hs => /LevelSet.subset_spec hs. exact (hs x hx).
   + apply Nat.eqb_eq. exact hn.
   + intros v _ x hx. apply PCUICUnivSubstitutionConv.In_subst_instance_cstrs in hx as (c' & _ & hc').
     move: he => /UnivConstraintSet.is_empty_spec he. destruct (he c' hc').
Qed.

Definition born_kfreeb (T : mvp_btab) : bool :=
  forallb (fun k => forallb (tau_free tg 0) (map nb_type (mvp_bcaps T k))) (mvp_bkeys T).

Lemma born_hk_free (T : mvp_btab) : born_kfreeb T = true -> forall k cmd, In k (mvp_bkeys T) -> mvp_container rest k = Some cmd ->
  forallb (tau_free tg 0) (map nb_type (mvp_bcaps T k)) = true.
Proof. move=> /forallb_forall h k cmd hk _. exact (h k hk). Qed.

Definition born_kcapsb (T : mvp_btab) : bool :=
  forallb (fun k => match mvp_container rest k with
    | Some cmd => forallb (fun j => caps j =? #|mvp_bcaps T k|) (BornDen.mvp_bcopy_idx rest md T k cmd)
    | None => true end) (mvp_bkeys T).

Lemma born_hk_caps (T : mvp_btab) : born_kcapsb T = true -> forall k cmd b j, In k (mvp_bkeys T) -> mvp_container rest k = Some cmd ->
  nth_error (BornDen.mvp_bcopy_idx rest md T k cmd) b = Some j -> caps j = #|mvp_bcaps T k|.
Proof.
 move=> /forallb_forall h k cmd b j hk e hb. move: (h k hk). rw e => /forallb_forall hj.
 apply Nat.eqb_eq, hj. exact (nth_error_In _ _ hb).
Qed.

Definition born_kcub (T : mvp_btab) : bool :=
  forallb (fun k => match mvp_container rest k with Some _ => closedu_instance 0 k.1.2 | None => true end) (mvp_bkeys T).

Lemma born_hcu (T : mvp_btab) : born_kcub T = true -> forall k cmd, In k (mvp_bkeys T) -> mvp_container rest k = Some cmd ->
  closedu_instance 0 k.1.2.
Proof. move=> /forallb_forall h k cmd hk e. move: (h k hk). rw e. exact. Qed.

(** The key-wise checks in one boolean (without [caps], which is a parameter of the field). *)
Definition born_kfactsb (T : mvp_btab) : bool :=
  born_knodupb (mvp_bkeys T) && born_kinstb T && born_kfreeb T && born_kcub T.

Lemma born_kfactsb_nd T : born_kfactsb T = true -> born_knodupb (mvp_bkeys T) = true.
Proof. rw /born_kfactsb. move=> /andP [/andP [/andP [h _] _] _]. exact h. Qed.
Lemma born_kfactsb_inst T : born_kfactsb T = true -> born_kinstb T = true.
Proof. rw /born_kfactsb. move=> /andP [/andP [/andP [_ h] _] _]. exact h. Qed.
Lemma born_kfactsb_free T : born_kfactsb T = true -> born_kfreeb T = true.
Proof. rw /born_kfactsb. move=> /andP [/andP [_ h] _]. exact h. Qed.
Lemma born_kfactsb_cu T : born_kfactsb T = true -> born_kcub T = true.
Proof. rw /born_kfactsb. move=> /andP [_ h]. exact h. Qed.

(** [born_kbx_tau] at the typed oracles, with [hnd], [hrdok], [hk_xok],
    [hk_nok], [hk_decl], [hk_inst], [hk_free], [hk_caps] and [hcu]
    discharged (by [born_kfactsb], [born_kcapsb] and the oracle
    soundness).  Left: [hokb] at these oracles, [hk_args] and the
    structural context of [born_kbx_tau]. *)
Definition born_kbx_tau_orcxk (Tf : mvp_btab) kpm hkpm no hno xo hxo md' hX hpre hok fkn ci fok bnd idx pnoc gnoc cls clt nop udecl hnov
  hsort src_asm bnone bnoc hw0 blk wd hold hcok hccl hdeps hd1 rdf dk rk
  (hkf : born_kfactsb Tf = true) (hkc : born_kcapsb Tf = true) hokb Pk hk_pnb hk_pm hk_args
  md1 hu hrest hud hon hnc hz ne mono' hnov' cl1 clA cl1' clo g0 m0 m :=
  let hkf' := hkf in
  @born_kbx_tau_t orc hxf cf sb ftf ft2f univs retro rest kn md' X caps hup hX hpre Tf hok wfr fkn
    sht mono nopi ci fok bnd idx pnoc gnoc cls clt nop udecl hnov hsort src_asm bnone bnoc hw0
    blk wd hold hcok hccl hdeps hd1
    (born_hcu Tf (born_kfactsb_cu _ hkf'))
    xo no
    rdf (BornDen.born_rdalt Σt tg mt Tf xo no rdf) dk rk
    (born_knodupb_sound _ (born_kfactsb_nd _ hkf'))
    kpm hkpm hokb (fun k fd q tc h => h) hxo hno (born_hk_decl Tf)
    (born_hk_inst Tf (born_kfactsb_inst _ hkf'))
    (born_hk_free Tf (born_kfactsb_free _ hkf')) Pk hk_pnb hk_pm hk_args (born_hk_caps Tf hkc)
    md1 hu hrest hud hon hnc hz ne mono' hnov' cl1 clA cl1' clo g0 m0 m.

(** Run 236: with the joint component ([born_aliasg]). *)
Definition born_kbx_tau_orcxkg (Tf : mvp_btab) kpm hkpm no hno xo hxo md' hX hpre hok fkn ci fok bnd idx pnoc gnoc cls clt nop udecl hnov
  hsort src_asm bnone bnoc hw0 blk wd hold hcok hccl hdeps hd1 rdf dk rk
  (hkf : born_kfactsb Tf = true) (hkc : born_kcapsb Tf = true) hokb Pk hk_pnb hk_pm hk_args
  md1 hu hrest hud hon hnc hz ne mono' hnov' cl1 clA cl1' clo g0 m0 m :=
  let hkf' := hkf in
  @born_kbx_tau_tg orc hxf cf sb ftf ft2f univs retro rest kn md' X caps hup hX hpre Tf hok wfr fkn
    sht mono nopi ci fok bnd idx pnoc gnoc cls clt nop udecl hnov hsort src_asm bnone bnoc hw0
    blk wd hold hcok hccl hdeps hd1
    (born_hcu Tf (born_kfactsb_cu _ hkf'))
    xo no
    rdf (BornDen.born_rdalt Σt tg mt Tf xo no rdf) dk rk
    (born_knodupb_sound _ (born_kfactsb_nd _ hkf'))
    kpm hkpm hokb (fun k fd q tc h => h) hxo hno (born_hk_decl Tf)
    (born_hk_inst Tf (born_kfactsb_inst _ hkf'))
    (born_hk_free Tf (born_kfactsb_free _ hkf')) Pk hk_pnb hk_pm hk_args (born_hk_caps Tf hkc)
    md1 hu hrest hud hon hnc hz ne mono' hnov' cl1 clA cl1' clo g0 m0 m.

(** Run 187: [born_kbx_tau_orcxk] is generalised over the capture
    permutation [kpm] of the key check (run 166); the old name is the
    identity instance [kpm := fun _ => None]. *)
Definition born_kbx_tau_orcxn (Tf : mvp_btab) :=
  born_kbx_tau_orcxk Tf (fun _ => None) (fun _ _ => eq_refl).

(** Run 173: the old statement, at the old conversion oracle. *)
Definition born_kbx_tau_orcxt (Tf : mvp_btab) :=
  born_kbx_tau_orcxn Tf (fun _ => mvp_nokdb (ft := ftf rest kn tg md) rest tg md) born_hk_nok.

(** Run 147: the old statement, at the gate's born table. *)
Definition born_kbx_tau_orcx := born_kbx_tau_orcxt B.(bsh_T).


(** Run 145: the run 144 [hk_args] (TauSource arms only) as the
    [Pk := born_pk_none] instance of the generalised one. *)
Lemma born_hk_args_none_t (T : mvp_btab) (hk_args : forall φ k cmd, In k (mvp_bkeys T) -> mvp_container rest k = Some cmd ->
  exists ue, mvp_ue_ok ue (global_ext_levels (Σt, φ)) /\
    tau_key_args Σt tg mt φ #|mvp_bcaps T k| (map nb_type (mvp_bcaps T k)) ue k.1.2 k.2
      (List.rev cmd.(ind_params))) :
  forall φ k cmd, In k (mvp_bkeys T) -> mvp_container rest k = Some cmd ->
  exists ue, mvp_ue_ok ue (global_ext_levels (Σt, φ)) /\
    BornPk.born_kargs Σt tg mt φ #|mvp_bcaps T k| (map nb_type (mvp_bcaps T k)) ue
      BornPk.born_pk_none k.1.2 k.2 (List.rev cmd.(ind_params)).
Proof.
  intros φ k cmd hi hc. destruct (hk_args φ k cmd hi hc) as (ue & hue & h).
  exists ue. split; [exact hue|exact (BornPk.born_kargs_of_key_args _ _ _ _ _ _ _ _ _ _ _ h)].
Qed.

Definition born_hk_args_none := born_hk_args_none_t B.(bsh_T).

(** The old statement: [born_kbx_tau_orcx] at the gate oracle. *)
Definition born_kbx_tau_orc ue hue md' hX hpre hok fkn ci fok bnd idx pnoc gnoc cls clt nop udecl hnov
  hsort src_asm bnone bnoc hw0 blk wd hold hcok hccl hdeps hd1 rdf dk rk
  (hkf : born_kfactsb B.(bsh_T) = true) (hkc : born_kcapsb B.(bsh_T) = true) hokb hk_args
  md1 hu hrest hud hon hnc hz ne mono' hnov' cl1 clA cl1' clo g0 m0 m :=
  born_kbx_tau_orcx (fun _ => mvp_beta_xokw ue rest) (born_hk_xok ue hue) md' hX hpre hok fkn ci fok bnd idx pnoc gnoc cls clt nop udecl hnov
    hsort src_asm bnone bnoc hw0 blk wd hold hcok hccl hdeps hd1 rdf dk rk hkf hkc hokb
    (fun _ _ => BornPk.born_pk_none) (fun _ _ => BornPk.born_pk_none_nb)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => BornPk.born_pk_none_ok _ _ _ _ _ _ _ _ _) (born_hk_args_none hk_args)
    md1 hu hrest hud hon hnc hz ne mono' hnov' cl1 clA cl1' clo g0 m0 m.

End BornOrc.
End ModelNestedBornOrc.
