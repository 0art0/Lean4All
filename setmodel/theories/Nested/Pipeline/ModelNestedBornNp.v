(* Distributed under the terms of the MIT license. *)
(** * Run 141 (L6c): the A′ link on the born block
    Top of the linear model chain (born on np on BornPass/Env), see
    [design/R141-L6c.md].  Nothing here is used by a gate.  No axiom, no
    admitted statement. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.SetModel Require Import SetTheory SetLogic.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import NestedFixedPoint ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive ModelTelescope ModelRealizedEnvironment.
From MetaRocq.SetModel Require Import NestedMutualDeclarations ModelNestedGenv SupportedNestedSpec NestedMutualSyntax.
From MetaRocq.SetModel Require Import NestedMvpInfer NestedMvpIContainer NestedMvpCompile NestedMvpTarget NestedMvpNonUniform.
From MetaRocq.SetModel Require Import NestedMvpNpCapSyn NestedMvpNpCapSynIx NestedMvpShare NestedMvpShareIx NestedMvpBorn.
From MetaRocq.SetModel Require Import NestedMvpCompileIx NestedMvpIContainerIx NestedMvpOrigIxChecks NestedMvpShareIx NestedMvpBornNoInner.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx.NestedMvpBornTwinsIx.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelGenericBlockRealization ModelNestedTauNewIndG ModelNestedNewInd ModelNestedIndexedRealization.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedTauNewIndG.ModelNestedFieldOkG.
From MetaRocq.SetModel Require Import ModelNestedTau ModelNestedTauCopy ModelNestedTauGenv ModelNestedTauCorr NestedMvpXOracle ModelNestedTauNp.
From MetaRocq.SetModel Require Import ModelNestedBornBlock.

Set Default Goal Selector "!".

Module ModelNestedBornNp (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornBlock.ModelNestedBornBlock Z C.
Import L. Import Tau. Import TauCopy. Import TauGenv. Import TauCorr.
Import TauGenvNp. Import TauParNp. Import TauIdxNp. Import TauCapNp. Import TauCapNpC.
Import TauNiBlockNp. Import TauCorrNp. Import TauCorrNpU. Import TauNpSyn. Import TauNpCompile.
Import TauSource. Import BornTau. Import BornCorrR. Import BornHcorr. Import BornBlock.

Module BornNp.

(** ** The np step on the born block

    [X] is the (non-uniform) pre-environment block, [md = mvp_np_md X] its
    uniform reading, laid out by the born layout as [mt].  The uniform born
    correspondence [born_hu] (with the copy realization [born_block_hreal])
    is the [hu] premise of [np_corr_of_uniform]; the captured-context facts
    come from the shape of the born constructors over [mvp_np_ctor]
    ([NestedMvpNpCapSynIx]). *)
Section BornNpStep.
Context {orc : NestedMvpInfer.mvp_orc} {ft : NestedMvpCompile.mvp_ftab} {hxf : NestedMvpIContainer.mvp_hxf}.
Context {cf : checker_flags} (univs : ContextSet.t) (retro : Retroknowledge.t)
  (rest : global_declarations) (kn : kername) (X : mutual_inductive_body) (g0 gt : genv) (caps : nat -> nat).
Context {hup : NestedMvpInfer.mvp_up_sound univs.2}.
Context {hpxs : NestedMvpIContainer.mvp_px_sound hxf}.
Let tg := mvp_target_name rest kn.
Let md := mvp_np_md X.
Let gsrc := mvp_np_gs X.
Context (hok : mvp_np_okbw X = true).
Context (mt : mutual_inductive_body)
  (mt_params : mt.(ind_params) = nested_binders_context (mvp_params md))
  (mt_npars : mt.(ind_npars) = #|md.(ind_params)|)
  (mt_univ : mt.(ind_universes) = md.(ind_universes)).
Context (ik keys : list mvp_key) (tbl : NestedMvpShare.mvp_ctab) (Tf : mvp_btab)
  (eik : ik = mvp_inner_keys_ix rest kn tg md) (ekeys : keys = mvp_keys_k_ix rest kn tg md ik)
  (born_mt_orig : forall j b, nth_error md.(ind_bodies) j = Some b ->
     nth_error mt.(ind_bodies) j = Some (born_bv tg rest kn md ik keys tbl j b)).
Context (btof : nat -> one_inductive_body)
  (hbtof : forall j b, nth_error md.(ind_bodies) j = Some b -> btof j = born_bv tg rest kn md ik keys tbl j b).
Let Σt := mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro.
Let Σr := mk_global_env univs rest retro.
Let Σc := mk_global_env univs ((kn, InductiveDecl X) :: rest) retro.
Let gn := nested_tau_step_at_np g0 gt kn tg mt X caps.
Let wv v := subst_instance_valuation [] v.
Context (modeled : realized_env_model Σt gt) (hg0 : genv_ok g0) (hgt : genv_ok gt)
  (tgof : genv_target_of tg g0 gt)
  (wfr : wf Σr) (modeled0 : realized_env_model Σr g0)
  (fkn : fresh_global kn rest)
  (sht : iblock_shape mt xpredT)
  (mono : X.(ind_universes) = Monomorphic_ctx)
  (nopi : tau_nopib tg mt xpredT = true)
  (ci : forall j, j < #|X.(ind_bodies)| -> caps j = #|gsrc|)
  (fok : mvp_fields_okb_g (mvp_iocc_ix rest kn) kn tg md)
  (bnd : mvp_bounded_okb kn md) (idx : mvp_indices_okb kn tg md)
  (pnoc : forall d, In d md.(ind_params) -> no_ind_occ kn d.(decl_type) /\ no_ind_occ tg d.(decl_type))
  (gnoc : forall d, In d gsrc -> no_ind_occ kn d.(decl_type) /\ no_ind_occ tg d.(decl_type))
  (cls : closedu_mindb X) (clt : closedu_mindb mt) (nop : no_projsb X)
  (udecl : on_udecl univs X.(ind_universes))
  (hnov : X.(ind_variance) = None)
  (hsort : forall j bj, nth_error X.(ind_bodies) j = Some bj -> Sort.is_propositional bj.(ind_sort) = false)
  (src_asm : forall j bj k c, nth_error X.(ind_bodies) j = Some bj -> nth_error bj.(ind_ctors) k = Some c ->
     forallb is_assumption c.(cstr_args))
  (bnone : forall j bj, nth_error X.(ind_bodies) j = Some bj -> Forall (fun d => d.(decl_body) = None) bj.(ind_indices))
  (bnoc : forall j bj, nth_error X.(ind_bodies) j = Some bj ->
    forall d, In d bj.(ind_indices) -> no_ind_occ kn d.(decl_type) /\ no_ind_occ tg d.(decl_type))
  (hw0 : forall j b', nth_error md.(ind_bodies) j = Some b' ->
     Forall (fun c => Forall (fun d => wfmi (fun c => negb (kn == c)) d.(decl_type)) (List.rev c.(cstr_args)) /\
       forallb (wfmi (fun c => negb (kn == c))) c.(cstr_indices)) b'.(ind_ctors)).
Context (blk : tau_block_okb tg mt) (wd : bool)
  (hold : mvp_born_oldkeyb_ix rest kn tg md Tf) (hcok : mvp_caps_ok_ix rest kn tg md ik)
  (hccl : mvp_caps_closed_ix rest kn tg md ik) (hdeps : mvp_deps_gokb_ix rest kn tg md ik wd)
  (hd1 : mvp_innerd1_ix rest kn tg md ik).
Hypothesis hcu : forall k cmd, In k (mvp_bkeys Tf) -> mvp_container rest k = Some cmd -> closedu_instance 0 k.1.2.
Context (xokf : mvp_key -> list term -> term -> term -> term -> bool)
  (nokf : mvp_key -> list term -> term -> term -> bool)
  (rdf : mvp_key -> nat -> term -> term) (rdok : mvp_key -> list term -> nat -> term -> bool)
  (dk : mvp_key) (rk : BornDen.born_K Tf -> nat).
Hypothesis hnd : NoDup (mvp_bkeys Tf).
(** Run 166: the capture permutation proposed for the keys; identity on
    the keys of the top translation ([keys]). *)
Context (kpm : mvp_key -> option (list nat)).
Hypothesis hkpm : forall k, In k keys -> BornPermDen.born_ppm Tf kpm k = None.
Hypothesis hokb : BornDen.born_keys_okb Σt tg mt rest md Tf xokf nokf rdf rdok dk kpm rk = true.
Hypothesis hrdok : forall k fd q tc, rdok k fd q tc = true -> BornDen.born_rdalt Σt tg mt Tf xokf nokf rdf k fd q tc = true.
Let g' := tau_target_genv_at gt tg mt caps.
Hypothesis hk_xok : forall φ v, satisfies v (global_ext_constraints (Σt, φ)) ->
  forall k D X γ x A,
  (mvp_is_app X = true -> forall i B, nth_error D i = Some B -> mvp_wfu 0 B = true ->
     γ i ∈ interp g' (subst_instance_valuation [] v) junk B) ->
  xokf k D X x A = true -> interp g' (subst_instance_valuation [] v) γ x ∈ interp g' (subst_instance_valuation [] v) γ A.
Hypothesis hk_nok : forall φ v, satisfies v (global_ext_constraints (Σt, φ)) ->
  forall Bs, #|Bs| = #|md.(ind_params)| -> pars_fit gt mt (subst_instance_valuation [] v) Bs ->
  forall k D γ t t',
  (forall i B, nth_error D i = Some B -> mvp_wfc 0 B = true -> γ i ∈ interp g' (subst_instance_valuation [] v) junk B) ->
  (forall i, γ (#|D| + i) ≡ penv gt (subst_instance_valuation [] v) mt Bs i) ->
  nokf k D t t' = true -> interp g' (subst_instance_valuation [] v) γ t ≡ interp g' (subst_instance_valuation [] v) γ t'.
Hypothesis hk_decl : forall k cmd, In k (mvp_bkeys Tf) -> mvp_container rest k = Some cmd ->
  container_decl_z Σt k.1.1 cmd.
Hypothesis hk_inst : forall φ k cmd, In k (mvp_bkeys Tf) -> mvp_container rest k = Some cmd ->
  consistent_instance_ext (Σt, φ) cmd.(ind_universes) k.1.2.
Hypothesis hk_free : forall k cmd, In k (mvp_bkeys Tf) -> mvp_container rest k = Some cmd ->
  forallb (tau_free tg 0) (map nb_type (mvp_bcaps Tf k)) = true.
(** Run 145: extra per-key argument predicate [Pk] (see [BornPk]). *)
Context (Pk : universes_decl -> mvp_key -> Instance.t -> term -> context_decl -> Prop).
Hypothesis hk_pnb : forall φ k, BornPk.born_pk_nb (Pk φ k).
Hypothesis hk_pm : forall φ v, satisfies v (global_ext_constraints (Σt, φ)) ->
  forall Bs, #|Bs| = #|md.(ind_params)| -> pars_fit gt mt (subst_instance_valuation [] v) Bs ->
  forall k cmd, In k (mvp_bkeys Tf) -> mvp_container rest k = Some cmd ->
  BornPk.born_pk_ok gt tg mt caps v [] Bs #|mvp_bcaps Tf k| (map nb_type (mvp_bcaps Tf k)) (Pk φ k).
Hypothesis hk_args : forall φ k cmd, In k (mvp_bkeys Tf) -> mvp_container rest k = Some cmd ->
  exists ue, mvp_ue_ok ue (global_ext_levels (Σt, φ)) /\
    BornPk.born_kargs Σt tg mt φ #|mvp_bcaps Tf k| (map nb_type (mvp_bcaps Tf k)) ue (Pk φ k) k.1.2 k.2 (List.rev cmd.(ind_params)).
Hypothesis hk_caps : forall k cmd b j, In k (mvp_bkeys Tf) -> mvp_container rest k = Some cmd ->
  nth_error (BornDen.mvp_bcopy_idx rest md Tf k cmd) b = Some j -> caps j = #|mvp_bcaps Tf k|.

Lemma bn_mono : md.(ind_universes) = Monomorphic_ctx.
Proof. rw /md np_md0_univ. exact mono. Qed.

Lemma bn_hpa : forallb is_assumption md.(ind_params).
Proof. exact (np_md0_asm X hok). Qed.

Lemma bn_hnp : md.(ind_npars) = #|md.(ind_params)|.
Proof. exact (np_md0_npars X hok). Qed.

Lemma bn_nth j bj : nth_error X.(ind_bodies) j = Some bj -> nth_error md.(ind_bodies) j = Some (mvp_np_body gsrc bj).
Proof. intros hj. rw /md np_md0_raw //= nth_error_map hj. reflexivity. Qed.

Lemma bn_len : #|md.(ind_bodies)| = #|X.(ind_bodies)|.
Proof. exact (np_md_bodies_length X). Qed.

Lemma bn_hbt j bj : nth_error X.(ind_bodies) j = Some bj -> nth_error mt.(ind_bodies) j = Some (btof j).
Proof. intros hj. rw (hbtof j _ (bn_nth j bj hj)). exact (born_mt_orig j _ (bn_nth j bj hj)). Qed.

Lemma bn_hptel : mt.(ind_params) = md.(ind_params).
Proof. rw mt_params /mvp_params. exact (np_binders_context _ bn_hpa). Qed.

Lemma bn_hnpt : #|md.(ind_params)| = mt.(ind_npars).
Proof. by rw mt_npars. Qed.

Lemma bn_hmtp : context_assumptions mt.(ind_params) = mt.(ind_npars).
Proof. rw bn_hptel mt_npars. exact (np_ca_asm _ bn_hpa). Qed.

Lemma bn_hnp' : X.(ind_npars) = mt.(ind_npars) + #|gsrc|.
Proof. rw mt_npars. exact (np_npars_split X hok). Qed.

Lemma bn_mt_mono : mt.(ind_universes) = Monomorphic_ctx.
Proof. rw mt_univ. exact bn_mono. Qed.

Lemma bn_declared_t : declared_minductive Σt tg mt.
Proof. rw /declared_minductive /lookup_env /=. now left. Qed.

Lemma bn_gnoc_kn : forall d, In d gsrc -> no_ind_occ kn d.(decl_type).
Proof. intros d hd. exact (proj1 (gnoc d hd)). Qed.

Let u := mvp_instance md.
Let o := #|md.(ind_bodies)|.
Let params := mvp_params md.
Let Cap := np_map_types (nested_map_names (mvp_rename kn tg)) (List.rev gsrc).

Lemma bn_hp : #|params| = mvp_npars md.
Proof. by rw /params /mvp_params /mvp_npars List.length_rev length_map. Qed.

Lemma bn_hcap : mvp_np_cap kn tg md gsrc tg u o = Cap.
Proof. exact (np_cap_ren kn tg md gsrc u o gnoc). Qed.

Lemma bn_hct j bj : nth_error X.(ind_bodies) j = Some bj ->
  forall k t, nth_error (btof j).(ind_ctors) k = Some t ->
  exists c, t = mvp_np_tctor_ix rest kn tg md ik keys tbl gsrc tg u o params j bj.(ind_sort) c.
Proof.
  intros hj k t ht. rw (hbtof j _ (bn_nth j bj hj)) born_bv_ctors /= nth_error_map nth_error_map in ht.
  destruct (nth_error bj.(ind_ctors) k) as [c|]; cbn in ht; [|discriminate].
  injection ht as <-. exists c. reflexivity.
Qed.

Lemma bn_bt_sort j bj : nth_error X.(ind_bodies) j = Some bj -> (btof j).(ind_sort) = bj.(ind_sort).
Proof. intros hj. rw (hbtof j _ (bn_nth j bj hj)). reflexivity. Qed.

Lemma bn_hrel j bj : nth_error X.(ind_bodies) j = Some bj -> (btof j).(ind_relevance) = bj.(ind_relevance).
Proof. intros hj. rw (hbtof j _ (bn_nth j bj hj)). reflexivity. Qed.

Lemma bn_bt_inf j bj : nth_error X.(ind_bodies) j = Some bj -> ind_informative (btof j).
Proof. intros hj. rw (hbtof j _ (bn_nth j bj hj)). right. cbn. discriminate. Qed.

Lemma bn_bt_ctors j bj : nth_error X.(ind_bodies) j = Some bj -> #|(btof j).(ind_ctors)| = #|bj.(ind_ctors)|.
Proof. intros hj. rw (hbtof j _ (bn_nth j bj hj)) born_bv_ctors /= !length_map. reflexivity. Qed.

Lemma bn_cap_none : Forall (fun d => d.(decl_body) = None) Cap.
Proof. rw -bn_hcap. exact (mvp_np_cap_none kn tg md gsrc tg u o). Qed.

Lemma bn_cap_length : #|Cap| = #|gsrc|.
Proof. rw -bn_hcap. exact (mvp_np_cap_length kn tg md gsrc tg u o). Qed.

Lemma bn_Cap_fixed : forall q d, nth_error Cap q = Some d ->
  classify_ifield tg xpredT (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q + 0) d.(decl_type) = ik_fixed.
Proof.
  rw -bn_hcap. apply Cap_fixed_of_noocc. apply (mvp_np_cap_noocc kn tg md gsrc tg u o).
  intros d hd. destruct (gnoc d hd) as [h1 h2]. exact (no_ind_occ_mvp_rename_target kn tg _ h1 h2).
Qed.

Lemma bn_cap_shape j bj : nth_error X.(ind_bodies) j = Some bj ->
  forall k t, nth_error (btof j).(ind_ctors) k = Some t -> firstn #|gsrc| (List.rev t.(cstr_args)) = Cap.
Proof.
  intros hj k t ht. rw -bn_hcap. destruct (bn_hct j bj hj k t ht) as [c ->].
  exact (mvp_np_ix_cap_shape rest kn tg md ik keys tbl gsrc bn_gnoc_kn tg u o params j _ c).
Qed.

Lemma bn_bt_le j bj : nth_error X.(ind_bodies) j = Some bj ->
  forall k t, nth_error (btof j).(ind_ctors) k = Some t -> #|gsrc| <= #|t.(cstr_args)|.
Proof.
  intros hj k t ht. destruct (bn_hct j bj hj k t ht) as [c ->].
  rw (mvp_np_tctor_ix_args_length rest kn tg md ik keys tbl gsrc bn_gnoc_kn tg u o params j _ c). lia.
Qed.

Lemma bn_bt_shape j bj : nth_error X.(ind_bodies) j = Some bj ->
  forall k t, nth_error (btof j).(ind_ctors) k = Some t -> #|Cap| <= #|t.(cstr_args)| ->
  context_assumptions t.(cstr_args) = #|t.(cstr_args)|.
Proof.
  intros hj k t ht _. destruct (bn_hct j bj hj k t ht) as [c ->].
  apply ca_assumptions. rw -forallb_rev.
  exact (mvp_np_tctor_ix_assum rest kn tg md ik keys tbl gsrc tg u o params j _ c).
Qed.

Lemma bn_capix j bj : nth_error X.(ind_bodies) j = Some bj ->
  forall k t, nth_error (btof j).(ind_ctors) k = Some t ->
  firstn #|gsrc| t.(cstr_indices) = to_extended_list_k (List.rev Cap) (#|t.(cstr_args)| - #|gsrc|).
Proof.
  intros hj k t ht. rw -bn_hcap. destruct (bn_hct j bj hj k t ht) as [c ->].
  exact (mvp_np_ix_capix rest kn tg md ik keys tbl gsrc (np_gs_asm X hok) bn_gnoc_kn tg u o params j _ bn_hp c).
Qed.

Lemma bn_capix_val v j bj : nth_error X.(ind_bodies) j = Some bj ->
  forall Bs k t, nth_error (btof j).(ind_ctors) k = Some t -> forall gv rv, #|gv| = #|gsrc| ->
  map (interp gt (wv v) (tenv gt (wv v) (skipn #|gsrc| (List.rev t.(cstr_args))) (tenv gt (wv v) Cap (penv gt (wv v) mt Bs) gv) rv))
    (firstn #|gsrc| t.(cstr_indices)) ≡ gv.
Proof.
  intros hj Bs k t ht gv rv hl.
  apply capix_val_of_rels; [exact bn_cap_none|exact bn_cap_length|exact hl| |exact (bn_bt_le j bj hj k t ht)].
  exact (bn_capix j bj hj k t ht).
Qed.

Lemma bn_idx_len j bj : nth_error X.(ind_bodies) j = Some bj ->
  forall k t, nth_error (btof j).(ind_ctors) k = Some t -> #|gsrc| <= #|t.(cstr_indices)|.
Proof.
  intros hj k t ht. have h := bn_capix j bj hj k t ht.
  have hl := f_equal (@List.length _) h. rw length_firstn /to_extended_list_k reln_len_asm in hl.
  - rw forallb_rev. apply forallb_forall. intros d hd.
    have := proj1 (Forall_forall _ _) bn_cap_none d hd. destruct d as [na [b|] ty]; cbn; [discriminate|reflexivity].
  - rw /= List.length_rev bn_cap_length in hl. rw -{1}hl. apply Nat.le_min_r.
Qed.

Lemma bn_hCt j bj : nth_error X.(ind_bodies) j = Some bj ->
  Forall (fun t => firstn #|gsrc| (List.rev t.(cstr_args)) = Cap /\ #|gsrc| <= #|t.(cstr_indices)|) (btof j).(ind_ctors).
Proof.
  intros hj. apply Forall_forall. intros t ht. destruct (In_nth_error _ _ ht) as [k hk].
  split; [exact (bn_cap_shape j bj hj k t hk)|exact (bn_idx_len j bj hj k t hk)].
Qed.

Lemma bn_hA0 : mt.(ind_npars) = #|(mvp_np_md X).(ind_params)|.
Proof. exact mt_npars. Qed.

Definition bn_hreal := @born_block_hreal _ _ univs retro rest kn md gt caps hup mt mt_npars mt_univ keys Tf modeled hgt wfr sht bn_mono nopi blk hcu
  xokf nokf rdf rdok dk rk hnd kpm hkpm hokb hrdok hk_xok hk_nok hk_decl hk_inst hk_free Pk hk_pnb hk_pm hk_args hk_caps.

Lemma bn_hu : forall φ v, satisfies v (global_ext_constraints (Σt, φ)) ->
  forall j b', nth_error (mvp_np_md X).(ind_bodies) j = Some b' ->
  forall Bs, #|Bs| = #|(mvp_np_md X).(ind_params)| -> pars_fit gt mt (wv v) Bs ->
  sctors_corr gt tg mt xpredT v [] caps Bs (nested_tau_step_at g0 gt kn tg mt caps #|X.(ind_bodies)|)
    (mvp_np_md X) [] Bs kn b'.(ind_ctors) (btof j).(ind_ctors).
Proof.
  intros φ v hv j b' hb Bs hl fit. rw (hbtof j b' hb) born_bv_ctors -bn_len.
  exact (born_hu univs retro rest kn md g0 gt caps mt mt_params mt_npars mt_univ ik keys tbl Tf eik ekeys born_mt_orig
    hgt tgof sht bn_mono nopi fok bnd idx bn_hpa bn_hnp blk wd hold hcok hccl hdeps hd1 hcu hk_free bn_hreal φ v hv j b' hb Bs hl fit).
Qed.

Lemma bn_rec j bj k c q dd Δd ind' u' args' s' : nth_error X.(ind_bodies) j = Some bj ->
  nth_error bj.(ind_ctors) k = Some c -> nth_error c.(cstr_args) q = Some dd ->
  PCUICInductiveRenaming.decompose_prods dd.(decl_type) Sort.sProp = (Δd, tInd ind' u' args', s') ->
  ind'.(inductive_mind) = kn -> u' = abstract_ind_instance X /\ ind'.(inductive_ind) < #|X.(ind_bodies)|.
Proof.
  intros hj hk hq hdec hm.
  have hb := nth_error_In _ _ (bn_nth j bj hj).
  have hc : In (mvp_np_ctor gsrc c) (mvp_np_body gsrc bj).(ind_ctors) by apply in_map; exact (nth_error_In _ _ hk).
  have hd : In dd (mvp_np_ctor gsrc c).(cstr_args) by apply in_or_app; left; exact (nth_error_In _ _ hq).
  have [hlt [_ hu']] := mvp_field_okb_g_rec _ kn tg md _ Δd ind' u' args' _ s' (mvp_iocc_ix_ihead rest kn)
    (mvp_fields_okb_g_at _ kn tg md _ _ dd fok hb hc hd) hdec hm.
  split; [|by rw -bn_len].
  rw hu' /mvp_instance /md np_md0_univ /abstract_ind_instance mono. reflexivity.
Qed.

Lemma bn_sshape j bj k c : nth_error X.(ind_bodies) j = Some bj -> nth_error bj.(ind_ctors) k = Some c ->
  Forall (fun d => d.(decl_body) = None) (List.rev c.(cstr_args)) /\ context_assumptions c.(cstr_args) = #|c.(cstr_args)|.
Proof.
  intros hj hk. have h := src_asm j bj k c hj hk.
  split; [exact (np_forall_none_rev _ h)|exact (np_ca_asm _ h)].
Qed.

Lemma bn_hpaX : forallb is_assumption (ptel X).
Proof. rw /ptel forallb_rev. exact (proj2 (proj2 (np_okbw_parts X hok))). Qed.

Lemma bn_pa' : Forall (fun d => d.(decl_body) = None) md.(ind_params).
Proof. exact (forall_asm_none _ bn_hpa). Qed.

Lemma bn_ga : Forall (fun d => d.(decl_body) = None) gsrc.
Proof. exact (forall_asm_none _ (np_gs_asm X hok)). Qed.

Definition bn_corr := np_corr_of_uniform univs retro rest kn tg X mt g0 gt caps gsrc btof Cap hok eq_refl bn_hA0
  bn_cap_none bn_cap_length bn_Cap_fixed bn_hCt hw0 bn_hu.

Theorem born_np_env_model_cons (clo : mvp_closedb (declared_name Σc) X) : realized_env_model Σc gn.
Proof.
  refine (@np_env_model_cons cf univs retro rest kn tg X md mt g0 gt caps #|gsrc| gsrc btof
    modeled hg0 hgt wfr modeled0 fkn sht bn_declared_t nopi mono bn_mt_mono cls clt nop hnov udecl
    (np_params_split X hok) (np_forall_none_rev _ bn_hpa) bn_hnpt eq_refl bn_hnp' bn_hmtp bn_hbt ci hsort bn_bt_sort bn_bt_inf bn_bt_ctors
    bn_sshape bn_hpaX clo
    (fun j bj k c q dd Δd ind' u' args' s' hj hk hq hdec hm => proj1 (bn_rec j bj k c q dd Δd ind' u' args' s' hj hk hq hdec hm))
    (fun j bj k c q dd Δd ind' u' args' s' hj hk hq hdec hm => proj2 (bn_rec j bj k c q dd Δd ind' u' args' s' hj hk hq hdec hm))
    bn_hrel Cap bn_cap_none bn_cap_length bn_Cap_fixed bn_cap_shape bn_bt_le bn_bt_shape
    bn_capix_val _ _ bn_corr _ _ _).
  - intros φ v _ As0 hl h.
    exact (np_fit_tr kn tg X md mt g0 gt caps tgof bn_hptel bn_pa' pnoc (wv v) As0 hl h).
  - intros φ v _ As0 Gs _ _ h.
    exact (np_gs_tr kn tg X md mt g0 gt caps gsrc Cap tgof bn_hptel bn_pa' pnoc bn_ga gnoc eq_refl (wv v) As0 Gs h).
  - intros φ v _ As0 hl h.
    exact (np_fit_bwd kn tg X md mt g0 gt caps tgof bn_hptel bn_hnpt bn_pa' pnoc (wv v) As0 hl h).
  - intros φ v _ As0 Gs _ _ h.
    exact (np_gs_bwd kn tg X md mt g0 gt caps gsrc Cap tgof bn_hptel bn_pa' pnoc bn_ga gnoc eq_refl (wv v) As0 Gs h).
  - intros φ v _ j bj hj As0 Gs Is hl hG _ _ h.
    have e : (btof j).(ind_indices) =
      (nested_declaration_body tg u o params j (mvp_original_body rest kn tg md (mvp_np_body gsrc bj))).(ind_indices).
    { rw (hbtof j _ (bn_nth j bj hj)). reflexivity. }
    rw e np_body_indices in h.
    exact (np_idx_tr kn tg X md mt g0 gt caps gsrc Cap tgof bn_hptel bn_hnpt bn_pa' pnoc bn_ga eq_refl (np_params_split X hok)
             (wv v) bj.(ind_indices) As0 Gs Is (bnone j bj hj) (bnoc j bj hj) hl hG h).
Qed.

(** HB for the pre-environment block [X] (L6c): a model of [(kn, X) :: rest]
    agreeing with [g0] off [kn]; run 169: its bodies are the τ-images of [mt]. *)
Theorem born_np_HB (clo : mvp_closedb (declared_name Σc) X) :
  ∑ g2 : genv, realized_env_model Σc g2 × Box (genv_agree (fun c => negb (kn == c)) g2 g0) ×
    (forall j u v a, j < #|X.(ind_bodies)| -> g2.(g_ind) (mkInd kn j) u v a = tau_ind gt tg mt caps j u v a).
Proof.
  exists gn. split; [exact (born_np_env_model_cons clo)|split; [constructor|exact (np_step_ind_kn g0 gt kn tg mt X caps)]].
  apply (genv_agree_trans _ _ (nested_tau_step_at g0 gt kn tg mt caps #|X.(ind_bodies)|)).
  - apply genv_agree_sym. exact (tau_step_np_agree g0 gt kn tg mt X caps).
  - exact (nested_tau_step_at_agree g0 gt kn tg mt caps _).
Qed.

End BornNpStep.
End BornNp.


End ModelNestedBornNp.
