From Equations Require Import Equations.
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
From MetaRocq.SetModel Require Import NestedMvpInfer NestedMvpIContainer NestedMvpCompile NestedMvpTarget NestedMvpNonUniform.
From MetaRocq.SetModel Require Import NestedMvpNpCapSyn NestedMvpNpCapSynIx NestedMvpShare NestedMvpShareIx NestedMvpBorn.
From MetaRocq.SetModel Require Import NestedMvpCompileIx NestedMvpIContainerIx NestedMvpOrigIxChecks NestedMvpBornTwinsIx NestedMvpBornNoInner.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelGenericBlockRealization ModelNestedFieldOkG ModelNestedNewInd ModelNestedIndexedRealization.
From MetaRocq.SetModel Require Import ModelNestedTau ModelNestedTauCopy ModelNestedTauGenv ModelNestedTauCorr NestedMvpXOracle ModelNestedTauNp.
From MetaRocq.SetModel Require Import ModelNestedBornBlock.
From MetaRocq.SetModel Require Import ModelNestedBornNp ModelNestedBornKbx ModelNestedBornKbxNp ModelNestedBornKbxTau ModelNestedKKBornFoldIx NestedMvpNormGenUpA NestedMvpBornBeta2 NestedMvpBornInstIx NestedMvpBornChecks NestedMvpBornIxK NestedMvpNormGen.
From MetaRocq.SetModel Require Import ModelNestedEnvCons NestedMvpNorm NestedMvpNormPass ModelNestedNormBlock NestedMvpNormPassOn NestedMvpZeta NestedMvpZetaTyping ModelNestedZetaBlock ModelNestedEnv.
From MetaRocq.SetModel Require Import NestedMvpBornPerm.
From MetaRocq.SetModel Require Import ModelNestedBornOrc ModelNestedBornCaps ModelNestedBornArgs ModelNestedBornArgsAr ModelNestedBornCertAr ModelNestedBetaInst.
Set Default Goal Selector "!".
Module ModelNestedBornCert (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornCertAr.ModelNestedBornCertAr Z C.
Import FX FX.BX FX.BX.BF FX.BX.BF.KE FX.BX.BF.KE.KM FX.BX.BF.KE.KM.E FX.BX.BF.KE.KM.E.L FX.BX.BF.KE.KM.E.TauSource.
Import FX.BX.BF.KE.KM.E.TauGenv FX.BX.BF.KE.KM.E.TauCorr FX.BX.BF.KE.KM.E.BornTau FX.BX.BF.KE.KM.E.BornHcorr FX.BX.BF.KE.KM.E.BornNp.
Import FX.BX.BF.KE.KM.E.TauGenvNp FX.BX.BF.KE.KM.E.TauCorrNp FX.BX.BF.KE.KM.E.BornCorrR FX.BX.BF.KE.KM.E.BornBlock.

(** * Run 143: the [kbx_tau] field of [mvp_kkbx_cert] from decidable checks

    [born_cert_tau] builds the L6 field [kbx_tau] of the per-step
    certificate from [born_kbx_tau_args].  The structural premises of the
    born step are read off the gate ([mvp_kkbx_born_okb]: the step check and
    [mvp_kkbx_born_xokb]) or off the new decidable check [born_cert_xb] on
    the non-uniform source pass [X]; the remaining premises are wf facts of
    the step.  New content only. *)
(** Run 147: the born-table selector of the certificate ([None]: the
    gate's table [bsh_T]). *)
Definition born_tsel : Type := option (global_declarations -> kername -> mutual_inductive_body -> mvp_btab).

(** Run 187: the capture permutation of the key check ([psel = true]:
    run 166's [born_kperm] at the protected keys [pk]; [false]: the
    identity, run 186). *)
Definition born_kpms (psel : bool) (Σ : global_declarations) (md mt : mutual_inductive_body) (T : mvp_btab)
  (pk : list mvp_key) : mvp_key -> option (list nat) :=
  if psel then born_kperm Σ md mt T pk else fun _ => None.

Lemma born_kpms_pk psel Σ md mt T pk :
  forall k, In k pk -> BornPermDen.born_ppm T (born_kpms psel Σ md mt T pk) k = None.
Proof.
  intros k h. destruct psel; [|reflexivity].
  unfold BornPermDen.born_ppm, born_kpms. rw (born_kperm_pk Σ md mt T pk k h). reflexivity.
Qed.

Section BornCert.
Context {orc : NestedMvpInfer.mvp_orc} {hxf : NestedMvpIContainer.mvp_hxf} {cf : checker_flags}.
Context {hpxs : NestedMvpIContainer.mvp_px_sound hxf}.
Context (sb wd : bool)
  (ftf : global_declarations -> kername -> kername -> mutual_inductive_body -> mvp_ftab)
  (ft2f : global_declarations -> kername -> kername -> mutual_inductive_body -> mvp_ftab2)
  (Lff : global_declarations -> kername -> mutual_inductive_body -> mutual_inductive_body -> mvp_btab -> LevelSet.t).
Context (univs : ContextSet.t) (retro : Retroknowledge.t).
Context {hup : NestedMvpInfer.mvp_up_sound univs.2}.

Lemma born_cert_xokb rest kn md2 :
  mvp_kkbx_born_xokb (orc := orc) sb ftf ft2f rest kn md2 = true ->
  let tg := mvp_target_name rest kn in
  let mt := (mvp_kkbx_bshare (orc := orc) sb ftf ft2f rest kn md2).(bsh_mt) in
  tau_block_okb tg mt /\ closedu_mindb mt /\ mvp_bounded_okb kn md2 /\
  mvp_indices_okb kn tg md2 /\ mvp_params_noocb kn tg md2.
Proof.
  rw /mvp_kkbx_born_xokb.
  case: (tau_block_okb _ _) => //. case: (closedu_mindb md2) => //.
  case: (closedu_mindb _) => //. case: (no_projsb md2) => //.
  case: (mvp_monomorphicb md2) => //. case: (mvp_bounded_okb kn md2) => //.
  case: (mvp_indices_okb _ _ md2) => //. case: (mvp_params_noocb _ _ md2) => //.
  all: intros _; cbv zeta; repeat split.
Qed.

Lemma born_cert_stepchk rest kn md2 Lf :
  let tg := mvp_target_name rest kn in
  let B := mvp_kkbx_bshare (orc := orc) sb ftf ft2f rest kn md2 in
  mvp_kkbx_stepchk (orc := orc) (cf := cf) (ft := ftf rest kn tg md2) (ft2 := ft2f rest kn tg md2) sb wd
    (mk_global_env univs rest retro) kn tg md2 Lf = true ->
  mvp_born_oldkeyb_ix rest kn tg md2 B.(bsh_T) /\
  mvp_caps_ok_ix rest kn tg md2 (mvp_inner_keys_ix rest kn tg md2) /\
  mvp_caps_closed_ix rest kn tg md2 (mvp_inner_keys_ix rest kn tg md2) /\
  mvp_deps_gokb_ix rest kn tg md2 (mvp_inner_keys_ix rest kn tg md2) wd.
Proof.
  cbv zeta. rw /mvp_kkbx_stepchk. cbv zeta.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [_ _] _] _] _] _] _] _] _] _] _] _] _] _] _] hccl] hcaps] hdeps] _] hokk].
  repeat split; assumption.
Qed.

Lemma born_cert_gate rest kn md' md2 :
  mvp_kkbx_born_okb (orc := orc) (cf := cf) sb wd ftf ft2f Lff univs retro rest kn md' = true ->
  mvp_kkbx_pre rest kn md' = Some md2 ->
  let tg := mvp_target_name rest kn in
  mvp_kkbx_stepchk (orc := orc) (cf := cf) (ft := ftf rest kn tg md2) (ft2 := ft2f rest kn tg md2) sb wd
    (mk_global_env univs rest retro) kn tg md2 (Lff rest kn md' md2) = true /\
  mvp_kkbx_born_xokb (orc := orc) sb ftf ft2f rest kn md2 = true.
Proof.
  rw /mvp_kkbx_born_okb => + hp. rw hp.
  move=> /andP [_ /andP [h1 h2]]. split; assumption.
Qed.

(** The decidable premises on the source pass [X] (and the zeta pass
    [md1]) of the step, with the born key checks. *)
Definition born_cert_xbt (tuf : born_tsel) (csel asel psel : bool) (rest : global_declarations) (kn : kername) (md' X md1 : mutual_inductive_body)
  (ue : option LevelSet.t) (L : LevelSet.t) (rdf : mvp_key -> nat -> term -> term) (dk : mvp_key)
  (rk : nat -> nat) : bool :=
  let md := mvp_np_md X in
  let tg := mvp_target_name rest kn in
  let B := mvp_kkbx_bshare (orc := orc) sb ftf ft2f rest kn md in
  let mt := B.(bsh_mt) in
  let T := match tuf with Some f => f rest kn md | None => B.(bsh_T) end in
  let xo := fun _ : mvp_key => born_xos csel ue rest in
  let no := fun _ : mvp_key => born_nos ftf rest kn X csel ue in
  let noocc := fun d : context_decl => no_ind_occ kn d.(decl_type) && no_ind_occ tg d.(decl_type) in
  (match mvp_kkbx_pre rest kn md' with Some md2 => md2 == md | None => false end) &&
  mvp_np_okbw X && closedu_mindb X && no_projsb X && mvp_monomorphicb X &&
  (match X.(ind_variance) with None => true | Some _ => false end) &&
  tau_nopib tg mt xpredT && mvp_fields_okb_g (mvp_iocc_ix rest kn) kn tg md &&
  forallb noocc (mvp_np_gs X) &&
  forallb (fun bj => negb (Sort.is_propositional bj.(ind_sort)) &&
    forallb (fun c => forallb is_assumption c.(cstr_args)) bj.(ind_ctors) &&
    forallb (fun d => negb (isSome d.(decl_body)) && noocc d) bj.(ind_indices)) X.(ind_bodies) &&
  mvp_innerd1_ix rest kn tg md (mvp_inner_keys_ix rest kn tg md) &&
  mvp_closedb (declared_name (mk_global_env univs ((kn, InductiveDecl X) :: rest) retro)) X &&
  mvp_nocase_block kn md' && negb (is_nil md'.(ind_bodies)) && mvp_monomorphicb md' &&
  (match md'.(ind_variance) with None => true | Some _ => false end) && closedu_mindb md1 &&
  (born_kfactsb univs rest kn T &&
   match tuf with Some _ => mvp_born_oldkeyb_ix rest kn tg md T | None => true end) &&
  BornDen.born_keys_okb (mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro) tg mt rest md T xo no rdf (BornDen.born_rdalt (mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro) tg mt T xo no rdf) dk (born_kpms psel rest md mt T B.(bsh_sh).(msh_keys)) (fun k => rk (proj1_sig k)) &&
  (if asel then tclosed (fun c => negb (c == tg)) 0 (ptel mt) && born_kargsb_ar (orc := orc) sb ftf ft2f rest kn X L T
   else born_kargsb (orc := orc) sb ftf ft2f rest kn X L T).


(** The L6 field [kbx_tau] of [mvp_kkbx_cert], from the gate, the
    decidable check [born_cert_xb] and the wf facts of the step. *)
Theorem born_cert_taut (tuf : born_tsel) (csel asel psel : bool) (rest : global_declarations) (kn : kername) (md' X md1 : mutual_inductive_body)
  (hX : mvp_born_pre_env_upa rest kn md' = Some X) (hz : mvp_zeta_block kn md' = Some md1)
  (ue : option LevelSet.t) (L : LevelSet.t) (rdf : mvp_key -> nat -> term -> term) (dk : mvp_key) (rk : nat -> nat)
  (hgate : mvp_kkbx_born_okb (orc := orc) (cf := cf) sb wd ftf ft2f Lff univs retro rest kn md' = true)
  (hxb : born_cert_xbt tuf csel asel psel rest kn md' X md1 ue L rdf dk rk = true)
  (hue2 : asel = true -> mvp_ue_ok (Some (Lff rest kn md' (mvp_np_md X)
      (mvp_kkbx_bshare (orc := orc) sb ftf ft2f rest kn (mvp_np_md X)).(bsh_T)))
      (global_ext_levels (mk_global_env univs rest retro, (mvp_np_md X).(ind_universes)))) :
  let tg := mvp_target_name rest kn in
  let mt := (mvp_kkbx_bshare (orc := orc) sb ftf ft2f rest kn (mvp_np_md X)).(bsh_mt) in
  wf (mk_global_env univs rest retro) ->
  fresh_global kn rest ->
  iblock_shape mt xpredT ->
  mvp_ue_ok ue (global_levels univs) ->
  LevelSet.Subset L (global_levels univs) ->
  on_udecl univs X.(ind_universes) ->
  (forall j b', nth_error (mvp_np_md X).(ind_bodies) j = Some b' ->
     Forall (fun c => Forall (fun d => wfmi (fun c => negb (kn == c)) d.(decl_type)) (List.rev c.(cstr_args)) /\
       forallb (wfmi (fun c => negb (kn == c))) c.(cstr_indices)) b'.(ind_ctors)) ->
  on_global_univs univs -> on_global_decls (lift_typing typing) univs retro rest ->
  on_udecl univs md'.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest retro, md'.(ind_universes)) kn md' ->
  (forall i b, nth_error md'.(ind_bodies) i = Some b ->
     ind_closed (declared_name (mk_global_env univs ((kn, InductiveDecl md') :: rest) retro)) md' b) ->
  (forall i b, nth_error md1.(ind_bodies) i = Some b ->
     ind_closed (declared_name (mk_global_env univs ((kn, InductiveDecl md1) :: rest) retro)) md1 b) ->
  forall g0 : genv,
  let mtb := mvp_kkbx_block (orc := orc) sb ftf ft2f rest kn md' in
  realized_env_model (mk_global_env univs rest retro) g0 ->
  realized_env_model (mk_global_env univs ((tg, InductiveDecl mtb) :: rest) retro) (block_step g0 tg mtb) ->
  ∑ g', realized_env_model (mk_global_env univs ((kn, InductiveDecl md') :: (tg, InductiveDecl mtb) :: rest) retro) g' ×
    born_alias g' kn tg mtb #|md'.(ind_bodies)|.
Proof.
  intros tg mt wfr fkn sht hue hL udecl hw0 hu hrest hud hon clA cl1' g0 mtb m0 m.
  move: hxb. rw /born_cert_xbt. cbv zeta.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [hpre0 hok] cls] nop] hmono] hnov0] nopi] fok] hgn] hbod] hd1] clo] hnc] hne] hmono1] hnov1] cl1] hkf0] hokb] hka].
  move/andP: hkf0 => [hkf hold1].
  have hpre : mvp_kkbx_pre rest kn md' = Some (mvp_np_md X).
  { move: hpre0. destruct (mvp_kkbx_pre rest kn md') as [md2|]; [|discriminate]. intros e; apply eqb_eq in e. by rw e. }
  have [hchk hxo] := born_cert_gate rest kn md' (mvp_np_md X) hgate hpre.
  have [blk [clt [bnd [idx pnoc0]]]] := born_cert_xokb rest kn (mvp_np_md X) hxo.
  have [hold0 [hcok [hccl hdeps]]] := born_cert_stepchk rest kn (mvp_np_md X) _ hchk.
  pose Tu := match tuf with Some f => f rest kn (mvp_np_md X)
    | None => (mvp_kkbx_bshare (orc := orc) (hxf := hxf) sb ftf ft2f rest kn (mvp_np_md X)).(bsh_T) end.
  have hold : mvp_born_oldkeyb_ix rest kn tg (mvp_np_md X) Tu by destruct tuf; [exact hold1|exact hold0].
  have eik := born_bix_eik (ft := ftf rest kn tg (mvp_np_md X)) (ft2 := ft2f rest kn tg (mvp_np_md X)) sb rest kn (mvp_np_md X).
  have mono : X.(ind_universes) = Monomorphic_ctx by move: hmono; case: (mvp_monomorphicb_spec X).
  have mono' : md'.(ind_universes) = Monomorphic_ctx by move: hmono1; case: (mvp_monomorphicb_spec md').
  have hnov : X.(ind_variance) = None by move: hnov0; case: (ind_variance X).
  have hnov' : md'.(ind_variance) = None by move: hnov1; case: (ind_variance md').
  have ne : md'.(ind_bodies) <> [] by move: hne; case: (ind_bodies md').
  have pnoc : forall d, In d (mvp_np_md X).(ind_params) -> no_ind_occ kn d.(decl_type) /\ no_ind_occ tg d.(decl_type).
  { intros d hd. move: pnoc0. rw /mvp_params_noocb => /forallb_forall /(_ d hd) /andP [h1 h2]. split; assumption. }
  have gnoc : forall d, In d (mvp_np_gs X) -> no_ind_occ kn d.(decl_type) /\ no_ind_occ tg d.(decl_type).
  { intros d hd. move: hgn => /forallb_forall /(_ d hd) /andP [h1 h2]. split; assumption. }
  have hb : forall j bj, nth_error X.(ind_bodies) j = Some bj -> _ := fun j bj e =>
    proj1 (forallb_forall _ _) hbod bj (nth_error_In _ _ e).
  have hsort : forall j bj, nth_error X.(ind_bodies) j = Some bj -> Sort.is_propositional bj.(ind_sort) = false.
  { intros j bj e. move: (hb j bj e) => /andP [/andP [h _] _]. by move: h; case: (Sort.is_propositional _). }
  have src_asm : forall j bj k c, nth_error X.(ind_bodies) j = Some bj -> nth_error bj.(ind_ctors) k = Some c ->
     forallb is_assumption c.(cstr_args).
  { intros j bj k c e ec. move: (hb j bj e) => /andP [/andP [_ h] _].
    exact (proj1 (forallb_forall _ _) h c (nth_error_In _ _ ec)). }
  have bnone : forall j bj, nth_error X.(ind_bodies) j = Some bj -> Forall (fun d => d.(decl_body) = None) bj.(ind_indices).
  { intros j bj e. move: (hb j bj e) => /andP [_ h]. apply Forall_forall => d hd.
    move: (proj1 (forallb_forall _ _) h d hd) => /andP [h1 _]. by move: h1; case: (decl_body d). }
  have bnoc : forall j bj, nth_error X.(ind_bodies) j = Some bj ->
    forall d, In d bj.(ind_indices) -> no_ind_occ kn d.(decl_type) /\ no_ind_occ tg d.(decl_type).
  { intros j bj e d hd. move: (hb j bj e) => /andP [_ h].
    move: (proj1 (forallb_forall _ _) h d hd) => /andP [_ /andP [h1 h2]]. split; assumption. }
  have ci : forall j, j < #|X.(ind_bodies)| ->
    born_caps_fn rest (mvp_np_md X) #|mvp_np_gs X| Tu j = #|mvp_np_gs X|.
  { intros j hj. apply born_caps_fn_original. by rw mvp_np_md_bodies_length. }
  rw -eik in hcok hccl hdeps hd1.
  destruct asel.
  - move/andP: hka => [hpcl hka].
    have [hudm [onI [hblk [hpa [hidx [hcps0 [wfΣt hoi]]]]]]] := born_cert_ar_facts sb wd ftf ft2f Lff univs retro rest kn md' X hgate hpre wfr fkn hud hon (hue2 eq_refl).
    exact (born_kbx_tau_argsx_arnk sb ftf ft2f univs retro rest kn X wfr sht mono nopi Tu (born_kpms psel rest (mvp_np_md X) (mvp_kkbx_bshare (orc := orc) sb ftf ft2f rest kn (mvp_np_md X)).(bsh_mt) Tu
      (mvp_kkbx_bshare (orc := orc) sb ftf ft2f rest kn (mvp_np_md X)).(bsh_sh).(msh_keys))
    (born_kpms_pk psel rest (mvp_np_md X) (mvp_kkbx_bshare (orc := orc) sb ftf ft2f rest kn (mvp_np_md X)).(bsh_mt) Tu
      (mvp_kkbx_bshare (orc := orc) sb ftf ft2f rest kn (mvp_np_md X)).(bsh_sh).(msh_keys))
    #|mvp_np_gs X|
    (fun _ => born_nos ftf rest kn X csel ue) (born_hk_noks sb ftf ft2f univs retro rest kn X _ wfr sht mono nopi csel ue hue)
    (fun _ => born_xos csel ue rest) (born_hk_xoks sb ftf ft2f univs retro rest kn X _ wfr csel ue hue) md'
    hX hpre hok fkn ci fok bnd idx pnoc gnoc cls clt nop udecl hnov hsort src_asm bnone bnoc hw0 blk wd
    hold hcok hccl hdeps hd1 rdf dk (fun k => rk (proj1_sig k)) hkf hokb L hL hudm onI hblk hpa hidx hcps0 wfΣt hoi hpcl hka
    md1 hu hrest hud hon hnc hz ne mono' hnov' cl1 clA cl1' clo g0 m0 m).
  - exact (born_kbx_tau_argsxnk sb ftf ft2f univs retro rest kn X wfr sht mono nopi Tu (born_kpms psel rest (mvp_np_md X) (mvp_kkbx_bshare (orc := orc) sb ftf ft2f rest kn (mvp_np_md X)).(bsh_mt) Tu
      (mvp_kkbx_bshare (orc := orc) sb ftf ft2f rest kn (mvp_np_md X)).(bsh_sh).(msh_keys))
    (born_kpms_pk psel rest (mvp_np_md X) (mvp_kkbx_bshare (orc := orc) sb ftf ft2f rest kn (mvp_np_md X)).(bsh_mt) Tu
      (mvp_kkbx_bshare (orc := orc) sb ftf ft2f rest kn (mvp_np_md X)).(bsh_sh).(msh_keys))
    #|mvp_np_gs X|
    (fun _ => born_nos ftf rest kn X csel ue) (born_hk_noks sb ftf ft2f univs retro rest kn X _ wfr sht mono nopi csel ue hue)
    (fun _ => born_xos csel ue rest) (born_hk_xoks sb ftf ft2f univs retro rest kn X _ wfr csel ue hue) md'
    hX hpre hok fkn ci fok bnd idx pnoc gnoc cls clt nop udecl hnov hsort src_asm bnone bnoc hw0 blk wd
    hold hcok hccl hdeps hd1 rdf dk (fun k => rk (proj1_sig k)) hkf hokb L hL hka md1 hu hrest hud hon hnc hz ne mono' hnov'
    cl1 clA cl1' clo g0 m0 m).
Qed.


Lemma born_cert_prest tuf csel asel psel rest kn md' X md1 ue L rdf dk rk :
  born_cert_xbt tuf csel asel psel rest kn md' X md1 ue L rdf dk rk = true -> mvp_kkbx_pre rest kn md' = Some (mvp_np_md X).
Proof.
  rw /born_cert_xbt. cbv zeta. move=> /andP [h _]. do 18 move: h => /andP [h _].
  move: h. destruct (mvp_kkbx_pre rest kn md') as [md2|]; [|discriminate]. intros e; apply eqb_eq in e. by rw e.
Qed.

Lemma born_cert_block {ft : mvp_ftab} rest kn md' md2 : mvp_kkbx_pre rest kn md' = Some md2 ->
  mvp_kkbx_block (orc := orc) (ft := ft) sb ftf ft2f rest kn md' =
  (mvp_kkbx_bshare (orc := orc) sb ftf ft2f rest kn md2).(bsh_mt).
Proof. intros h. rw /mvp_kkbx_block h. reflexivity. Qed.

(** [born_cert_tau] at any table instance of the fold. *)
Lemma born_cert_tau_ftt {ft : mvp_ftab} (tuf : born_tsel) (csel asel psel : bool) (rest : global_declarations) (kn : kername) (md' X md1 : mutual_inductive_body)
  (hX : mvp_born_pre_env_upa rest kn md' = Some X) (hz : mvp_zeta_block kn md' = Some md1)
  (ue : option LevelSet.t) (L : LevelSet.t) (rdf : mvp_key -> nat -> term -> term) (dk : mvp_key) (rk : nat -> nat)
  (hgate : mvp_kkbx_born_okb (orc := orc) (cf := cf) sb wd ftf ft2f Lff univs retro rest kn md' = true)
  (hxb : born_cert_xbt tuf csel asel psel rest kn md' X md1 ue L rdf dk rk = true)
  (hue2 : asel = true -> mvp_ue_ok (Some (Lff rest kn md' (mvp_np_md X)
      (mvp_kkbx_bshare (orc := orc) sb ftf ft2f rest kn (mvp_np_md X)).(bsh_T)))
      (global_ext_levels (mk_global_env univs rest retro, (mvp_np_md X).(ind_universes))))
  (wfr : wf (mk_global_env univs rest retro)) (fkn : fresh_global kn rest)
  (sht : iblock_shape (mvp_kkbx_bshare (orc := orc) sb ftf ft2f rest kn (mvp_np_md X)).(bsh_mt) xpredT)
  (hue : mvp_ue_ok ue (global_levels univs)) (hL : LevelSet.Subset L (global_levels univs))
  (udecl : on_udecl univs X.(ind_universes))
  (hw0 : forall j b', nth_error (mvp_np_md X).(ind_bodies) j = Some b' ->
     Forall (fun c => Forall (fun d => wfmi (fun c => negb (kn == c)) d.(decl_type)) (List.rev c.(cstr_args)) /\
       forallb (wfmi (fun c => negb (kn == c))) c.(cstr_indices)) b'.(ind_ctors))
  (hu : on_global_univs univs) (hrest : on_global_decls (lift_typing typing) univs retro rest)
  (hud : on_udecl univs md'.(ind_universes))
  (hon : on_inductive (lift_typing typing) (mk_global_env univs rest retro, md'.(ind_universes)) kn md')
  (clA : forall i b, nth_error md'.(ind_bodies) i = Some b ->
     ind_closed (declared_name (mk_global_env univs ((kn, InductiveDecl md') :: rest) retro)) md' b)
  (cl1' : forall i b, nth_error md1.(ind_bodies) i = Some b ->
     ind_closed (declared_name (mk_global_env univs ((kn, InductiveDecl md1) :: rest) retro)) md1 b) (g : genv) :
  let tg := mvp_target_name rest kn in
  let mt := mvp_kkbx_block (orc := orc) (ft := ft) sb ftf ft2f rest kn md' in
  realized_env_model (mk_global_env univs rest retro) g ->
  realized_env_model (mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro) (block_step g tg mt) ->
  ∑ g', realized_env_model (mk_global_env univs ((kn, InductiveDecl md') :: (tg, InductiveDecl mt) :: rest) retro) g' ×
    born_alias g' kn tg mt #|md'.(ind_bodies)|.
Proof.
  have hpre := born_cert_prest tuf csel asel psel rest kn md' X md1 ue L rdf dk rk hxb.
  cbv zeta. rw (born_cert_block (ft := ft) rest kn md' _ hpre).
  have h := born_cert_taut tuf csel asel psel rest kn md' X md1 hX hz ue L rdf dk rk hgate hxb hue2
    wfr fkn sht hue hL udecl hw0 hu hrest hud hon clA cl1' g.
  move: h. cbv zeta. rw (born_cert_block (ft := mvp_ft_nil) rest kn md' _ hpre). exact id.
Qed.

(** The per-step certificate of a replaced step, its L6 field from
    [born_cert_tau]. *)
Definition born_kkbx_certt {ft : mvp_ftab} (tuf : born_tsel) (csel asel psel : bool) (rest : global_declarations) (kn : kername) (md' X md1 : mutual_inductive_body)
  (hX : mvp_born_pre_env_upa rest kn md' = Some X) (hz : mvp_zeta_block kn md' = Some md1)
  (ue : option LevelSet.t) (L : LevelSet.t) (rdf : mvp_key -> nat -> term -> term) (dk : mvp_key) (rk : nat -> nat)
  (hgate : mvp_kkbx_born_okb (orc := orc) (cf := cf) sb wd ftf ft2f Lff univs retro rest kn md' = true)
  (hxb : born_cert_xbt tuf csel asel psel rest kn md' X md1 ue L rdf dk rk = true)
  (hue2 : mvp_ue_ok (Some (Lff rest kn md' (mvp_np_md X)
      (mvp_kkbx_bshare (orc := orc) sb ftf ft2f rest kn (mvp_np_md X)).(bsh_T)))
      (global_ext_levels (mk_global_env univs rest retro, (mvp_np_md X).(ind_universes))))
  (wfr : wf (mk_global_env univs rest retro)) (fkn : fresh_global kn rest)
  (sht : iblock_shape (mvp_kkbx_bshare (orc := orc) sb ftf ft2f rest kn (mvp_np_md X)).(bsh_mt) xpredT)
  (hue : mvp_ue_ok ue (global_levels univs)) (hL : LevelSet.Subset L (global_levels univs))
  (udecl : on_udecl univs X.(ind_universes))
  (hw0 : forall j b', nth_error (mvp_np_md X).(ind_bodies) j = Some b' ->
     Forall (fun c => Forall (fun d => wfmi (fun c => negb (kn == c)) d.(decl_type)) (List.rev c.(cstr_args)) /\
       forallb (wfmi (fun c => negb (kn == c))) c.(cstr_indices)) b'.(ind_ctors))
  (hu : on_global_univs univs) (hrest : on_global_decls (lift_typing typing) univs retro rest)
  (hud : on_udecl univs md'.(ind_universes))
  (hon : on_inductive (lift_typing typing) (mk_global_env univs rest retro, md'.(ind_universes)) kn md')
  (clA : forall i b, nth_error md'.(ind_bodies) i = Some b ->
     ind_closed (declared_name (mk_global_env univs ((kn, InductiveDecl md') :: rest) retro)) md' b)
  (cl1' : forall i b, nth_error md1.(ind_bodies) i = Some b ->
     ind_closed (declared_name (mk_global_env univs ((kn, InductiveDecl md1) :: rest) retro)) md1 b) :
  mvp_kkbx_cert (orc := orc) (ft := ft) (cf := cf) sb ftf ft2f Lff univs retro rest kn md' :=
  @Build_mvp_kkbx_cert orc ft hxf cf sb ftf ft2f Lff univs retro rest kn md' (mvp_np_md X)
    (born_cert_prest tuf csel asel psel rest kn md' X md1 ue L rdf dk rk hxb) hue2
    (born_cert_tau_ftt (ft := ft) tuf csel asel psel rest kn md' X md1 hX hz ue L rdf dk rk hgate hxb (fun _ => hue2)
       wfr fkn sht hue hL udecl hw0 hu hrest hud hon clA cl1').


(** The same certificate with the wf facts of the step read off the wf
    source environment (the zeta-pass and monomorphic facts give the
    universe declaration of [X]). *)
(** The two universe facts read off [born_cert_xbt] (opaque, run 147). *)
Lemma born_cert_xbt_mono tuf csel asel psel rest kn md' X md1 ue L rdf dk rk :
  born_cert_xbt tuf csel asel psel rest kn md' X md1 ue L rdf dk rk = true ->
  X.(ind_universes) = Monomorphic_ctx /\ md'.(ind_universes) = Monomorphic_ctx.
Proof.
  intros hxb. split.
  - move: hxb. rw /born_cert_xbt. cbv zeta. move=> /andP [h _]. do 14 move: h => /andP [h _].
    move: h => /andP [_ h]. by case: (mvp_monomorphicb_spec X) h.
  - move: hxb. rw /born_cert_xbt. cbv zeta. move=> /andP [h _]. do 4 move: h => /andP [h _].
    move: h => /andP [_ h]. by case: (mvp_monomorphicb_spec md') h.
Qed.

Definition born_kkbx_cert_wft {ft : mvp_ftab} (tuf : born_tsel) (csel asel psel : bool) (rest : global_declarations) (kn : kername) (md' X md1 : mutual_inductive_body)
  (hX : mvp_born_pre_env_upa rest kn md' = Some X) (hz : mvp_zeta_block kn md' = Some md1)
  (ue : option LevelSet.t) (L : LevelSet.t) (rdf : mvp_key -> nat -> term -> term) (dk : mvp_key) (rk : nat -> nat)
  (hgate : mvp_kkbx_born_okb (orc := orc) (cf := cf) sb wd ftf ft2f Lff univs retro rest kn md' = true)
  (hxb : born_cert_xbt tuf csel asel psel rest kn md' X md1 ue L rdf dk rk = true)
  (hue2 : mvp_ue_ok (Some (Lff rest kn md' (mvp_np_md X)
      (mvp_kkbx_bshare (orc := orc) sb ftf ft2f rest kn (mvp_np_md X)).(bsh_T)))
      (global_ext_levels (mk_global_env univs rest retro, (mvp_np_md X).(ind_universes))))
  (wk : wf (mk_global_env univs ((kn, InductiveDecl md') :: rest) retro))
  (sht : iblock_shape (mvp_kkbx_bshare (orc := orc) sb ftf ft2f rest kn (mvp_np_md X)).(bsh_mt) xpredT)
  (hue : mvp_ue_ok ue (global_levels univs)) (hL : LevelSet.Subset L (global_levels univs))
  (hw0 : forall j b', nth_error (mvp_np_md X).(ind_bodies) j = Some b' ->
     Forall (fun c => Forall (fun d => wfmi (fun c => negb (kn == c)) d.(decl_type)) (List.rev c.(cstr_args)) /\
       forallb (wfmi (fun c => negb (kn == c))) c.(cstr_indices)) b'.(ind_ctors))
  (clA : forall i b, nth_error md'.(ind_bodies) i = Some b ->
     ind_closed (declared_name (mk_global_env univs ((kn, InductiveDecl md') :: rest) retro)) md' b)
  (cl1' : forall i b, nth_error md1.(ind_bodies) i = Some b ->
     ind_closed (declared_name (mk_global_env univs ((kn, InductiveDecl md1) :: rest) retro)) md1 b) :
  mvp_kkbx_cert (orc := orc) (ft := ft) (cf := cf) sb ftf ft2f Lff univs retro rest kn md'.
Proof.
  have [hu0 hd] := wk. have hu : on_global_univs univs by destruct hu0. cbn in hd. depelim hd. destruct o as [fkn ud hud hon].
  have wfr : wf (mk_global_env univs rest retro) by split.
  have udecl : on_udecl univs X.(ind_universes).
  { have [e1 e2] := born_cert_xbt_mono tuf csel asel psel rest kn md' X md1 ue L rdf dk rk hxb.
    rw e1 -e2. exact hud. }
  exact (born_kkbx_certt (ft := ft) tuf csel asel psel rest kn md' X md1 hX hz ue L rdf dk rk hgate hxb hue2
    wfr fkn sht hue hL udecl hw0 hu hd hud hon clA cl1').
Defined.


(** Run 144: the statements above are generalised over the membership
    oracle selector [c] ([born_xos]); the old names are the gate-oracle
    instances [c := false]. *)
Definition born_cert_xb (rest : global_declarations) (kn : kername) (md' X md1 : mutual_inductive_body)
  (ue : option LevelSet.t) (L : LevelSet.t) (rdf : mvp_key -> nat -> term -> term) (dk : mvp_key)
  (rk : nat -> nat) : bool := born_cert_xbt None false false false rest kn md' X md1 ue L rdf dk rk.

Definition born_cert_tau rest kn md' X md1 hX hz ue L rdf dk rk hgate
  (hxb : born_cert_xb rest kn md' X md1 ue L rdf dk rk = true) :=
  born_cert_taut None false false false rest kn md' X md1 hX hz ue L rdf dk rk hgate hxb (fun e => False_rect _ (diff_false_true e)).

Definition born_cert_pre rest kn md' X md1 ue L rdf dk rk
  (hxb : born_cert_xb rest kn md' X md1 ue L rdf dk rk = true) :=
  born_cert_prest None false false false rest kn md' X md1 ue L rdf dk rk hxb.

Definition born_cert_tau_ft {ft : mvp_ftab} rest kn md' X md1 hX hz ue L rdf dk rk hgate
  (hxb : born_cert_xb rest kn md' X md1 ue L rdf dk rk = true) :=
  born_cert_tau_ftt (ft := ft) None false false false rest kn md' X md1 hX hz ue L rdf dk rk hgate hxb (fun e => False_rect _ (diff_false_true e)).

Definition born_kkbx_cert {ft : mvp_ftab} rest kn md' X md1 hX hz ue L rdf dk rk hgate
  (hxb : born_cert_xb rest kn md' X md1 ue L rdf dk rk = true) :=
  born_kkbx_certt (ft := ft) None false false false rest kn md' X md1 hX hz ue L rdf dk rk hgate hxb.

Definition born_kkbx_cert_wf {ft : mvp_ftab} rest kn md' X md1 hX hz ue L rdf dk rk hgate
  (hxb : born_cert_xb rest kn md' X md1 ue L rdf dk rk = true) :=
  born_kkbx_cert_wft (ft := ft) None false false false rest kn md' X md1 hX hz ue L rdf dk rk hgate hxb.

End BornCert.

(** Run 147: the statements above are generalised over the born table
    [tuf] ([None]: the gate's table [bsh_T]; [Some f]: the table [f rest kn
    md], with the old-key check [mvp_born_oldkeyb_ix] on it as an extra
    conjunct); the old names are the [None] instances. *)
Definition born_cert_xbs {orc hxf cf} sb ftf ft2f univs retro := @born_cert_xbt orc hxf cf sb ftf ft2f univs retro None.
Definition born_cert_taus {orc hxf cf hpxs} sb wd ftf ft2f Lff univs retro {hup} :=
  @born_cert_taut orc hxf cf hpxs sb wd ftf ft2f Lff univs retro hup None.
Definition born_cert_pres {orc hxf cf} sb ftf ft2f univs retro := @born_cert_prest orc hxf cf sb ftf ft2f univs retro None.
Definition born_cert_tau_fts {orc hxf cf hpxs} sb wd ftf ft2f Lff univs retro {hup ft} :=
  @born_cert_tau_ftt orc hxf cf hpxs sb wd ftf ft2f Lff univs retro hup ft None.
Definition born_kkbx_certs {orc hxf cf hpxs} sb wd ftf ft2f Lff univs retro {hup ft} :=
  @born_kkbx_certt orc hxf cf hpxs sb wd ftf ft2f Lff univs retro hup ft None.
Definition born_kkbx_cert_wfs {orc hxf cf hpxs} sb wd ftf ft2f Lff univs retro {hup ft} :=
  @born_kkbx_cert_wft orc hxf cf hpxs sb wd ftf ft2f Lff univs retro hup ft None.

End ModelNestedBornCert.
