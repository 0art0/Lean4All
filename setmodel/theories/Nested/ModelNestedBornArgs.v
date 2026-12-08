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
From MetaRocq.SetModel Require Import ModelNestedBornOrc ModelNestedBornCaps ModelNestedBornPkAr.
Set Default Goal Selector "!".
Module ModelNestedBornArgs (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornPkAr.ModelNestedBornPkAr Z C.
Import FX FX.BX FX.BX.BF FX.BX.BF.KE FX.BX.BF.KE.KM FX.BX.BF.KE.KM.E FX.BX.BF.KE.KM.E.L FX.BX.BF.KE.KM.E.TauSource.
Import FX.BX.BF.KE.KM.E.TauGenv FX.BX.BF.KE.KM.E.TauCorr FX.BX.BF.KE.KM.E.BornTau FX.BX.BF.KE.KM.E.BornHcorr FX.BX.BF.KE.KM.E.BornNp.
Import FX.BX.BF.KE.KM.E.TauGenvNp FX.BX.BF.KE.KM.E.TauCorrNp FX.BX.BF.KE.KM.E.BornCorrR FX.BX.BF.KE.KM.E.BornBlock.

(** * Run 143: [hk_args] of [born_kbx_tau] from a decidable check

    The TauSource argument chain is generic over the target block since
    run 143 ([tau_key_args_of_capb_mt], over the mt-twin check
    [mvp_args_capb_mt]).  At the born block its block premises come from
    the born layout ([bix_mt_npars], [bix_mt_params], [bix_mt_univ],
    [born_bix_mt_orig]); the level set [ue] is [None] or a given [L]
    below the global levels.  New content only. *)
Section BornArgs.
Context {orc : NestedMvpInfer.mvp_orc} {hxf : NestedMvpIContainer.mvp_hxf} {cf : checker_flags}.
Context {hpxs : NestedMvpIContainer.mvp_px_sound hxf}.
Context (sb : bool)
  (ftf : global_declarations -> kername -> kername -> mutual_inductive_body -> mvp_ftab)
  (ft2f : global_declarations -> kername -> kername -> mutual_inductive_body -> mvp_ftab2).
Context (univs : ContextSet.t) (retro : Retroknowledge.t)
  (rest : global_declarations) (kn : kername) (X : mutual_inductive_body).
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

Definition born_kargsb (L : LevelSet.t) (T : mvp_btab) : bool :=
  forallb (fun k => match mvp_container rest k with
    | Some cmd => forallb is_assumption cmd.(ind_params) &&
        (if mvp_args_capb_mt None rest tg md mt (mvp_bcaps T k) k cmd then true
         else mvp_args_capb_mt (Some L) rest tg md mt (mvp_bcaps T k) k cmd)
    | None => true end) (mvp_bkeys T).

Lemma born_hk_args_t (T : mvp_btab) g0 (m0 : realized_env_model Σr g0)
  L (hL : LevelSet.Subset L (global_levels univs)) :
  born_kargsb L T = true ->
  forall φ k cmd, In k (mvp_bkeys T) -> mvp_container rest k = Some cmd ->
  exists ue, mvp_ue_ok ue (global_ext_levels (Σt, φ)) /\
    tau_key_args Σt tg mt φ #|mvp_bcaps T k| (map nb_type (mvp_bcaps T k)) ue k.1.2 k.2
      (List.rev cmd.(ind_params)).
Proof.
  move=> /forallb_forall h φ k cmd hk e. move: (h k hk). rw e => /andP [hass hargs].
  have monod : md.(ind_universes) = Monomorphic_ctx := eq_trans (mvp_np_md_universes X) mono.
  have hnpt : ind_npars mt = #|md.(ind_params)| :=
    bix_mt_npars (ft := ftf rest kn tg md) (ft2 := ft2f rest kn tg md) sb rest kn tg md.
  have hpar : mt.(ind_params) = nested_binders_context (mvp_params md) :=
    bix_mt_params (ft := ftf rest kn tg md) (ft2 := ft2f rest kn tg md) sb rest kn tg md.
  have hinst : forall i args, tInd i (abstract_instance mt.(ind_universes)) args = tInd i (mvp_instance md) args.
  { intros i args. rw /mt /B (bix_mt_univ (ft := ftf rest kn tg md) (ft2 := ft2f rest kn tg md) sb rest kn tg md).
    rw /mvp_instance monod. reflexivity. }
  have hbt : forall j b, nth_error md.(ind_bodies) j = Some b ->
    nth_error mt.(ind_bodies) j = Some (born_bv (hxf := hxf) tg rest kn md B.(bsh_sh).(msh_ik) B.(bsh_sh).(msh_keys) B.(bsh_sh).(msh_tbl) j b).
  { intros j b hb. exact (born_bix_mt_orig (ft := ftf rest kn tg md) (ft2 := ft2f rest kn tg md) sb rest kn md j b hb). }
  have hsort : forall j b, ind_sort (born_bv (hxf := hxf) tg rest kn md B.(bsh_sh).(msh_ik) B.(bsh_sh).(msh_keys) B.(bsh_sh).(msh_tbl) j b) = ind_sort b.
  { intros j b. cbn [ind_sort born_bv nested_declaration_body mvp_original_body_sh_ix]. reflexivity. }
  have go : forall ue, mvp_ue_ok ue (global_levels univs) ->
    mvp_args_capb_mt ue rest tg md mt (mvp_bcaps T k) k cmd = true ->
    exists ue, mvp_ue_ok ue (global_ext_levels (Σt, φ)) /\
      tau_key_args Σt tg mt φ #|mvp_bcaps T k| (map nb_type (mvp_bcaps T k)) ue k.1.2 k.2
        (List.rev cmd.(ind_params)).
  { intros ue hue ha. exists ue. split.
    - destruct ue as [L'|]; cbn in hue |- *; [|exact I].
      intros lv hlv. apply LevelSet.union_spec. right. exact (hue lv hlv).
    - exact (tau_key_args_of_capb_mt (ft := ftf rest kn tg md) univs retro rest kn tg md g0 (hup := hup) (hpxs := hpxs)
        mt wfr m0 ftg φ hnpt hpar hinst _ hbt hsort ue hue _ k cmd hass ha). }
  move: hargs. destruct (mvp_args_capb_mt None _ _ _ _ _ _ _) eqn:h0 => hargs.
  - exact (go None I h0).
  - exact (go (Some L) hL hargs).
Qed.

(** Run 147: the old statement, at the gate's born table. *)
Definition born_hk_args := born_hk_args_t B.(bsh_T).

(** [born_kbx_tau_orc] with [caps := born_caps_fn] ([hkc] by
    construction) and [hk_args] from [born_kargsb] at a level set [L]
    below the global levels. *)
Definition born_kbx_tau_argsxnk (Tf : mvp_btab) kpm hkpm gs no hno xo hxo md' hX hpre hok fkn ci fok bnd idx pnoc gnoc cls clt nop udecl hnov
  hsort src_asm bnone bnoc hw0 blk wd hold hcok hccl hdeps hd1 rdf dk rk hkf hokb
  L (hL : LevelSet.Subset L (global_levels univs)) (hka : born_kargsb L Tf = true)
  md1 hu hrest hud hon hnc hz ne mono' hnov' cl1 clA cl1' clo g0 m0 m :=
  @born_kbx_tau_orcxk orc hxf cf sb ftf ft2f univs retro rest kn X (born_caps_fn rest md gs Tf) hup
    wfr sht mono nopi Tf kpm hkpm no hno xo hxo md' hX hpre hok fkn ci fok bnd idx pnoc gnoc cls clt nop udecl hnov
    hsort src_asm bnone bnoc hw0 blk wd hold hcok hccl hdeps hd1 rdf dk rk hkf
    (born_kcapsb_fn rest X gs Tf) hokb
    (fun _ _ => BornPk.born_pk_none) (fun _ _ => BornPk.born_pk_none_nb)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => BornPk.born_pk_none_ok _ _ _ _ _ _ _ _ _)
    (@born_hk_args_none_t orc hxf cf sb ftf ft2f univs retro rest kn X Tf (born_hk_args_t Tf g0 m0 L hL hka))
    md1 hu hrest hud hon hnc hz ne mono' hnov' cl1 clA cl1' clo g0 m0 m.

(** Run 187: the identity capture permutation instance. *)
Definition born_kbx_tau_argsxnt (Tf : mvp_btab) :=
  born_kbx_tau_argsxnk Tf (fun _ => None) (fun _ _ => eq_refl).

(** Run 173: the old statement, at the old conversion oracle. *)
Definition born_kbx_tau_argsxt (Tf : mvp_btab) gs :=
  born_kbx_tau_argsxnt Tf gs (fun _ => mvp_nokdb (ft := ftf rest kn tg md) rest tg md)
    (born_hk_nok sb ftf ft2f univs retro rest kn X (born_caps_fn rest md gs Tf) wfr sht mono nopi).

Definition born_kbx_tau_argsx := born_kbx_tau_argsxt B.(bsh_T).

(** The old statement: [born_kbx_tau_argsx] at the gate oracle. *)
Definition born_kbx_tau_args gs ue hue md' hX hpre hok fkn ci fok bnd idx pnoc gnoc cls clt nop udecl hnov
  hsort src_asm bnone bnoc hw0 blk wd hold hcok hccl hdeps hd1 rdf dk rk hkf hokb
  L (hL : LevelSet.Subset L (global_levels univs)) (hka : born_kargsb L B.(bsh_T) = true)
  md1 hu hrest hud hon hnc hz ne mono' hnov' cl1 clA cl1' clo g0 m0 m :=
  born_kbx_tau_argsx gs (fun _ => mvp_beta_xokw ue rest)
    (@born_hk_xok orc hxf cf sb ftf ft2f univs retro rest kn X (born_caps_fn rest md gs B.(bsh_T)) hup wfr ue hue)
    md' hX hpre hok fkn ci fok bnd idx pnoc gnoc cls clt nop udecl hnov
    hsort src_asm bnone bnoc hw0 blk wd hold hcok hccl hdeps hd1 rdf dk rk hkf hokb L hL hka
    md1 hu hrest hud hon hnc hz ne mono' hnov' cl1 clA cl1' clo g0 m0 m.
End BornArgs.
End ModelNestedBornArgs.
