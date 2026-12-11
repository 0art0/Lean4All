(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia MetaRocq.SetModel.Core.SetTheory.
Require MetaRocq.SetModel.Core.SetLogic MetaRocq.Utils.utils MetaRocq.Common.config MetaRocq.PCUIC.PCUICAst.
Require MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping.
Require MetaRocq.PCUIC.Conversion.PCUICUnivSubstitutionConv MetaRocq.PCUIC.Syntax.PCUICLiftSubst.
Require MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.PCUICInductiveRenaming.
Require MetaRocq.SetModel.Mutual.FreshNameInvariance MetaRocq.SetModel.Nested.NestedFixedPoint.
Require MetaRocq.SetModel.Core.ModelSets MetaRocq.SetModel.Core.ModelPCUICLemmas MetaRocq.SetModel.Core.ModelInterp.
Require MetaRocq.SetModel.Core.ModelSound MetaRocq.SetModel.Mutual.ModelGlobal MetaRocq.SetModel.Core.ModelInductive.
Require MetaRocq.SetModel.Core.ModelTelescope MetaRocq.SetModel.Nested.ModelRealizedEnvironment.
Require MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.ModelNestedGenv.
Require MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMutualSyntax.
Require MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer.
Require MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpTarget.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpNonUniform MetaRocq.SetModel.Nested.Pipeline.NestedMvpNpCapSyn.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpNpCapSynIx MetaRocq.SetModel.Nested.NestedMvpShare.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpCompileIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpIContainerIx.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpOrigIxChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornNoInner.
Require MetaRocq.SetModel.Nested.ModelNestedBlockRealization.
Require MetaRocq.SetModel.Nested.ModelGenericBlockRealization MetaRocq.SetModel.Nested.Pipeline.ModelNestedTauNewIndG.
Require MetaRocq.SetModel.Nested.ModelNestedNewInd MetaRocq.SetModel.Nested.ModelNestedIndexedRealization.
Require MetaRocq.SetModel.Nested.ModelNestedTau MetaRocq.SetModel.Nested.ModelNestedTauCopy.
Require MetaRocq.SetModel.Nested.ModelNestedTauGenv MetaRocq.SetModel.Nested.ModelNestedTauCorr.
Require MetaRocq.SetModel.Nested.NestedMvpXOracle MetaRocq.SetModel.Nested.Pipeline.ModelNestedTauNp.
Require MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornBlock MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornNp.
Require MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKbxNp MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKbxTau.
Require MetaRocq.SetModel.Nested.Pipeline.ModelNestedKKBornFoldIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBeta2.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxK.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpNormGen MetaRocq.SetModel.Nested.ModelNestedEnvCons.
Require MetaRocq.SetModel.Nested.NestedMvpNorm MetaRocq.SetModel.Nested.NestedMvpNormPass.
Require MetaRocq.SetModel.Nested.ModelNestedNormBlock MetaRocq.SetModel.Nested.NestedMvpNormPassOn.
Require MetaRocq.SetModel.Nested.NestedMvpZeta MetaRocq.SetModel.Nested.NestedMvpZetaTyping.
Require MetaRocq.SetModel.Nested.ModelNestedZetaBlock MetaRocq.SetModel.Nested.ModelNestedEnv.
Require MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornOrc MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKargs.
Require MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornPkAr.

Module ModelNestedBornArgs.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia.
Import MetaRocq.SetModel.Core.SetTheory MetaRocq.SetModel.Core.SetLogic.
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.Conversion.PCUICUnivSubstitutionConv MetaRocq.PCUIC.Syntax.PCUICLiftSubst.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.PCUICInductiveRenaming.
Import MetaRocq.SetModel.Mutual.FreshNameInvariance.
Import MetaRocq.SetModel.Nested.NestedFixedPoint MetaRocq.SetModel.Core.ModelSets MetaRocq.SetModel.Core.ModelPCUICLemmas MetaRocq.SetModel.Core.ModelInterp.
Import MetaRocq.SetModel.Core.ModelSound MetaRocq.SetModel.Mutual.ModelGlobal MetaRocq.SetModel.Core.ModelInductive MetaRocq.SetModel.Core.ModelTelescope MetaRocq.SetModel.Nested.ModelRealizedEnvironment.
Import MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.ModelNestedGenv MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMutualSyntax.
Import MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.Pipeline.NestedMvpNonUniform.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpNpCapSyn MetaRocq.SetModel.Nested.Pipeline.NestedMvpNpCapSynIx MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpCompileIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpIContainerIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpOrigIxChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornNoInner.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx.NestedMvpBornTwinsIx.
Import MetaRocq.SetModel.Nested.ModelNestedBlockRealization MetaRocq.SetModel.Nested.ModelGenericBlockRealization MetaRocq.SetModel.Nested.Pipeline.ModelNestedTauNewIndG MetaRocq.SetModel.Nested.ModelNestedNewInd MetaRocq.SetModel.Nested.ModelNestedIndexedRealization.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedTauNewIndG.ModelNestedFieldOkG.
Import MetaRocq.SetModel.Nested.ModelNestedTau MetaRocq.SetModel.Nested.ModelNestedTauCopy MetaRocq.SetModel.Nested.ModelNestedTauGenv MetaRocq.SetModel.Nested.ModelNestedTauCorr MetaRocq.SetModel.Nested.NestedMvpXOracle MetaRocq.SetModel.Nested.Pipeline.ModelNestedTauNp.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornBlock.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornNp MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKbxNp MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKbxTau MetaRocq.SetModel.Nested.Pipeline.ModelNestedKKBornFoldIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBeta2 MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornBlock MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxK MetaRocq.SetModel.Nested.Pipeline.NestedMvpNormGen.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKbxNp.ModelNestedBornKbx MetaRocq.SetModel.Nested.Pipeline.ModelNestedKKBornFoldIx.NestedMvpNormGenUpA MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornBlock.NestedMvpBornInstIx.
Import MetaRocq.SetModel.Nested.ModelNestedEnvCons MetaRocq.SetModel.Nested.NestedMvpNorm MetaRocq.SetModel.Nested.NestedMvpNormPass MetaRocq.SetModel.Nested.ModelNestedNormBlock MetaRocq.SetModel.Nested.NestedMvpNormPassOn MetaRocq.SetModel.Nested.NestedMvpZeta MetaRocq.SetModel.Nested.NestedMvpZetaTyping MetaRocq.SetModel.Nested.ModelNestedZetaBlock MetaRocq.SetModel.Nested.ModelNestedEnv.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornOrc MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKargs MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornPkAr.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKargs.ModelNestedBornCaps.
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

(** Run 236: with the joint component ([born_aliasg]). *)
Definition born_kbx_tau_argsxnkg (Tf : mvp_btab) kpm hkpm gs no hno xo hxo md' hX hpre hok fkn ci fok bnd idx pnoc gnoc cls clt nop udecl hnov
  hsort src_asm bnone bnoc hw0 blk wd hold hcok hccl hdeps hd1 rdf dk rk hkf hokb
  L (hL : LevelSet.Subset L (global_levels univs)) (hka : born_kargsb L Tf = true)
  md1 hu hrest hud hon hnc hz ne mono' hnov' cl1 clA cl1' clo g0 m0 m :=
  @born_kbx_tau_orcxkg orc hxf cf sb ftf ft2f univs retro rest kn X (born_caps_fn rest md gs Tf) hup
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
End ModelNestedBornArgs.

(* ---- run 212: host file ModelNestedBornCert.v ---- *)
(* run 212: libraries required by the merged modules below *)
Require Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia MetaRocq.SetModel.Core.SetTheory.
Require MetaRocq.SetModel.Core.SetLogic MetaRocq.Utils.utils MetaRocq.Common.config MetaRocq.PCUIC.PCUICAst.
Require MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping.
Require MetaRocq.PCUIC.Conversion.PCUICUnivSubstitutionConv MetaRocq.PCUIC.Syntax.PCUICLiftSubst.
Require MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.PCUICInductiveRenaming.
Require MetaRocq.SetModel.Mutual.FreshNameInvariance MetaRocq.SetModel.Nested.NestedFixedPoint.
Require MetaRocq.SetModel.Core.ModelSets MetaRocq.SetModel.Core.ModelPCUICLemmas MetaRocq.SetModel.Core.ModelInterp.
Require MetaRocq.SetModel.Core.ModelSound MetaRocq.SetModel.Mutual.ModelGlobal MetaRocq.SetModel.Core.ModelInductive.
Require MetaRocq.SetModel.Core.ModelTelescope MetaRocq.SetModel.Nested.ModelRealizedEnvironment.
Require MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.ModelNestedGenv.
Require MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMutualSyntax.
Require MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer.
Require MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpTarget.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpNonUniform MetaRocq.SetModel.Nested.Pipeline.NestedMvpNpCapSyn.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpNpCapSynIx MetaRocq.SetModel.Nested.NestedMvpShare.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpCompileIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpIContainerIx.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpOrigIxChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornNoInner MetaRocq.SetModel.Nested.ModelNestedBlockRealization.
Require MetaRocq.SetModel.Nested.ModelGenericBlockRealization MetaRocq.SetModel.Nested.Pipeline.ModelNestedTauNewIndG.
Require MetaRocq.SetModel.Nested.ModelNestedNewInd MetaRocq.SetModel.Nested.ModelNestedIndexedRealization.
Require MetaRocq.SetModel.Nested.ModelNestedTau MetaRocq.SetModel.Nested.ModelNestedTauCopy.
Require MetaRocq.SetModel.Nested.ModelNestedTauGenv MetaRocq.SetModel.Nested.ModelNestedTauCorr.
Require MetaRocq.SetModel.Nested.NestedMvpXOracle MetaRocq.SetModel.Nested.Pipeline.ModelNestedTauNp.
Require MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornBlock MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornNp.
Require MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKbxNp.
Require MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKbxTau MetaRocq.SetModel.Nested.Pipeline.ModelNestedKKBornFoldIx.
Require MetaRocq.SetModel.Nested.Pipeline.ModelNestedKKBornFoldIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBeta2.
Require MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornBlock MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxK MetaRocq.SetModel.Nested.Pipeline.NestedMvpNormGen.
Require MetaRocq.SetModel.Nested.ModelNestedEnvCons MetaRocq.SetModel.Nested.NestedMvpNorm.
Require MetaRocq.SetModel.Nested.NestedMvpNormPass MetaRocq.SetModel.Nested.ModelNestedNormBlock.
Require MetaRocq.SetModel.Nested.NestedMvpNormPassOn MetaRocq.SetModel.Nested.NestedMvpZeta.
Require MetaRocq.SetModel.Nested.NestedMvpZetaTyping MetaRocq.SetModel.Nested.ModelNestedZetaBlock.
Require MetaRocq.SetModel.Nested.ModelNestedEnv MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornOrc.
Require MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKargs MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornPkAr.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesIx MetaRocq.SetModel.Nested.NestedMvpCtorTyping.
Require Equations.Prop.Equations.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCopiesG.
Require MetaRocq.SafeChecker.GuardChecker.PCUICStructuralGuardCorrect.
Require MetaRocq.SafeChecker.GuardChecker.PCUICStructuralGuard MetaRocq.SetModel.Nested.Pipeline.NestedMvpNpIndSortsB.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpNpOnInd MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornPreG.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinalStepIx.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal.

Module ModelNestedBornArgsAr.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia.
Import MetaRocq.SetModel.Core.SetTheory MetaRocq.SetModel.Core.SetLogic.
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.Conversion.PCUICUnivSubstitutionConv MetaRocq.PCUIC.Syntax.PCUICLiftSubst.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.PCUICInductiveRenaming.
Import MetaRocq.SetModel.Mutual.FreshNameInvariance.
Import MetaRocq.SetModel.Nested.NestedFixedPoint MetaRocq.SetModel.Core.ModelSets MetaRocq.SetModel.Core.ModelPCUICLemmas MetaRocq.SetModel.Core.ModelInterp.
Import MetaRocq.SetModel.Core.ModelSound MetaRocq.SetModel.Mutual.ModelGlobal MetaRocq.SetModel.Core.ModelInductive MetaRocq.SetModel.Core.ModelTelescope MetaRocq.SetModel.Nested.ModelRealizedEnvironment.
Import MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.ModelNestedGenv MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMutualSyntax.
Import MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.Pipeline.NestedMvpNonUniform.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpNpCapSyn MetaRocq.SetModel.Nested.Pipeline.NestedMvpNpCapSynIx MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpCompileIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpIContainerIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpOrigIxChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx.NestedMvpBornTwinsIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornNoInner.
Import MetaRocq.SetModel.Nested.ModelNestedBlockRealization MetaRocq.SetModel.Nested.ModelGenericBlockRealization MetaRocq.SetModel.Nested.Pipeline.ModelNestedTauNewIndG MetaRocq.SetModel.Nested.Pipeline.ModelNestedTauNewIndG.ModelNestedFieldOkG MetaRocq.SetModel.Nested.ModelNestedNewInd MetaRocq.SetModel.Nested.ModelNestedIndexedRealization.
Import MetaRocq.SetModel.Nested.ModelNestedTau MetaRocq.SetModel.Nested.ModelNestedTauCopy MetaRocq.SetModel.Nested.ModelNestedTauGenv MetaRocq.SetModel.Nested.ModelNestedTauCorr MetaRocq.SetModel.Nested.NestedMvpXOracle MetaRocq.SetModel.Nested.Pipeline.ModelNestedTauNp.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornBlock.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornNp MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKbxNp MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKbxNp.ModelNestedBornKbx MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKbxTau MetaRocq.SetModel.Nested.Pipeline.ModelNestedKKBornFoldIx MetaRocq.SetModel.Nested.Pipeline.ModelNestedKKBornFoldIx.NestedMvpNormGenUpA MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBeta2 MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornBlock.NestedMvpBornInstIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxK MetaRocq.SetModel.Nested.Pipeline.NestedMvpNormGen.
Import MetaRocq.SetModel.Nested.ModelNestedEnvCons MetaRocq.SetModel.Nested.NestedMvpNorm MetaRocq.SetModel.Nested.NestedMvpNormPass MetaRocq.SetModel.Nested.ModelNestedNormBlock MetaRocq.SetModel.Nested.NestedMvpNormPassOn MetaRocq.SetModel.Nested.NestedMvpZeta MetaRocq.SetModel.Nested.NestedMvpZetaTyping MetaRocq.SetModel.Nested.ModelNestedZetaBlock MetaRocq.SetModel.Nested.ModelNestedEnv.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornOrc MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKargs MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKargs.ModelNestedBornCaps MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornPkAr MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesIx.NestedMvpBornArIx MetaRocq.SetModel.Nested.NestedMvpCtorTyping ModelNestedBornCert.ModelNestedBornArgs.
Set Default Goal Selector "!".
Module ModelNestedBornArgsAr (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornArgs.ModelNestedBornArgs Z C.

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
Section BornArgsAr.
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


(** Run 145: the key check widened by the arities-typed arm
    ([born_kargs_arb], ModelNestedBornPkAr) on every key; its key facts carry
    the arm predicate [born_pk_ar] (the old check is the first disjunct). *)
Definition born_kargsb_ar (L : LevelSet.t) (T : mvp_btab) : bool :=
  born_kargsb (orc := orc) sb ftf ft2f rest kn X L T || forallb (fun k => match mvp_container rest k with
    | Some cmd => born_kargs_arb (Some L) rest kn tg md mt (mvp_bcaps T k) k cmd
    | None => true end) (mvp_bkeys T).

Lemma born_hk_args_ar_t (T : mvp_btab) g0 (m0 : realized_env_model Σr g0)
  L (hL : LevelSet.Subset L (global_levels univs))
  (hud : on_udecl univs md.(ind_universes)) (fkn : fresh_global kn rest)
  (onI : on_inductive (pc := mvp_triv_pc) (lift_typing typing) (Σr, md.(ind_universes)) kn md)
  (hblk : NestedMvpTarget.mvp_block_okb md) (hpa : forallb is_assumption md.(ind_params))
  (hidx : NestedMvpCtorTyping.mvp_indexed_asmb orc hxf md)
  (hcps0 : md.(ind_bodies) = [] -> B.(bsh_cps) = [])
  (wfΣt : wf (arities_env (Σr, md.(ind_universes)) tg (mvp_bix_mt_old (ft := ftf rest kn tg md) (ft2 := ft2f rest kn tg md) sb rest kn tg md)).1) :
  born_kargsb_ar L T = true ->
  forall φ k cmd, In k (mvp_bkeys T) -> mvp_container rest k = Some cmd ->
  exists ue, mvp_ue_ok ue (global_ext_levels (Σt, φ)) /\
    BornPk.born_kargs Σt tg mt φ #|mvp_bcaps T k| (map nb_type (mvp_bcaps T k)) ue
      (born_pk_ar univs retro rest tg mt #|mvp_bcaps T k| (map nb_type (mvp_bcaps T k))) k.1.2 k.2
      (List.rev cmd.(ind_params)).
Proof.
  move=> /orP [h|/forallb_forall h] φ k cmd hk e.
  - destruct (born_hk_args_t (orc := orc) (hxf := hxf) (hpxs := hpxs) sb ftf ft2f univs retro rest kn X wfr mono T g0 m0 L hL h φ k cmd hk e) as [ue [hue ha]].
    exists ue. split; [exact hue|]. exact (BornPk.born_kargs_of_key_args _ _ _ _ _ _ _ _ _ _ _ ha).
  - move: (h k hk). rw e => ha.
    have monod : md.(ind_universes) = Monomorphic_ctx := eq_trans (mvp_np_md_universes X) mono.
    exists (Some L). split.
    { intros lv hlv. apply LevelSet.union_spec. right. exact (hL lv hlv). }
    refine (born_kargs_of_arb (ft := ftf rest kn tg md) (ft2 := ft2f rest kn tg md) sb univs retro rest kn tg md
      wfr hud fkn ftg onI hblk hpa hidx hcps0 monod (Some L) _ hL wfΣt g0 m0 Σt φ _ k cmd ha).
    rw monod. intros lv hlv. apply LevelSet.union_spec. right. exact (hL lv hlv).
Qed.

(** Run 147: the old statement, at the gate's born table. *)
Definition born_hk_args_ar := born_hk_args_ar_t B.(bsh_T).

End BornArgsAr.
End ModelNestedBornArgsAr.
End ModelNestedBornArgsAr.

Module ModelNestedBornArgsArX.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia.
Import MetaRocq.SetModel.Core.SetTheory MetaRocq.SetModel.Core.SetLogic.
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.Conversion.PCUICUnivSubstitutionConv MetaRocq.PCUIC.Syntax.PCUICLiftSubst.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.PCUICInductiveRenaming.
Import MetaRocq.SetModel.Mutual.FreshNameInvariance.
Import MetaRocq.SetModel.Nested.NestedFixedPoint MetaRocq.SetModel.Core.ModelSets MetaRocq.SetModel.Core.ModelPCUICLemmas MetaRocq.SetModel.Core.ModelInterp.
Import MetaRocq.SetModel.Core.ModelSound MetaRocq.SetModel.Mutual.ModelGlobal MetaRocq.SetModel.Core.ModelInductive MetaRocq.SetModel.Core.ModelTelescope MetaRocq.SetModel.Nested.ModelRealizedEnvironment.
Import MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.ModelNestedGenv MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMutualSyntax.
Import MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.Pipeline.NestedMvpNonUniform.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpNpCapSyn MetaRocq.SetModel.Nested.Pipeline.NestedMvpNpCapSynIx MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpCompileIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpIContainerIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpOrigIxChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx.NestedMvpBornTwinsIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornNoInner.
Import MetaRocq.SetModel.Nested.ModelNestedBlockRealization MetaRocq.SetModel.Nested.ModelGenericBlockRealization MetaRocq.SetModel.Nested.Pipeline.ModelNestedTauNewIndG MetaRocq.SetModel.Nested.Pipeline.ModelNestedTauNewIndG.ModelNestedFieldOkG MetaRocq.SetModel.Nested.ModelNestedNewInd MetaRocq.SetModel.Nested.ModelNestedIndexedRealization.
Import MetaRocq.SetModel.Nested.ModelNestedTau MetaRocq.SetModel.Nested.ModelNestedTauCopy MetaRocq.SetModel.Nested.ModelNestedTauGenv MetaRocq.SetModel.Nested.ModelNestedTauCorr MetaRocq.SetModel.Nested.NestedMvpXOracle MetaRocq.SetModel.Nested.Pipeline.ModelNestedTauNp.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornBlock.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornNp MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKbxNp MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKbxNp.ModelNestedBornKbx MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKbxTau MetaRocq.SetModel.Nested.Pipeline.ModelNestedKKBornFoldIx MetaRocq.SetModel.Nested.Pipeline.ModelNestedKKBornFoldIx.NestedMvpNormGenUpA MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBeta2 MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornBlock.NestedMvpBornInstIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxK MetaRocq.SetModel.Nested.Pipeline.NestedMvpNormGen.
Import MetaRocq.SetModel.Nested.ModelNestedEnvCons MetaRocq.SetModel.Nested.NestedMvpNorm MetaRocq.SetModel.Nested.NestedMvpNormPass MetaRocq.SetModel.Nested.ModelNestedNormBlock MetaRocq.SetModel.Nested.NestedMvpNormPassOn MetaRocq.SetModel.Nested.NestedMvpZeta MetaRocq.SetModel.Nested.NestedMvpZetaTyping MetaRocq.SetModel.Nested.ModelNestedZetaBlock MetaRocq.SetModel.Nested.ModelNestedEnv.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornOrc MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKargs MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKargs.ModelNestedBornCaps MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornPkAr MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesIx.NestedMvpBornArIx MetaRocq.SetModel.Nested.NestedMvpCtorTyping ModelNestedBornCert.ModelNestedBornArgs.
Import ModelNestedBornCert.ModelNestedBornArgsAr.
Set Default Goal Selector "!".
Module ModelNestedBornArgsArX (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornArgsAr.ModelNestedBornArgsAr Z C.

Import FX FX.BX FX.BX.BF FX.BX.BF.KE FX.BX.BF.KE.KM FX.BX.BF.KE.KM.E FX.BX.BF.KE.KM.E.L FX.BX.BF.KE.KM.E.TauSource.
Import FX.BX.BF.KE.KM.E.TauGenv FX.BX.BF.KE.KM.E.TauCorr FX.BX.BF.KE.KM.E.BornTau FX.BX.BF.KE.KM.E.BornHcorr FX.BX.BF.KE.KM.E.BornNp.
Import FX.BX.BF.KE.KM.E.TauGenvNp FX.BX.BF.KE.KM.E.TauCorrNp FX.BX.BF.KE.KM.E.BornCorrR FX.BX.BF.KE.KM.E.BornBlock.

(** * Run 146: [born_kbx_tau] at the arities-typed key arm

    [born_kbx_tau_argsx] instantiates the per-key argument predicate of
    [born_kbx_tau_orcx] at [born_pk_none]; here it is instantiated at
    [born_pk_ar] (ModelNestedBornPkAr), whose model facts need the block
    premises of the born target (on_udecl, on_inductive, closed parameters,
    the arities-env well-formedness).  New content only. *)
Section BornArgsArX.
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

Lemma born_hk_pm_ar_t (T : mvp_btab) caps
  (hud : on_udecl univs md.(ind_universes))
  (hoi : on_inductive (lift_typing typing) (Σr, mt.(ind_universes)) tg mt)
  (pclosed : tclosed (fun c => negb (c == tg)) 0 (ptel mt) = true)
  (hfree : forall k cmd, In k (mvp_bkeys T) -> mvp_container rest k = Some cmd ->
     forallb (tau_free tg 0) (map nb_type (mvp_bcaps T k)) = true) :
  forall g0, realized_env_model Σr g0 -> realized_env_model Σt (block_step g0 tg mt) ->
  let gt := block_step g0 tg mt in forall φ v, satisfies v (global_ext_constraints (Σt, φ)) ->
  forall Bs, #|Bs| = #|md.(ind_params)| -> pars_fit gt mt (subst_instance_valuation [] v) Bs ->
  forall k cmd, In k (mvp_bkeys T) -> mvp_container rest k = Some cmd ->
  BornPk.born_pk_ok gt tg mt caps v [] Bs #|mvp_bcaps T k| (map nb_type (mvp_bcaps T k))
    (born_pk_ar univs retro rest tg mt #|mvp_bcaps T k| (map nb_type (mvp_bcaps T k))).
Proof.
  move=> g0 m0 m gt φ v valid Bs Bsl fit k cmd hk e.
  have monot : mt.(ind_universes) = Monomorphic_ctx := eq_trans (mvp_np_md_universes X) mono.
  have Bsl' : #|Bs| = mt.(ind_npars).
  { rw Bsl. symmetry. exact (bix_mt_npars (ft := ftf rest kn tg md) (ft2 := ft2f rest kn tg md) sb rest kn tg md). }
  have hnp : forall j b, nth_error mt.(ind_bodies) j = Some b -> Sort.is_propositional b.(ind_sort) = false.
  { move=> j b hj. exact (proj1 (ibs_bodies _ _ sht j b hj)). }
  have := born_pk_ar_ok univs retro rest g0 tg mt caps φ wfr ftg m0 m hud hoi
    (or_introl (variant_arities tg mt)) (rm_ok _ _ m0) sht monot pclosed nopi hnp v valid Bs Bsl' fit
    (map nb_type (mvp_bcaps T k)) (hfree k cmd hk e).
  by rw length_map.
Qed.

(** Run 147: the old statement, at the gate's born table. *)
Definition born_hk_pm_ar := born_hk_pm_ar_t B.(bsh_T).

(** [born_kbx_tau_argsx] at [Pk := born_pk_ar]: the key check is the widened
    [born_kargsb_ar]; the extra premises are the born block facts. *)
Definition born_kbx_tau_argsx_arnk (Tf : mvp_btab) kpm hkpm gs no hno xo hxo md' hX hpre hok fkn ci fok bnd idx pnoc gnoc cls clt nop udecl hnov
  hsort src_asm bnone bnoc hw0 blk wd hold hcok hccl hdeps hd1 rdf dk rk hkf hokb
  L (hL : LevelSet.Subset L (global_levels univs))
  (hudm : on_udecl univs md.(ind_universes))
  (onI : on_inductive (pc := mvp_triv_pc) (lift_typing typing) (Σr, md.(ind_universes)) kn md)
  (hblk : NestedMvpTarget.mvp_block_okb md) (hpa : forallb is_assumption md.(ind_params))
  (hidx : NestedMvpCtorTyping.mvp_indexed_asmb orc hxf md)
  (hcps0 : md.(ind_bodies) = [] -> B.(bsh_cps) = [])
  (wfΣt : wf (arities_env (Σr, md.(ind_universes)) tg (mvp_bix_mt_old (ft := ftf rest kn tg md) (ft2 := ft2f rest kn tg md) sb rest kn tg md)).1)
  (hoi : on_inductive (lift_typing typing) (Σr, mt.(ind_universes)) tg mt)
  (pclosed : tclosed (fun c => negb (c == tg)) 0 (ptel mt) = true)
  (hka : born_kargsb_ar sb ftf ft2f rest kn X L Tf = true)
  md1 hu hrest hud hon hnc hz ne mono' hnov' cl1 clA cl1' clo g0 m0 m :=
  @born_kbx_tau_orcxk orc hxf cf sb ftf ft2f univs retro rest kn X (born_caps_fn rest md gs Tf) hup
    wfr sht mono nopi Tf kpm hkpm no hno xo hxo md' hX hpre hok fkn ci fok bnd idx pnoc gnoc cls clt nop udecl hnov
    hsort src_asm bnone bnoc hw0 blk wd hold hcok hccl hdeps hd1 rdf dk rk hkf
    (born_kcapsb_fn rest X gs Tf) hokb
    (fun _ k => born_pk_ar univs retro rest tg mt #|mvp_bcaps Tf k| (map nb_type (mvp_bcaps Tf k)))
    (fun _ k => born_pk_ar_nb univs retro rest tg mt #|mvp_bcaps Tf k| (map nb_type (mvp_bcaps Tf k)))
    (born_hk_pm_ar_t Tf (born_caps_fn rest md gs Tf) hudm hoi pclosed
       (born_hk_free rest kn Tf (born_kfactsb_free univs rest kn _ hkf)))
    (born_hk_args_ar_t sb ftf ft2f univs retro rest kn X wfr mono Tf g0 m0 L hL hudm fkn onI hblk hpa hidx hcps0 wfΣt hka)
    md1 hu hrest hud hon hnc hz ne mono' hnov' cl1 clA cl1' clo g0 m0 m.

(** Run 236: with the joint component ([born_aliasg]). *)
Definition born_kbx_tau_argsx_arnkg (Tf : mvp_btab) kpm hkpm gs no hno xo hxo md' hX hpre hok fkn ci fok bnd idx pnoc gnoc cls clt nop udecl hnov
  hsort src_asm bnone bnoc hw0 blk wd hold hcok hccl hdeps hd1 rdf dk rk hkf hokb
  L (hL : LevelSet.Subset L (global_levels univs))
  (hudm : on_udecl univs md.(ind_universes))
  (onI : on_inductive (pc := mvp_triv_pc) (lift_typing typing) (Σr, md.(ind_universes)) kn md)
  (hblk : NestedMvpTarget.mvp_block_okb md) (hpa : forallb is_assumption md.(ind_params))
  (hidx : NestedMvpCtorTyping.mvp_indexed_asmb orc hxf md)
  (hcps0 : md.(ind_bodies) = [] -> B.(bsh_cps) = [])
  (wfΣt : wf (arities_env (Σr, md.(ind_universes)) tg (mvp_bix_mt_old (ft := ftf rest kn tg md) (ft2 := ft2f rest kn tg md) sb rest kn tg md)).1)
  (hoi : on_inductive (lift_typing typing) (Σr, mt.(ind_universes)) tg mt)
  (pclosed : tclosed (fun c => negb (c == tg)) 0 (ptel mt) = true)
  (hka : born_kargsb_ar sb ftf ft2f rest kn X L Tf = true)
  md1 hu hrest hud hon hnc hz ne mono' hnov' cl1 clA cl1' clo g0 m0 m :=
  @born_kbx_tau_orcxkg orc hxf cf sb ftf ft2f univs retro rest kn X (born_caps_fn rest md gs Tf) hup
    wfr sht mono nopi Tf kpm hkpm no hno xo hxo md' hX hpre hok fkn ci fok bnd idx pnoc gnoc cls clt nop udecl hnov
    hsort src_asm bnone bnoc hw0 blk wd hold hcok hccl hdeps hd1 rdf dk rk hkf
    (born_kcapsb_fn rest X gs Tf) hokb
    (fun _ k => born_pk_ar univs retro rest tg mt #|mvp_bcaps Tf k| (map nb_type (mvp_bcaps Tf k)))
    (fun _ k => born_pk_ar_nb univs retro rest tg mt #|mvp_bcaps Tf k| (map nb_type (mvp_bcaps Tf k)))
    (born_hk_pm_ar_t Tf (born_caps_fn rest md gs Tf) hudm hoi pclosed
       (born_hk_free rest kn Tf (born_kfactsb_free univs rest kn _ hkf)))
    (born_hk_args_ar_t sb ftf ft2f univs retro rest kn X wfr mono Tf g0 m0 L hL hudm fkn onI hblk hpa hidx hcps0 wfΣt hka)
    md1 hu hrest hud hon hnc hz ne mono' hnov' cl1 clA cl1' clo g0 m0 m.

(** Run 187: the identity capture permutation instance. *)
Definition born_kbx_tau_argsx_arnt (Tf : mvp_btab) :=
  born_kbx_tau_argsx_arnk Tf (fun _ => None) (fun _ _ => eq_refl).

(** Run 173: the old statement, at the old conversion oracle. *)
Definition born_kbx_tau_argsx_art (Tf : mvp_btab) gs :=
  born_kbx_tau_argsx_arnt Tf gs (fun _ => mvp_nokdb (ft := ftf rest kn tg md) rest tg md)
    (born_hk_nok sb ftf ft2f univs retro rest kn X (born_caps_fn rest md gs Tf) wfr sht mono nopi).

Definition born_kbx_tau_argsx_ar := born_kbx_tau_argsx_art B.(bsh_T).

End BornArgsArX.
End ModelNestedBornArgsArX.
End ModelNestedBornArgsArX.

Module ModelNestedBornCertAr.
Import Equations.Prop.Equations.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia.
Import MetaRocq.SetModel.Core.SetTheory MetaRocq.SetModel.Core.SetLogic.
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.Conversion.PCUICUnivSubstitutionConv MetaRocq.PCUIC.Syntax.PCUICLiftSubst.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.PCUICInductiveRenaming.
Import MetaRocq.SetModel.Mutual.FreshNameInvariance.
Import MetaRocq.SetModel.Nested.NestedFixedPoint MetaRocq.SetModel.Core.ModelSets MetaRocq.SetModel.Core.ModelPCUICLemmas MetaRocq.SetModel.Core.ModelInterp.
Import MetaRocq.SetModel.Core.ModelSound MetaRocq.SetModel.Mutual.ModelGlobal MetaRocq.SetModel.Core.ModelInductive MetaRocq.SetModel.Core.ModelTelescope MetaRocq.SetModel.Nested.ModelRealizedEnvironment.
Import MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.ModelNestedGenv MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMutualSyntax.
Import MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.Pipeline.NestedMvpNonUniform.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpNpCapSyn MetaRocq.SetModel.Nested.Pipeline.NestedMvpNpCapSynIx MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpCompileIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpIContainerIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpOrigIxChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx.NestedMvpBornTwinsIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornNoInner.
Import MetaRocq.SetModel.Nested.ModelNestedBlockRealization MetaRocq.SetModel.Nested.ModelGenericBlockRealization MetaRocq.SetModel.Nested.Pipeline.ModelNestedTauNewIndG MetaRocq.SetModel.Nested.Pipeline.ModelNestedTauNewIndG.ModelNestedFieldOkG MetaRocq.SetModel.Nested.ModelNestedNewInd MetaRocq.SetModel.Nested.ModelNestedIndexedRealization.
Import MetaRocq.SetModel.Nested.ModelNestedTau MetaRocq.SetModel.Nested.ModelNestedTauCopy MetaRocq.SetModel.Nested.ModelNestedTauGenv MetaRocq.SetModel.Nested.ModelNestedTauCorr MetaRocq.SetModel.Nested.NestedMvpXOracle MetaRocq.SetModel.Nested.Pipeline.ModelNestedTauNp.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornBlock.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornNp MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKbxNp MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKbxNp.ModelNestedBornKbx MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKbxTau MetaRocq.SetModel.Nested.Pipeline.ModelNestedKKBornFoldIx MetaRocq.SetModel.Nested.Pipeline.ModelNestedKKBornFoldIx.NestedMvpNormGenUpA MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBeta2 MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornBlock.NestedMvpBornInstIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxK MetaRocq.SetModel.Nested.Pipeline.NestedMvpNormGen.
Import MetaRocq.SetModel.Nested.ModelNestedEnvCons MetaRocq.SetModel.Nested.NestedMvpNorm MetaRocq.SetModel.Nested.NestedMvpNormPass MetaRocq.SetModel.Nested.ModelNestedNormBlock MetaRocq.SetModel.Nested.NestedMvpNormPassOn MetaRocq.SetModel.Nested.NestedMvpZeta MetaRocq.SetModel.Nested.NestedMvpZetaTyping MetaRocq.SetModel.Nested.ModelNestedZetaBlock MetaRocq.SetModel.Nested.ModelNestedEnv.
Import ModelNestedBornCert.ModelNestedBornArgsArX MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesIx.NestedMvpBornArIx MetaRocq.SetModel.Nested.NestedMvpCtorTyping MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCopiesG.
Import MetaRocq.SafeChecker.GuardChecker.PCUICStructuralGuardCorrect MetaRocq.SafeChecker.GuardChecker.PCUICStructuralGuard.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpNpIndSortsB MetaRocq.SetModel.Nested.Pipeline.NestedMvpNpOnInd MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornPreG MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinalStepIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx.NestedMvpIndexed3 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal MetaRocq.SetModel.Nested.NestedMvpNormPass.
Set Default Goal Selector "!".
Module ModelNestedBornCertAr (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornArgsArX.ModelNestedBornArgsArX Z C.
Import FX FX.BX FX.BX.BF FX.BX.BF.KE FX.BX.BF.KE.KM FX.BX.BF.KE.KM.E FX.BX.BF.KE.KM.E.L FX.BX.BF.KE.KM.E.TauSource.
Import FX.BX.BF.KE.KM.E.TauGenv FX.BX.BF.KE.KM.E.TauCorr FX.BX.BF.KE.KM.E.BornTau FX.BX.BF.KE.KM.E.BornHcorr FX.BX.BF.KE.KM.E.BornNp.
Import FX.BX.BF.KE.KM.E.TauGenvNp FX.BX.BF.KE.KM.E.TauCorrNp FX.BX.BF.KE.KM.E.BornCorrR FX.BX.BF.KE.KM.E.BornBlock.

(** * Run 146: the born block facts of the arities-typed key arm

    [born_kbx_tau_argsx_ar] needs, besides the gate, the typing facts of
    the non-uniform pass [md] and of the born target [mt] (on_inductive, the
    arities env).  They are read off the gate exactly as in
    [mvp_kkbx_born_core] (ModelNestedKKBornFoldIx), at the default
    positivity criterion.  New content only. *)
Section BornCertAr.
Context {orc : NestedMvpInfer.mvp_orc} {hxf : NestedMvpIContainer.mvp_hxf} {cf : checker_flags}.
Context {hpxs : NestedMvpIContainer.mvp_px_sound hxf}.
Context (sb wd : bool)
  (ftf : global_declarations -> kername -> kername -> mutual_inductive_body -> mvp_ftab)
  (ft2f : global_declarations -> kername -> kername -> mutual_inductive_body -> mvp_ftab2)
  (Lff : global_declarations -> kername -> mutual_inductive_body -> mutual_inductive_body -> mvp_btab -> LevelSet.t).
Context (univs : ContextSet.t) (retro : Retroknowledge.t).
Context {hup : NestedMvpInfer.mvp_up_sound univs.2}.

Lemma born_cert_ar_facts rest kn md' X
  (hgate : mvp_kkbx_born_okb (orc := orc) (cf := cf) sb wd ftf ft2f Lff univs retro rest kn md' = true)
  (hpre : mvp_kkbx_pre rest kn md' = Some (mvp_np_md X)) :
  let md := mvp_np_md X in
  let tg := mvp_target_name rest kn in
  let B := mvp_kkbx_bshare (orc := orc) sb ftf ft2f rest kn md in
  let mt := B.(bsh_mt) in
  let Σr := mk_global_env univs rest retro in
  wf Σr -> fresh_global kn rest -> on_udecl univs md'.(ind_universes) ->
  on_inductive (lift_typing typing) (Σr, md'.(ind_universes)) kn md' ->
  mvp_ue_ok (Some (Lff rest kn md' md B.(bsh_T))) (global_ext_levels (Σr, md.(ind_universes))) ->
  on_udecl univs md.(ind_universes) ×
  on_inductive (pc := mvp_triv_pc) (lift_typing typing) (Σr, md.(ind_universes)) kn md ×
  NestedMvpTarget.mvp_block_okb md × (forallb is_assumption md.(ind_params) = true) ×
  NestedMvpCtorTyping.mvp_indexed_asmb orc hxf md × (md.(ind_bodies) = [] -> B.(bsh_cps) = []) ×
  wf (arities_env (Σr, md.(ind_universes)) tg (mvp_bix_mt_old (ft := ftf rest kn tg md) (ft2 := ft2f rest kn tg md) sb rest kn tg md)).1 ×
  on_inductive (lift_typing typing) (Σr, mt.(ind_universes)) tg mt.
Proof.
  intros md tg B mt Σ0 w fkn hud onI hue.
  have hgate' := hgate.
  move: hgate'. rw /mvp_kkbx_born_okb hpre.
  move=> /andP [/andP [/andP [/andP [hnp hchk] hwu] hside] /andP [hck _]].
  have onIn := np_on_inductive_b (orc := orc) (cf := cf) (gc := structural_guard_checker) (pc := pcuic_positivity_criterion)
    (pst := mvp_kkbxd_pst) (hnpos := mvp_np_pos_pcuic) (gcc := structural_guard_checker_correct)
    Σ0 kn md' hnp (hup := hup) w hud fkn onI hchk hwu hside.
  have eun := mvp_np_md_universes md'.
  have wn : wf (mk_global_env univs ((kn, InductiveDecl (mvp_np_md md')) :: rest) retro).
  { have wd1 := w. destruct wd1 as [hu hd]. split; [exact hu|]. cbn. constructor; [exact hd|].
    constructor; [exact fkn| |]; cbn; rw eun; [exact hud|exact onIn]. }
  have hpx := mvp_born_pre_env_upa_ex rest kn (mvp_np_md md') md hpre.
  have onI2 := mvp_born_pre_oi_g (gcc := structural_guard_checker_correct) (pcd := pcuic_positivity_criterion)
    (pstd := mvp_kkbxd_pst) univs retro rest kn (mvp_np_md md') md wn hpx.
  have hu2 : md.(ind_universes) = (mvp_np_md md').(ind_universes)
    := mvp_born_pre_univ_g rest kn (mvp_np_md md') md hpx.
  rw eun in hu2, onI2. rw -hu2 in onI2, hud.
  move: hck. rw /mvp_kkbx_stepchk. cbn zeta.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [hpa hit] hfin] hsrc] hblk] hidx] hcs0] hok] hc0] hic] hk2] hty] hlate] hlead] hsorts] hccl] hcaps] hdeps] hidxi] hokk].
  have ftg : fresh_global tg rest := mvp_target_name_fresh rest kn.
  have ne : kn <> tg by (intros e'; exact (mvp_target_name_neq rest kn (eq_sym e'))).
  have hbod := mvp_born_ix_final_bodies_g (ft := ftf rest kn tg md) (ft2 := ft2f rest kn tg md)
    (gc := structural_guard_checker) (pc := mvp_triv_pc) (pst := mvp_triv_pst) (gcc := structural_guard_checker_correct)
    Σ0 kn tg md sb (Lff rest kn md' md) hcs0 w mvp_triv_accepts hud fkn ftg ne onI2 hsrc hblk hpa hidx hue hok hc0 hic hk2 hty
    (wd := wd) hlate hlead hsorts hccl hcaps hdeps hidxi hokk.
  destruct (nested_target_step_born_final_ix (ft := ftf rest kn tg md) (ft2 := ft2f rest kn tg md) orc (pc := mvp_triv_pc)
    sb (Lff rest kn md' md) univs retro rest kn md w mvp_triv_accepts hud fkn onI2 hpa hit hfin (hbod hup hpxs))
    as [wft [onT [[hsup hpl] hsh]]].
  have wfΣt := NestedMvpBornCopiesG.mvp_born_g_target_arities_wf (ft := ftf rest kn tg md) (ft2 := ft2f rest kn tg md)
    (gc := structural_guard_checker) (pc := mvp_triv_pc) (pst := mvp_triv_pst) (gcc := structural_guard_checker_correct)
    Σ0 kn tg md sb (Lff rest kn md' md) _ (mvp_bshare_ix_origs_length sb rest kn tg md) hcs0 (hup := hup) (hpxs := hpxs)
    w mvp_triv_accepts hud fkn ftg onI2 hpa (mvp_indexed_capb3_asmb _ _ _ _ hidx) hue hfin.
  exact (hud, (onI2, (hblk, (hpa, (mvp_indexed_capb3_asmb _ _ _ _ hidx, (mvp_born_cps0b_spec md _ hc0, (wfΣt, onT))))))).
Qed.

End BornCertAr.
End ModelNestedBornCertAr.
End ModelNestedBornCertAr.

(* ---- run 212: host file ModelNestedBornCert.v ---- *)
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
From MetaRocq.SetModel Require Import NestedMvpCompileIx NestedMvpIContainerIx NestedMvpOrigIxChecks NestedMvpShareIx NestedMvpBornNoInner.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx.NestedMvpBornTwinsIx.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelGenericBlockRealization ModelNestedTauNewIndG ModelNestedNewInd ModelNestedIndexedRealization.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedTauNewIndG.ModelNestedFieldOkG.
From MetaRocq.SetModel Require Import ModelNestedTau ModelNestedTauCopy ModelNestedTauGenv ModelNestedTauCorr NestedMvpXOracle ModelNestedTauNp.
From MetaRocq.SetModel Require Import ModelNestedBornBlock.
From MetaRocq.SetModel Require Import ModelNestedBornNp ModelNestedBornKbxNp ModelNestedBornKbxTau ModelNestedKKBornFoldIx NestedMvpBornBeta2 ModelNestedBornBlock NestedMvpBornChecks NestedMvpBornIxK NestedMvpNormGen.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKbxNp.ModelNestedBornKbx MetaRocq.SetModel.Nested.Pipeline.ModelNestedKKBornFoldIx.NestedMvpNormGenUpA MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornBlock.NestedMvpBornInstIx.
From MetaRocq.SetModel Require Import ModelNestedEnvCons NestedMvpNorm NestedMvpNormPass ModelNestedNormBlock NestedMvpNormPassOn NestedMvpZeta NestedMvpZetaTyping ModelNestedZetaBlock ModelNestedEnv.
From MetaRocq.SetModel Require Import NestedMvpBornPerm.
From MetaRocq.SetModel Require Import ModelNestedBornOrc ModelNestedBornKargs ModelNestedBetaInst.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKargs.ModelNestedBornCaps ModelNestedBornCert.ModelNestedBornArgs.
Import ModelNestedBornCert.ModelNestedBornArgsAr ModelNestedBornCert.ModelNestedBornCertAr.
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
(** Run 236: with the joint component ([born_aliasg]). *)
Theorem born_cert_tautg (tuf : born_tsel) (csel asel psel : bool) (rest : global_declarations) (kn : kername) (md' X md1 : mutual_inductive_body)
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
    born_aliasg g0 g' kn tg mtb #|md'.(ind_bodies)| (mk_global_env univs rest retro).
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
    exact (born_kbx_tau_argsx_arnkg sb ftf ft2f univs retro rest kn X wfr sht mono nopi Tu (born_kpms psel rest (mvp_np_md X) (mvp_kkbx_bshare (orc := orc) sb ftf ft2f rest kn (mvp_np_md X)).(bsh_mt) Tu
      (mvp_kkbx_bshare (orc := orc) sb ftf ft2f rest kn (mvp_np_md X)).(bsh_sh).(msh_keys))
    (born_kpms_pk psel rest (mvp_np_md X) (mvp_kkbx_bshare (orc := orc) sb ftf ft2f rest kn (mvp_np_md X)).(bsh_mt) Tu
      (mvp_kkbx_bshare (orc := orc) sb ftf ft2f rest kn (mvp_np_md X)).(bsh_sh).(msh_keys))
    #|mvp_np_gs X|
    (fun _ => born_nos ftf rest kn X csel ue) (born_hk_noks sb ftf ft2f univs retro rest kn X _ wfr sht mono nopi csel ue hue)
    (fun _ => born_xos csel ue rest) (born_hk_xoks sb ftf ft2f univs retro rest kn X _ wfr csel ue hue) md'
    hX hpre hok fkn ci fok bnd idx pnoc gnoc cls clt nop udecl hnov hsort src_asm bnone bnoc hw0 blk wd
    hold hcok hccl hdeps hd1 rdf dk (fun k => rk (proj1_sig k)) hkf hokb L hL hudm onI hblk hpa hidx hcps0 wfΣt hoi hpcl hka
    md1 hu hrest hud hon hnc hz ne mono' hnov' cl1 clA cl1' clo g0 m0 m).
  - exact (born_kbx_tau_argsxnkg sb ftf ft2f univs retro rest kn X wfr sht mono nopi Tu (born_kpms psel rest (mvp_np_md X) (mvp_kkbx_bshare (orc := orc) sb ftf ft2f rest kn (mvp_np_md X)).(bsh_mt) Tu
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
  destruct (born_cert_tautg tuf csel asel psel rest kn md' X md1 hX hz ue L rdf dk rk hgate hxb hue2
    wfr fkn sht hue hL udecl hw0 hu hrest hud hon clA cl1' g0 m0 m) as [gb [R a]].
  exists gb. exact (R, a.1).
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

(** Run 236: with the joint component ([born_aliasg]). *)
Theorem born_cert_tau_fttg {ft : mvp_ftab} (tuf : born_tsel) (csel asel psel : bool) (rest : global_declarations) (kn : kername) (md' X md1 : mutual_inductive_body)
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
    born_aliasg g g' kn tg mt #|md'.(ind_bodies)| (mk_global_env univs rest retro).
Proof.
  have hpre := born_cert_prest tuf csel asel psel rest kn md' X md1 ue L rdf dk rk hxb.
  cbv zeta. rw (born_cert_block (ft := ft) rest kn md' _ hpre).
  have h := born_cert_tautg tuf csel asel psel rest kn md' X md1 hX hz ue L rdf dk rk hgate hxb hue2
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

(** Run 236: with the joint component ([born_aliasg]). *)
Definition born_kkbx_certtg {ft : mvp_ftab} (tuf : born_tsel) (csel asel psel : bool) (rest : global_declarations) (kn : kername) (md' X md1 : mutual_inductive_body)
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
  mvp_kkbx_certg (orc := orc) (ft := ft) (cf := cf) sb ftf ft2f Lff univs retro rest kn md' :=
  {| kbg_cert := born_kkbx_certt (ft := ft) tuf csel asel psel rest kn md' X md1 hX hz ue L rdf dk rk hgate hxb hue2
       wfr fkn sht hue hL udecl hw0 hu hrest hud hon clA cl1';
     kbg_tau := born_cert_tau_fttg (ft := ft) tuf csel asel psel rest kn md' X md1 hX hz ue L rdf dk rk hgate hxb (fun _ => hue2)
       wfr fkn sht hue hL udecl hw0 hu hrest hud hon clA cl1' |}.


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

(** Run 236: with the joint component ([born_aliasg]). *)
Definition born_kkbx_cert_wftg {ft : mvp_ftab} (tuf : born_tsel) (csel asel psel : bool) (rest : global_declarations) (kn : kername) (md' X md1 : mutual_inductive_body)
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
  mvp_kkbx_certg (orc := orc) (ft := ft) (cf := cf) sb ftf ft2f Lff univs retro rest kn md'.
Proof.
  have [hu0 hd] := wk. have hu : on_global_univs univs by destruct hu0. cbn in hd. depelim hd. destruct o as [fkn ud hud hon].
  have wfr : wf (mk_global_env univs rest retro) by split.
  have udecl : on_udecl univs X.(ind_universes).
  { have [e1 e2] := born_cert_xbt_mono tuf csel asel psel rest kn md' X md1 ue L rdf dk rk hxb.
    rw e1 -e2. exact hud. }
  exact (born_kkbx_certtg (ft := ft) tuf csel asel psel rest kn md' X md1 hX hz ue L rdf dk rk hgate hxb hue2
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
