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
From MetaRocq.SetModel Require Import ModelNestedBornOrc ModelNestedBornCaps ModelNestedBornPkAr NestedMvpBornArIx NestedMvpCtorTyping ModelNestedBornArgs.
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
  - move: (h k hk). rewrite e => ha.
    have monod : md.(ind_universes) = Monomorphic_ctx := eq_trans (mvp_np_md_universes X) mono.
    exists (Some L). split.
    { intros lv hlv. apply LevelSet.union_spec. right. exact (hL lv hlv). }
    refine (born_kargs_of_arb (ft := ftf rest kn tg md) (ft2 := ft2f rest kn tg md) sb univs retro rest kn tg md
      wfr hud fkn ftg onI hblk hpa hidx hcps0 monod (Some L) _ hL wfΣt g0 m0 Σt φ _ k cmd ha).
    rewrite monod. intros lv hlv. apply LevelSet.union_spec. right. exact (hL lv hlv).
Qed.

(** Run 147: the old statement, at the gate's born table. *)
Definition born_hk_args_ar := born_hk_args_ar_t B.(bsh_T).

End BornArgsAr.
End ModelNestedBornArgsAr.
