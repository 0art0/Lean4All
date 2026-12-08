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
From MetaRocq.SetModel Require Import ModelNestedBornArgsAr.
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
