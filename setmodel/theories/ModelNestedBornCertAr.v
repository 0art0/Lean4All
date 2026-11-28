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
From MetaRocq.SetModel Require Import ModelNestedBornArgsArX NestedMvpBornArIx NestedMvpCtorTyping NestedMvpBornCopiesG.
From MetaRocq.SafeChecker Require Import PCUICStructuralGuardCorrect PCUICStructuralGuard.
From MetaRocq.SetModel Require Import NestedMvpNpIndSortsB NestedMvpNpOnInd NestedMvpBornPreG NestedMvpBornBodiesIx NestedMvpBornFinalStepIx NestedMvpIndexed3 NestedMvpBornBodiesFinal NestedMvpNormPass.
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
  move: hgate'. rewrite /mvp_kkbx_born_okb hpre.
  move=> /andP [/andP [/andP [/andP [hnp hchk] hwu] hside] /andP [hck _]].
  have onIn := np_on_inductive_b (orc := orc) (cf := cf) (gc := structural_guard_checker) (pc := pcuic_positivity_criterion)
    (pst := mvp_kkbxd_pst) (hnpos := mvp_np_pos_pcuic) (gcc := structural_guard_checker_correct)
    Σ0 kn md' hnp (hup := hup) w hud fkn onI hchk hwu hside.
  have eun := mvp_np_md_universes md'.
  have wn : wf (mk_global_env univs ((kn, InductiveDecl (mvp_np_md md')) :: rest) retro).
  { have wd1 := w. destruct wd1 as [hu hd]. split; [exact hu|]. cbn. constructor; [exact hd|].
    constructor; [exact fkn| |]; cbn; rewrite eun; [exact hud|exact onIn]. }
  have hpx := mvp_born_pre_env_upa_ex rest kn (mvp_np_md md') md hpre.
  have onI2 := mvp_born_pre_oi_g (gcc := structural_guard_checker_correct) (pcd := pcuic_positivity_criterion)
    (pstd := mvp_kkbxd_pst) univs retro rest kn (mvp_np_md md') md wn hpx.
  have hu2 : md.(ind_universes) = (mvp_np_md md').(ind_universes)
    := mvp_born_pre_univ_g rest kn (mvp_np_md md') md hpx.
  rewrite eun in hu2, onI2. rewrite -hu2 in onI2, hud.
  move: hck. rewrite /mvp_kkbx_stepchk. cbn zeta.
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
    Σ0 kn tg md sb (Lff rest kn md' md) _ (mvp_bshare_ix_origs_length sb rest kn tg md) hcs0 (hup := hup)
    w mvp_triv_accepts hud fkn ftg onI2 hpa (mvp_indexed_capb3_asmb _ _ _ _ hidx) hue hfin.
  exact (hud, (onI2, (hblk, (hpa, (mvp_indexed_capb3_asmb _ _ _ _ hidx, (mvp_born_cps0b_spec md _ hc0, (wfΣt, onT))))))).
Qed.

End BornCertAr.
End ModelNestedBornCertAr.
