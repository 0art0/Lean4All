(* Distributed under the terms of the MIT license. *)
(** * Run 136: the born target step of the regrouped block, bodies discharged

    [nested_target_step_born_final_np_ix]: [nested_target_step_born_final_np]
    (NestedMvpBornFinalStepNp.v) at one oracle, with its premise
    [mvp_born_final_bodies_g] discharged by [mvp_born_ix_final_bodies_g]
    (NestedMvpBornBodiesIx.v): the bodies of the G2 block at [mvp_np_md md]
    follow from the decidable checks of that theorem (the ix order/side
    checks of the originals, [mvp_born_oldkeyb_ix], the run-135 copy checks
    on [mvp_bshare_ix_old], [mvp_indexed_capb3]).  [on_inductive] at the
    regrouped block comes from [np_on_inductive_b]. Additive. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICClosed PCUICTyping
  PCUICGuardSpecification PCUICWfUniverses PCUICWeakeningTyp PCUICPositivityDefault.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax
  NestedMutualTyping NestedMutualChecking NestedStagedTyping
  NestedMvpCompile NestedMvpCvLead NestedMvpTarget NestedMvpInfer NestedMvpIContainer NestedMvpILead
  NestedMvpCtorTyping NestedMvpShare NestedMvpBorn NestedMvpBornChecks NestedMvpBornIxW NestedMvpBornNu
  NestedMvpArgSOpenD15 NestedMvpBornBeta2 NestedMvpBornKey NestedMvpBornGxS NestedMvpBornL11 NestedMvpBornN15
  NestedMvpBornFinal NestedMvpBornArityN2 NestedMvpBornArityFinal NestedMvpBornArity NestedMvpBornLevels
  NestedMvpBodyCheck NestedMvpBornCtorN2 NestedMvpBornFinalStep
  NestedMvpCapT NestedMvpBornOrigBx NestedMvpBornValidN2 NestedMvpBornCtorAsm NestedMvpBornBodyFinal
  NestedMvpBornTyckAll NestedMvpBornFieldCkC NestedMvpUeMono NestedMvpBornCtorN15
  NestedMvpBornLp NestedMvpEnvLevels NestedMvpFixLeq NestedMvpFixN2 NestedMvpBornLeadN2 NestedMvpBornLeadGx2 NestedMvpBornLx
  NestedMvpBornN2Bridge NestedMvpBornOld NestedMvpBornTyping NestedMvpBornChecksN3 NestedMvpLateG NestedMvpBornCtor
  NestedMvpBornBodiesFinal NestedMvpFixLeq2 NestedMvpBornBodyFinalU2.
From MetaRocq.SetModel Require Import NestedMvpCompileIx NestedMvpShareIx NestedMvpBornArIx NestedMvpBodyCheckAr NestedMvpBornCopiesG NestedMvpBornCopiesIx
  NestedMvpIndexed3 NestedMvpBornCopiesG.
From MetaRocq.SafeChecker Require Import PCUICStructuralGuardCorrect PCUICStructuralGuard.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelNestedGenv NestedSupportedTarget NestedMvpNonUniform NestedMvpNonUniformCheck2 NestedMvpNpOnInd NestedMvpNpIndSortsB NestedMvpBornFinalStepNp NestedMvpBornFinalStepIx.
From MetaRocq.SetModel Require Import NestedMvpOrigIxChecks NestedMvpOrigIxChecks2 NestedMvpBornOrigIx NestedMvpBornTwinsIx NestedMvpBornBodiesIx NestedMvpIndexed3 NestedMvpBornOrigCv NestedMvpBornCopiesIx NestedMvpBornBodiesFinalU2.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section StepNpIx.
Context {cf : checker_flags} {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}
  {pst : PositivityStable} {hpxs : mvp_px_sound hxf}.

Theorem nested_target_step_born_final_np_ix
  (sb : bool) (Lf : mvp_btab -> LevelSet.t) univs retro rest kn md (wd : bool) :
  let Σ0 := mk_global_env univs rest retro in
  let md' := mvp_np_md md in
  let tg := mvp_target_name rest kn in
  let b := mvp_bshare_bixk_n3_ix sb rest kn tg md' in
  let bo := mvp_bshare_ix_old Σ0 kn tg md' sb in
  let ik := mvp_inner_keys_ix rest kn tg md' in
  let mt := b.(bsh_mt) in
  mvp_np_okbw md = true ->
  mvp_up_sound (global_constraints Σ0) ->
  wf (positivity_criterion := pcuic_positivity_criterion) Σ0 ->
  on_udecl univs md.(ind_universes) ->
  fresh_global kn rest ->
  on_inductive (pc := pcuic_positivity_criterion) (lift_typing typing) (Σ0, md.(ind_universes)) kn md ->
  mvp_np_checkb2 rest kn md ->
  mvp_np_wfub (arities_env (Σ0, md.(ind_universes)) kn md') md' ->
  mvp_np_sideb (global_ext_constraints (Σ0, md.(ind_universes))) md ->
  mvp_born_origs_itargetb_g tg md' b.(bsh_sh).(msh_origs) ->
  mvp_born_okb_final sb rest kn tg md' Lf b ->
  (* the bodies checks *)
  mvp_source_okb md' -> mvp_block_okb md' -> mvp_indexed_capb3 rest kn tg md' ->
  mvp_ue_ok (Some (Lf b.(bsh_T))) (global_ext_levels (Σ0, md'.(ind_universes))) ->
  mvp_born_consb_t rest md' [] b.(bsh_T) ->
  mvp_born_okb_final sb rest kn tg md' Lf bo ->
  mvp_born_cps0b md' b.(bsh_cps) ->
  NestedMvpBornBodiesFinalU2.mvp_born_keys_icontb rest bo ->
  NestedMvpBornBodiesFinalU2.mvp_born_keys_chkb2 sb rest tg md' bo ->
  mvp_born_tyck_allb sb rest tg md' (mvp_tab_levels_e rest md' md' b.(bsh_T)) bo ->
  mvp_late_okb_ix rest kn tg md' ik mvp_dx (mvp_late_cv3 rest kn md') ->
  mvp_orig_lead_ix rest kn tg md' ik (mvp_late_cv3 rest kn md') ->
  mvp_copy_sorts_ix rest kn tg md' ik ->
  mvp_caps_closed_ix rest kn tg md' ik ->
  mvp_caps_ok_ix rest kn tg md' ik -> mvp_deps_gokb_ix rest kn tg md' ik wd ->
  mvp_indexed_cvb_ix rest kn tg md' (mvp_late_cv3 rest kn md') ->
  mvp_born_oldkeyb_ix rest kn tg md' b.(bsh_T) ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro) ×
  (on_inductive (pc := pcuic_positivity_criterion) (lift_typing typing) (Σ0, md.(ind_universes)) tg mt ×
   (supported_decl tg mt /\ plain_decl tg mt) ×
   (forall sel, iblock_shape mt sel)).
Proof.
  intros Σ0 md' tg b bo ik mt hok hup wfΣ0 hud fkn onI hchk hwu hside hit hfin
    hsrc hblk hidx hue hcs0 hokb hc0 hic hk2 hty hlate hlead hsorts hccl hcaps hdeps hidxi hokk.
  have onI' := np_on_inductive_b (orc := orc) (cf := cf) (gc := structural_guard_checker) (pc := pcuic_positivity_criterion) (pst := pst) (hnpos := mvp_np_pos_pcuic) (gcc := structural_guard_checker_correct) Σ0 kn md hok (hup := hup) wfΣ0 hud fkn onI hchk hwu hside.
  have e := mvp_np_md_universes md.
  have hud' : on_udecl univs md'.(ind_universes) by rewrite /md' e.
  have onI2 : on_inductive (pc := pcuic_positivity_criterion) (lift_typing typing) (Σ0, md'.(ind_universes)) kn md'
    by rewrite /md' e; exact onI'.
  have hbod := @mvp_born_ix_final_bodies_g orc hxf ft ft2 cf structural_guard_checker pcuic_positivity_criterion pst
    structural_guard_checker_correct Σ0 kn tg md' sb Lf hcs0 hup hpxs wfΣ0 (fun _ _ _ _ _ h => h) hud' fkn
    (mvp_target_name_fresh rest kn) (fun h => mvp_target_name_neq rest kn (eq_sym h)) onI2 hsrc hblk
    (mvp_np_md_assumptions md hok) hidx hue hokb hc0 hic hk2 hty wd hlate hlead hsorts hccl hcaps hdeps hidxi hokk.
  exact (@nested_target_step_born_final_np orc cf orc ft ft2 hxf pst sb Lf univs retro rest kn md
    hok hup wfΣ0 hud fkn onI hchk hwu hside hit hfin hbod).
Qed.
End StepNpIx.
