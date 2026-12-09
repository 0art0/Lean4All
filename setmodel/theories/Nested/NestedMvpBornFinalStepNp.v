(* Distributed under the terms of the MIT license. *)
(** * Run 135 (A5): the born target step of the regrouped block

    [nested_target_step_born_final_np]: the G2 born step of
    [nested_target_step_born_final_ix] at the regrouped block
    [mvp_np_md md], with its [on_inductive] premise discharged from that of
    the source block by [np_on_inductive_b] (the sound re-check
    [mvp_np_checkb2], the universe check [mvp_np_wfub] and the side check
    [mvp_np_sideb]) and its parameters premise from [mvp_np_okbw]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification PCUICPositivityDefault PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICUnivSubstitutionConv PCUICInductiveRenaming.
From MetaRocq.SafeChecker Require Import PCUICStructuralGuardCorrect.
From MetaRocq.SetModel Require Import SupportedNestedSpec
  NestedMutualDeclarations NestedMutualSyntax NestedMutualTyping
  NestedMvpCompile NestedMvpCvLead NestedMvpTarget NestedMvpInfer NestedMvpIContainer
  NestedMvpCtorTyping NestedMvpShare NestedMvpBorn NestedMvpBornChecks NestedMvpConv
  NestedMvpBornIxC NestedMvpBornIxW NestedMvpBornBeta2 NestedMvpBornNu NestedMvpShareChecks NestedMvpBornChecksN3
  NestedMvpBornLevels NestedMvpBornIxAll NestedMvpBetaChain NestedMvpBornSortEq NestedMvpBornUp
  NestedMvpArgsMt NestedMvpArgUp NestedMvpArgSOpen NestedMvpArgSOpenZ NestedMvpBornN5
  NestedMvpRechainD NestedMvpRechainTyping NestedMvpArgSOpenZ11 NestedMvpCopyArity NestedMvpArgSOpenZ12
  NestedMvpBornN12 NestedMvpArgSOpenZ13 NestedMvpBornN14 NestedMvpArgSOpenZ14 NestedMvpArgSOpenD15 NestedMvpBornN15 NestedMvpConvRup NestedMvpBornGx NestedMvpILead
  NestedMvpBornTyping NestedMvpBornIdx NestedMvpBornCtor NestedMvpBornOld NestedMvpBornGxS NestedMvpBornLx NestedMvpBornKeyS NestedMvpLateG NestedMvpBornLeadGx NestedMvpInferP NestedMvpBornLp NestedMvpConvRup2 NestedMvpBornL10 NestedMvpBetaMt NestedMvpBornMt NestedMvpConvD10 NestedMvpBornL11
  NestedMvpBornFields NestedMvpBornMtB NestedMvpBornLeadGx2.
Import MetaRocq.SetModel.Nested.NestedMvpBornN14.NestedMvpBornN13 MetaRocq.SetModel.Nested.NestedMvpBornChecks.NestedMvpBornLeadX MetaRocq.SetModel.Nested.NestedMvpBornMtB.NestedMvpBornCtorB.
From MetaRocq.SetModel Require Import NestedMvpBodyCheck NestedSupportedTarget ModelNestedBlockRealization NestedMvpBornBody ModelNestedGenv.
From MetaRocq.SetModel Require Import NestedMutualChecking NestedStagedTyping NestedInductiveRenaming NestedMvpTyping
  NestedMvpNorm NestedMvpNormPass NestedMvpNctConv NestedMvpXOracle
  NestedMvpBetaX NestedMvpXOracleS NestedMvpBornL12 NestedMvpBornL15 NestedMvpBornFinal.
Import MetaRocq.SetModel.Nested.NestedMvpXOracleS.NestedMvpXOracleSTyp.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.SetModel Require Import NestedMvpBornFinalStep NestedMvpShareIx.
Set Default Goal Selector "!".
From MetaRocq.Common Require Import UniversesDec.
From MetaRocq.SafeChecker Require Import PCUICStructuralGuard.
From MetaRocq.SetModel Require Import NestedMvpNonUniform NestedMvpNonUniformCheck2 NestedMvpNonUniformCheck2Sound
  NestedMvpNpOnInd NestedMvpNpIndSortsB NestedMvpBornFinalStepIx.
Import MetaRocq.SetModel.Nested.NestedMvpNpIndSortsB.NestedMvpNpIndSorts.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Lemma mvp_np_md_assumptions md : mvp_np_okbw md = true -> forallb is_assumption (mvp_np_md md).(ind_params).
Proof.
  intros h. rw (mvp_np_md_params_w md h) /mvp_np_params.
  move: h; rw /mvp_np_okbw => /andP [_ ha].
  rw -(firstn_skipn (mvp_np_k md) (ind_params md)) forallb_app in ha.
  by move/andP: ha => [_ hb].
Qed.

Section StepNp.
Context (orc0 : mvp_orc).
Context {cf : checker_flags} {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}
  {pst : PositivityStable}.

Theorem nested_target_step_born_final_np
  (sb : bool) (Lf : mvp_btab -> LevelSet.t) univs retro rest kn md :
  let Σ0 := mk_global_env univs rest retro in
  let md' := mvp_np_md md in
  let tg := mvp_target_name rest kn in
  let b := mvp_bshare_bixk_n3_ix (orc := orc0) sb rest kn tg md' in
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
  mvp_born_final_bodies_g Σ0 kn tg md' b.(bsh_sh).(msh_origs) b.(bsh_cps) ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro) ×
  (on_inductive (pc := pcuic_positivity_criterion) (lift_typing typing) (Σ0, md.(ind_universes)) tg mt ×
   (supported_decl tg mt /\ plain_decl tg mt) ×
   (forall sel, iblock_shape mt sel)).
Proof.
  intros Σ0 md' tg b mt hok hup wfΣ0 hud fkn onI hchk hwu hside hit hfin hbod.
  have onI' := np_on_inductive_b (orc := orc) (cf := cf) (gc := structural_guard_checker) (pc := pcuic_positivity_criterion) (pst := pst) (hnpos := mvp_np_pos_pcuic) (gcc := structural_guard_checker_correct) Σ0 kn md hok (hup := hup) wfΣ0 hud fkn onI hchk hwu hside.
  have e := mvp_np_md_universes md.
  have := nested_target_step_born_final_ix orc0 (pc := pcuic_positivity_criterion) sb Lf univs retro rest kn md'
    wfΣ0 (fun _ _ _ h => h) ltac:(rw /md' e; exact hud) fkn ltac:(rw /md' e; exact onI')
    (mvp_np_md_assumptions md hok) hit hfin hbod.
  rw /md' e. exact.
Qed.
End StepNp.
