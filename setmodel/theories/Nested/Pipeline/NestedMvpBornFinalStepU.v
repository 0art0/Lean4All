(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes.
Require MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping MetaRocq.PCUIC.PCUICAst.
Require MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification.
Require MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.SafeChecker.GuardChecker.PCUICStructuralGuardCorrect.
Require MetaRocq.SetModel.Mutual.SupportedSpec MetaRocq.SetModel.Nested.SupportedNestedSpec.
Require MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpTarget.
Require MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornNu MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBeta2.
Require MetaRocq.SetModel.Nested.ModelNestedGenv MetaRocq.SetModel.Nested.ModelNestedBlockRealization.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinal MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinalStep.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornOrigBx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinalU2 Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
(** * Run 127 (T4): the born step at the final acceptance without the body premise

    [mvp_born_final_extrab] bundles every decidable check that
    [mvp_born_final_bodies_of] (NestedMvpBornBodiesFinal.v) needs beyond
    the acceptance [mvp_born_okb_final]:
    - the source checks [mvp_source_okb], [mvp_block_okb], [mvp_indexed_capb];
    - the originals checks [mvp_orig_orderb] (the late and lead conjuncts of
      [mvp_order_capb]), [mvp_copy_sorts_okb], [mvp_caps_closedb],
      [mvp_caps_okb], [mvp_deps_gokb true];
    - the old-key cap check [mvp_born_oldkeyb] and [mvp_born_cps0b];
    - the per-key / per-constructor checks [mvp_born_keys_chkb];
    - the field typing bundle [mvp_born_tyck_allb] at [mvp_tab_levels_e].
    With it, [nested_target_step_born_final_u] is the born step with no
    undischarged premise, at the level table [Lf := mvp_tab_levels_e rest md0 md]
    (the level set of the long test, [md0] being the source block).
    The block is built and checked under one oracle.  Nothing is wired
    into the gate. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification PCUICPositivityDefault.
From MetaRocq.SafeChecker Require Import PCUICStructuralGuardCorrect.
From MetaRocq.SetModel Require Import SupportedSpec SupportedNestedSpec NestedMvpCompile NestedMvpTarget NestedMvpInfer
  NestedMvpIContainer NestedMvpBorn NestedMvpBornChecks NestedMvpBornNu NestedMvpBornBeta2
  ModelNestedGenv ModelNestedBlockRealization NestedMvpBornFinal NestedMvpBornFinalStep
  NestedMvpBornOrigBx NestedMvpBornBodiesFinal.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal.NestedMvpBornTyckAll MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal.NestedMvpEnvLevels.
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".

Section FinalStepU.
Context {cf : checker_flags} {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.

(** The bundle of the added decidable checks, on given born data [b]
    ([mvp_born_final_extrab_at]), and at the emitted data. *)
Definition mvp_born_final_extrab_at (sb : bool) (D : global_declarations) (kn target : kername)
  (md : mutual_inductive_body) (b : mvp_bshared) : bool :=
  mvp_source_okb md && mvp_block_okb md && mvp_indexed_capb D kn target md &&
  mvp_orig_orderb D kn target md && mvp_copy_sorts_okb D kn target md &&
  mvp_caps_closedb D kn target md && mvp_caps_okb D kn target md && mvp_deps_gokb true D kn target md &&
  mvp_born_oldkeyb D kn target md b.(bsh_T) && mvp_born_cps0b md b.(bsh_cps) &&
  mvp_born_keys_chkb sb D target md b &&
  mvp_born_tyck_allb sb D target md (mvp_tab_levels_e D md md b.(bsh_T)) b.

Definition mvp_born_final_extrab (sb : bool) (D : global_declarations) (kn target : kername)
  (md : mutual_inductive_body) : bool :=
  mvp_born_final_extrab_at sb D kn target md (mvp_bshare_bixk_n3 sb D kn target md).

(** The body premise from the acceptance and the bundle. *)
Theorem mvp_born_final_bodies_u {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect} {hpxs : mvp_px_sound hxf} (sb : bool) (Σ0 : global_env) kn target md md0
  {hup : mvp_up_sound (global_constraints Σ0)} :
  let Lf := fun T => mvp_tab_levels_e Σ0.(declarations) md0 md T in
  wf (positivity_criterion := pcuic_positivity_criterion) Σ0 -> accepts_production_positivity pc ->
  on_udecl Σ0.(universes) md.(ind_universes) ->
  fresh_global kn Σ0.(declarations) -> fresh_global target Σ0.(declarations) -> kn <> target ->
  on_inductive (lift_typing typing) (Σ0, md.(ind_universes)) kn md ->
  on_udecl Σ0.(universes) md0.(ind_universes) ->
  on_inductive (lift_typing typing) (Σ0, md0.(ind_universes)) kn md0 ->
  forallb is_assumption md.(ind_params) ->
  mvp_born_okb_final sb Σ0.(declarations) kn target md Lf (mvp_bshare_bixk_n3 sb Σ0.(declarations) kn target md) ->
  mvp_born_final_extrab sb Σ0.(declarations) kn target md ->
  mvp_born_final_bodies orc sb Σ0 kn target md.
Proof.
  intros Lf wfp acc hud fkn ftg ne onI hud0 onI0 hpa hok hx.
  have wfΣ0 : wf Σ0 := wf_production_transfer acc Σ0 wfp.
  pose proof (mvp_tab_levels_e_ue_ok (pst := pst) (gcc := gcc) Σ0 kn kn md md0 wfΣ0 hud fkn onI hud0 fkn onI0
    (mvp_bshare_bixk_n3 sb Σ0.(declarations) kn target md).(bsh_T) md.(ind_universes) Σ0 eq_refl) as hue.
  move: hx; rw /mvp_born_final_extrab /mvp_born_final_extrab_at.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP
    [hsrc hblk] hidx] hord] hsorts] hccl] hcaps] hdeps] hokk] hcps0b] hkeys] htyall].
  exact (mvp_born_final_bodies_of (pst := pst) (gcc := gcc) Σ0 kn target md sb Lf (hup := hup) wfp acc hud fkn ftg ne onI
    hsrc hblk hpa hidx hue hok (hpxs := hpxs) (wd := true) hord hsorts hccl hcaps hdeps hokk hcps0b hkeys htyall).
Qed.

(** The born step with no undischarged premise (one oracle). *)
Theorem nested_target_step_born_final_u {pc : PositivityCriterion} {pst : PositivityStable}
  {hpxs : mvp_px_sound hxf} (sb : bool) univs retro rest kn md md0 {hup : mvp_up_sound univs.2} :
  let Σ0 := mk_global_env univs rest retro in
  let tg := mvp_target_name rest kn in
  let b := mvp_bshare_bixk_n3 sb rest kn tg md in
  let mt := b.(bsh_mt) in
  let Lf := fun T => mvp_tab_levels_e rest md0 md T in
  wf (positivity_criterion := pcuic_positivity_criterion) Σ0 -> accepts_production_positivity pc ->
  on_udecl univs md.(ind_universes) ->
  fresh_global kn rest ->
  on_inductive (pc := pc) (lift_typing typing) (Σ0, md.(ind_universes)) kn md ->
  on_udecl univs md0.(ind_universes) ->
  on_inductive (pc := pc) (lift_typing typing) (Σ0, md0.(ind_universes)) kn md0 ->
  forallb is_assumption md.(ind_params) ->
  mvp_born_origs_itargetb rest kn tg md ->
  mvp_born_okb_final sb rest kn tg md Lf b ->
  mvp_born_final_extrab sb rest kn tg md ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro) ×
  (on_inductive (pc := pcuic_positivity_criterion) (lift_typing typing) (Σ0, md.(ind_universes)) tg mt ×
   (supported_decl tg mt /\ plain_decl tg mt) ×
   (forall sel, iblock_shape mt sel)).
Proof.
  intros Σ0 tg b mt Lf wfr acc hud fkn onI hud0 onI0 hpa ho hok hx.
  have ftg : fresh_global tg rest := mvp_target_name_fresh rest kn.
  have ne : kn <> tg by (intros e; exact (mvp_target_name_neq rest kn (eq_sym e))).
  have hbodies := mvp_born_final_bodies_u (gcc := structural_guard_checker_correct) (pst := pst) (hpxs := hpxs)
    sb Σ0 kn tg md md0 (hup := hup) wfr acc hud fkn ftg ne onI hud0 onI0 hpa hok hx.
  exact (nested_target_step_born_final orc sb Lf univs retro rest kn md wfr acc hud fkn onI hpa ho hok hbodies).
Qed.

End FinalStepU.

Module NestedMvpBornFinalStepU2.
(** * Run 128: the born step at the final acceptance from the weaker bundle

    [mvp_born_final_extrab2] is [mvp_born_final_extrab]
    (NestedMvpBornFinalStepU.v) with [mvp_born_keys_chkb2] instead of
    [mvp_born_keys_chkb] (no [mvp_copy_orderb], [mvp_fix_leqb2], see
    NestedMvpBornBodiesFinalU2.v); the container shape of the keys is the
    separate premise [mvp_born_final_icontb] (to be replaced for
    non-uniform-parameter keys).  Old implies new
    ([mvp_born_final_extrab2_of]).  [nested_target_step_born_final_u2] is
    [nested_target_step_born_final_u] from the new premises.  Nothing is
    wired into the gate. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification MetaRocq.PCUIC.PCUICPositivityDefault.
Import MetaRocq.SafeChecker.GuardChecker.PCUICStructuralGuardCorrect.
Import MetaRocq.SetModel.Mutual.SupportedSpec MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornNu MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBeta2 MetaRocq.SetModel.Nested.ModelNestedGenv MetaRocq.SetModel.Nested.ModelNestedBlockRealization MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinal MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinalStep MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornOrigBx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal.NestedMvpBornTyckAll MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal.NestedMvpEnvLevels MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinalU2.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.

Set Default Goal Selector "!".

Section FinalStepU2.
Context {cf : checker_flags} {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.

(** The bundle of the added decidable checks with the weaker key checks
    [mvp_born_keys_chkb2]; the container-shape check of the keys
    [mvp_born_keys_icontb] is a separate premise. *)
Definition mvp_born_final_extrab2_at (sb : bool) (D : global_declarations) (kn target : kername)
  (md : mutual_inductive_body) (b : mvp_bshared) : bool :=
  mvp_source_okb md && mvp_block_okb md && mvp_indexed_capb D kn target md &&
  mvp_orig_orderb D kn target md && mvp_copy_sorts_okb D kn target md &&
  mvp_caps_closedb D kn target md && mvp_caps_okb D kn target md && mvp_deps_gokb true D kn target md &&
  mvp_born_oldkeyb D kn target md b.(bsh_T) && mvp_born_cps0b md b.(bsh_cps) &&
  mvp_born_keys_chkb2 sb D target md b &&
  mvp_born_tyck_allb sb D target md (mvp_tab_levels_e D md md b.(bsh_T)) b.

Definition mvp_born_final_extrab2 (sb : bool) (D : global_declarations) (kn target : kername)
  (md : mutual_inductive_body) : bool :=
  mvp_born_final_extrab2_at sb D kn target md (mvp_bshare_bixk_n3 sb D kn target md).

Definition mvp_born_final_icontb (sb : bool) (D : global_declarations) (kn target : kername)
  (md : mutual_inductive_body) : bool :=
  mvp_born_keys_icontb D (mvp_bshare_bixk_n3 sb D kn target md).

(** Old implies new. *)
Lemma mvp_born_final_extrab2_of sb D kn target md :
  mvp_born_final_extrab sb D kn target md -> mvp_born_final_extrab2 sb D kn target md && mvp_born_final_icontb sb D kn target md.
Proof.
  rw /mvp_born_final_extrab /mvp_born_final_extrab_at /mvp_born_final_extrab2 /mvp_born_final_extrab2_at /mvp_born_final_icontb.
  move=> /andP [/andP [h hk] ->]. move: (mvp_born_keys_chkb2_of _ _ _ _ _ hk) => /andP [-> ->].
  by rw h.
Qed.

(** The body premise from the acceptance and the bundle. *)
Theorem mvp_born_final_bodies_u2 {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect} {hpxs : mvp_px_sound hxf} (sb : bool) (Σ0 : global_env) kn target md md0
  {hup : mvp_up_sound (global_constraints Σ0)} :
  let Lf := fun T => mvp_tab_levels_e Σ0.(declarations) md0 md T in
  wf (positivity_criterion := pcuic_positivity_criterion) Σ0 -> accepts_production_positivity pc ->
  on_udecl Σ0.(universes) md.(ind_universes) ->
  fresh_global kn Σ0.(declarations) -> fresh_global target Σ0.(declarations) -> kn <> target ->
  on_inductive (lift_typing typing) (Σ0, md.(ind_universes)) kn md ->
  on_udecl Σ0.(universes) md0.(ind_universes) ->
  on_inductive (lift_typing typing) (Σ0, md0.(ind_universes)) kn md0 ->
  forallb is_assumption md.(ind_params) ->
  mvp_born_okb_final sb Σ0.(declarations) kn target md Lf (mvp_bshare_bixk_n3 sb Σ0.(declarations) kn target md) ->
  mvp_born_final_extrab2 sb Σ0.(declarations) kn target md ->
  mvp_born_final_icontb sb Σ0.(declarations) kn target md ->
  mvp_born_final_bodies orc sb Σ0 kn target md.
Proof.
  intros Lf wfp acc hud fkn ftg ne onI hud0 onI0 hpa hok hx hic.
  have wfΣ0 : wf Σ0 := wf_production_transfer acc Σ0 wfp.
  pose proof (mvp_tab_levels_e_ue_ok (pst := pst) (gcc := gcc) Σ0 kn kn md md0 wfΣ0 hud fkn onI hud0 fkn onI0
    (mvp_bshare_bixk_n3 sb Σ0.(declarations) kn target md).(bsh_T) md.(ind_universes) Σ0 eq_refl) as hue.
  move: hx; rw /mvp_born_final_extrab2 /mvp_born_final_extrab2_at.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP
    [hsrc hblk] hidx] hord] hsorts] hccl] hcaps] hdeps] hokk] hcps0b] hkeys] htyall].
  exact (mvp_born_final_bodies_of_u2 (pst := pst) (gcc := gcc) Σ0 kn target md sb Lf (hup := hup) wfp acc hud fkn ftg ne onI
    hsrc hblk hpa hidx hue hok (hpxs := hpxs) (wd := true) hord hsorts hccl hcaps hdeps hokk hcps0b hic hkeys htyall).
Qed.

(** The born step with no undischarged premise (one oracle). *)
Theorem nested_target_step_born_final_u2 {pc : PositivityCriterion} {pst : PositivityStable}
  {hpxs : mvp_px_sound hxf} (sb : bool) univs retro rest kn md md0 {hup : mvp_up_sound univs.2} :
  let Σ0 := mk_global_env univs rest retro in
  let tg := mvp_target_name rest kn in
  let b := mvp_bshare_bixk_n3 sb rest kn tg md in
  let mt := b.(bsh_mt) in
  let Lf := fun T => mvp_tab_levels_e rest md0 md T in
  wf (positivity_criterion := pcuic_positivity_criterion) Σ0 -> accepts_production_positivity pc ->
  on_udecl univs md.(ind_universes) ->
  fresh_global kn rest ->
  on_inductive (pc := pc) (lift_typing typing) (Σ0, md.(ind_universes)) kn md ->
  on_udecl univs md0.(ind_universes) ->
  on_inductive (pc := pc) (lift_typing typing) (Σ0, md0.(ind_universes)) kn md0 ->
  forallb is_assumption md.(ind_params) ->
  mvp_born_origs_itargetb rest kn tg md ->
  mvp_born_okb_final sb rest kn tg md Lf b ->
  mvp_born_final_extrab2 sb rest kn tg md ->
  mvp_born_final_icontb sb rest kn tg md ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro) ×
  (on_inductive (pc := pcuic_positivity_criterion) (lift_typing typing) (Σ0, md.(ind_universes)) tg mt ×
   (supported_decl tg mt /\ plain_decl tg mt) ×
   (forall sel, iblock_shape mt sel)).
Proof.
  intros Σ0 tg b mt Lf wfr acc hud fkn onI hud0 onI0 hpa ho hok hx hic.
  have ftg : fresh_global tg rest := mvp_target_name_fresh rest kn.
  have ne : kn <> tg by (intros e; exact (mvp_target_name_neq rest kn (eq_sym e))).
  have hbodies := mvp_born_final_bodies_u2 (gcc := structural_guard_checker_correct) (pst := pst) (hpxs := hpxs)
    sb Σ0 kn tg md md0 (hup := hup) wfr acc hud fkn ftg ne onI hud0 onI0 hpa hok hx hic.
  exact (nested_target_step_born_final orc sb Lf univs retro rest kn md wfr acc hud fkn onI hpa ho hok hbodies).
Qed.

End FinalStepU2.
End NestedMvpBornFinalStepU2.
