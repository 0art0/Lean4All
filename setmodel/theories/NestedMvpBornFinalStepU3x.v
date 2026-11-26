(* Distributed under the terms of the MIT license. *)
(** * Run 129: the born step at the final acceptance from the bundle extrab3

    [mvp_born_final_extrab3] is [mvp_born_final_extrab2]
    (NestedMvpBornFinalStepU2.v) with the originals check
    [mvp_orig_orderb3] (late fields under [mvp_late_cv3], which adds the
    oracle [mvp_cv_d11] of NestedMvpConvRup3.v) instead of
    [mvp_orig_orderb].  [nested_target_step_born_final_u3] is
    [nested_target_step_born_final_u2] from the new bundle.  Nothing is
    wired into the gate. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification PCUICPositivityDefault.
From MetaRocq.SafeChecker Require Import PCUICStructuralGuardCorrect.
From MetaRocq.SetModel Require Import SupportedSpec SupportedNestedSpec NestedMvpCompile NestedMvpTarget NestedMvpInfer
  NestedMvpIContainer NestedMvpBorn NestedMvpBornChecks NestedMvpBornNu NestedMvpBornBeta2
  ModelNestedGenv ModelNestedBlockRealization NestedMvpBornFinal NestedMvpBornFinalStep
  NestedMvpBornOrigBx NestedMvpBornTyckAll NestedMvpEnvLevels NestedMvpBornBodiesFinal
  NestedMvpBornBodiesFinalU2 NestedMvpBornFinalStepU
  NestedMvpBornFinalStepU2 NestedMvpBornOrigCv NestedMvpBornBodiesFinalU3.
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".
From MetaRocq.SetModel Require Import NestedMvpBornFinalStepU3 NestedMvpIndexed3 NestedMvpBornTwinsIx NestedMvpBornBodiesFinalU3I5.

(** Run 135: twin of NestedMvpBornFinalStepU3.v whose bundle reads the indexed
    check at the late oracle ([mvp_indexed_capb3]) and the order check with the
    lead at [mvp_late_cv3] ([mvp_orig_orderb4]); both are implied by the old
    ones ([mvp_indexed_capb3_of_capb], [mvp_orig_orderb4_of_3]). *)
Section FinalStepU3x.
Context {cf : checker_flags} {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.

(** The bundle of the added decidable checks with the weaker key checks
    [mvp_born_keys_chkb2]; the container-shape check of the keys
    [mvp_born_keys_icontb] is a separate premise. *)
Definition mvp_born_final_extrab4_at (sb : bool) (D : global_declarations) (kn target : kername)
  (md : mutual_inductive_body) (b : mvp_bshared) : bool :=
  mvp_source_okb md && mvp_block_okb md && mvp_indexed_capb3 D kn target md &&
  mvp_orig_orderb4 D kn target md && mvp_copy_sorts_okb D kn target md &&
  mvp_caps_closedb D kn target md && mvp_caps_okb D kn target md && mvp_deps_gokb true D kn target md &&
  mvp_born_oldkeyb D kn target md b.(bsh_T) && mvp_born_cps0b md b.(bsh_cps) &&
  mvp_born_keys_chkb2 sb D target md b &&
  mvp_born_tyck_allb sb D target md (mvp_tab_levels_e D md md b.(bsh_T)) b.

Definition mvp_born_final_extrab4 (sb : bool) (D : global_declarations) (kn target : kername)
  (md : mutual_inductive_body) : bool :=
  mvp_born_final_extrab4_at sb D kn target md (mvp_bshare_bixk_n3 sb D kn target md).

(** The body premise from the acceptance and the bundle. *)
Theorem mvp_born_final_bodies_u3x {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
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
  mvp_born_final_extrab4 sb Σ0.(declarations) kn target md ->
  mvp_born_final_icontb sb Σ0.(declarations) kn target md ->
  mvp_born_final_bodies orc sb Σ0 kn target md.
Proof.
  intros Lf wfp acc hud fkn ftg ne onI hud0 onI0 hpa hok hx hic.
  have wfΣ0 : wf Σ0 := wf_production_transfer acc Σ0 wfp.
  pose proof (mvp_tab_levels_e_ue_ok (pst := pst) (gcc := gcc) Σ0 kn kn md md0 wfΣ0 hud fkn onI hud0 fkn onI0
    (mvp_bshare_bixk_n3 sb Σ0.(declarations) kn target md).(bsh_T) md.(ind_universes) Σ0 eq_refl) as hue.
  move: hx; rewrite /mvp_born_final_extrab4 /mvp_born_final_extrab4_at.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP
    [hsrc hblk] hidx] hord] hsorts] hccl] hcaps] hdeps] hokk] hcps0b] hkeys] htyall].
  exact (NestedMvpBornBodiesFinalU3I5.mvp_born_final_bodies_of_u3 (pst := pst) (gcc := gcc) Σ0 kn target md sb Lf (hup := hup) wfp acc hud fkn ftg ne onI
    hsrc hblk hpa hidx hue hok (hpxs := hpxs) (wd := true) hord hsorts hccl hcaps hdeps hokk hcps0b hic hkeys htyall).
Qed.

(** The born step with no undischarged premise (one oracle). *)
Theorem nested_target_step_born_final_u3x {pc : PositivityCriterion} {pst : PositivityStable}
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
  mvp_born_final_extrab4 sb rest kn tg md ->
  mvp_born_final_icontb sb rest kn tg md ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro) ×
  (on_inductive (pc := pcuic_positivity_criterion) (lift_typing typing) (Σ0, md.(ind_universes)) tg mt ×
   (supported_decl tg mt /\ plain_decl tg mt) ×
   (forall sel, iblock_shape mt sel)).
Proof.
  intros Σ0 tg b mt Lf wfr acc hud fkn onI hud0 onI0 hpa ho hok hx hic.
  have ftg : fresh_global tg rest := mvp_target_name_fresh rest kn.
  have ne : kn <> tg by (intros e; exact (mvp_target_name_neq rest kn (eq_sym e))).
  have hbodies := mvp_born_final_bodies_u3x (gcc := structural_guard_checker_correct) (pst := pst) (hpxs := hpxs)
    sb Σ0 kn tg md md0 (hup := hup) wfr acc hud fkn ftg ne onI hud0 onI0 hpa hok hx hic.
  exact (nested_target_step_born_final orc sb Lf univs retro rest kn md wfr acc hud fkn onI hpa ho hok hbodies).
Qed.

(** The old bundle implies the new one. *)
Lemma mvp_born_final_extrab4_of_3 sb D kn target md :
  mvp_born_final_extrab3 sb D kn target md -> mvp_born_final_extrab4 sb D kn target md.
Proof.
  rewrite /mvp_born_final_extrab3 /mvp_born_final_extrab4 /mvp_born_final_extrab3_at /mvp_born_final_extrab4_at.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP
    [h1 h2] h3] h4] h5] h6] h7] h8] h9] h10] h11] h12].
  rewrite h1 h2 (mvp_indexed_capb3_of_capb _ _ _ _ h3) (mvp_orig_orderb4_of_3 _ _ _ _ h4) h5 h6 h7 h8 h9 h10 h11 h12.
  reflexivity.
Qed.

End FinalStepU3x.
