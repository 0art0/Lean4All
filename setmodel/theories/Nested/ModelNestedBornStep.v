(** * Run 69: the born compiled target at the fresh target name

    Functor-free part of the born analogue of [nested_target_step_cap_gen]
    (ModelNestedEnv.v): the born block, at [mvp_target_name], extends the
    environment well-formedly, is plain supported, and has the indexed block
    shape.  The remaining step ([G.realized_cons_block]) is one line inside
    the [ModelNestedEnv] functor and is left to the gate switch (item 3). *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICPositivityDefault.
From MetaRocq.SafeChecker Require Import PCUICStructuralGuardCorrect.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMvpCompile NestedMvpTarget
  NestedMvpInfer NestedSupportedTarget ModelNestedBlockRealization NestedMvpShare NestedMvpBornChecks
  NestedMvpBornBody ModelNestedGenv NestedMutualDeclarations NestedMutualSyntax NestedMvpBorn.

Theorem nested_target_step_born_env {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}
  {cf : checker_flags} {pc : PositivityCriterion} {pst : PositivityStable}
  univs retro rest kn md {hup : mvp_up_sound univs.2} {hpxs : mvp_px_sound hxf} :
  let Σ0 := mk_global_env univs rest retro in
  let tg := mvp_target_name rest kn in
  let b := mvp_bshare rest kn tg md in
  let mt := nested_declaration_block tg md.(ind_universes) (mvp_params md) (mvp_originals rest kn tg md)
    (mvp_copies_T rest tg md b.(bsh_sh).(msh_ik) b.(bsh_sh).(msh_keys) b.(bsh_T)) in
  wf (positivity_criterion := pcuic_positivity_criterion) Σ0 -> accepts_production_positivity pc ->
  on_udecl univs md.(ind_universes) ->
  fresh_global kn rest ->
  on_inductive (pc := pc) (lift_typing typing) (Σ0, md.(ind_universes)) kn md ->
  mvp_source_okb md -> mvp_block_okb md -> forallb is_assumption md.(ind_params) ->
  mvp_indexed_capb rest kn tg md ->
  mvp_fields_okb rest kn tg md -> mvp_order_capb rest kn tg md -> mvp_copy_sorts_okb rest kn tg md ->
  mvp_caps_okb rest kn tg md -> mvp_deps_capb rest kn tg md ->
  mvp_born_okb_bsh rest kn tg md b ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro) ×
  (on_inductive (pc := pcuic_positivity_criterion) (lift_typing typing) (Σ0, md.(ind_universes)) tg mt ×
   (supported_decl tg mt /\ plain_decl tg mt) ×
   (forall sel, iblock_shape mt sel)).
Proof.
  intros Σ0 tg b mt wfr acc hud fkn onI hsrc hblk hpa hidx hfo hord hsorts hcaps hdeps hok.
  have ftg : fresh_global tg rest := mvp_target_name_fresh rest kn.
  have ne : kn <> tg by (intros e; exact (mvp_target_name_neq rest kn (eq_sym e))).
  exact (mvp_born_target_environment (gcc := structural_guard_checker_correct) (pst := pst) (wd := true)
    univs retro rest kn tg md wfr acc hud fkn ftg ne onI hsrc hblk hpa hidx hfo hord hsorts hcaps hdeps hok).
Qed.
