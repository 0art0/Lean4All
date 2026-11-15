(* Distributed under the terms of the MIT license. *)
(** * The nested extension step (route (b), M6 option (B))

    Step B2 of the M6 plan of [NESTED_MODEL_HANDOFF.md]: for an MVP
    restricted nested block [kn] over [rest], the compiled target block
    [mt := mvp_compile rest kn tg md] at the fresh name
    [tg := mvp_target_name rest kn] extends any realized model [g] of [rest]
    to a realized model [block_step g tg mt] of [(tg, mt) :: rest]. This is
    the generic plain extension ([ModelGenericBlocks.G.realized_cons_block])
    fed with the target facts of [mvp_compiled_target_environment]. *)

From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICPositivityDefault.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard.
From MetaRocq.SetModel Require Import SetTheory SetLogic SupportedSpec SupportedDec NestedMvpCompile
  SupportedNestedSpec NestedMvpTarget NestedMvpBodyCheck ModelNestedGenv ModelGenericBlocks.
From MetaRocq.SafeChecker Require Import PCUICStructuralGuardCorrect.

Set Default Goal Selector "!".

Module ModelNestedStep (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelGenericBlocks.ModelGenericBlocks Z C.
Import L.
Section WithOrc1.
Context {orc : NestedMvpInfer.mvp_orc} {ft : NestedMvpCompile.mvp_ftab} {hxf : NestedMvpIContainer.mvp_hxf}.

(** The decidable MVP checks of one nested block [kn] over [rest], with the
    canonical target name. *)
Definition mvp_block_checksb (rest : global_declarations) kn (md : mutual_inductive_body) : bool :=
  let tg := mvp_target_name rest kn in
  mvp_source_okb md && mvp_block_okb md && forallb is_assumption md.(ind_params) &&
  mvp_fields_okb rest kn tg md && mvp_copies_validb rest kn tg md &&
  mvp_order_okb false rest kn tg md && mvp_copy_sorts_okb rest kn tg md && mvp_copy_okb rest kn tg md &&
  mvp_deps_okb rest kn tg md && mvp_indexed_okb rest kn tg md.

(** B2: the target step. *)
Theorem nested_target_step {cf : checker_flags} univs retro rest kn md (g : genv)
  {hup : NestedMvpInfer.mvp_up_sound univs.2} {hpxs : NestedMvpIContainer.mvp_px_sound hxf} {hlxo : NestedMvpIContainer.mvp_lx_off hxf} :
  let Σ0 := mk_global_env univs rest retro in
  let tg := mvp_target_name rest kn in
  let mt := mvp_compile rest kn tg md in
  NestedMvpIContainer.mvp_cx = false -> NestedMvpIContainer.mvp_ssw = false ->
  wf Σ0 -> realized_env_model Σ0 g -> on_udecl univs md.(ind_universes) ->
  fresh_global kn rest ->
  on_inductive (lift_typing typing) (Σ0, md.(ind_universes)) kn md ->
  mvp_block_checksb rest kn md ->
  wf (mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro) ×
  realized_env_model (mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro) (block_step g tg mt).
Proof.
  intros Σ0 tg mt hcx hsw wfr IH hud fkn onI hck.
  unfold mvp_block_checksb in hck. fold tg in hck.
  move: hck => /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [hsrc hblk] hpa] hfo] hcv] hord] hsorts] hcopy] hdeps] hidx].
  have ftg : fresh_global tg rest := mvp_target_name_fresh rest kn.
  have ne : kn <> tg by (intros e; exact (mvp_target_name_neq rest kn (eq_sym e))).
  destruct (mvp_compiled_target_environment (gcc := structural_guard_checker_correct)
              univs retro rest kn tg md wfr hud fkn ftg ne onI hsrc hblk hpa (mvp_indexed_capb_of_okb _ _ _ _ hidx) hfo hcv (mvp_order_capb_of_closed _ _ _ _ hcopy hord) hsorts (mvp_copy_okb_capb _ _ _ _ hcx hcopy hdeps) hdeps (mvp_s2_keys_okb_off _ _ _ _ hsw))
    as [wft [onT [[hsup hpl] _]]].
  split; [exact wft|].
  exact (G.realized_cons_block univs retro tg mt rest g wfr ftg IH hud onT hsup hpl).
Qed.

End WithOrc1.
End ModelNestedStep.
