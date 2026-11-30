(* Distributed under the terms of the MIT license. *)
(** Run 77 (V2, design K), S1 groundwork: the model steps over the mutualized
    environment Σ′ = [mvp_env_k cs decls].

    A step of [mvp_mutualize_k] either keeps a block (renamed by the ρ of the
    earlier replaced blocks) or replaces a container block by its compiled
    target.  Each case is an existing model step, read through
    [mvp_k_step_kept] / [mvp_k_step_repl]:

    - kept block: the τ step [nested_tau_cons_checked_gen_c] at the renamed
      block [md'] over the prefix Σ′rest ([mvp_k_model_kept]);
    - replaced block: the target step [nested_target_step_cap_gen] at [md']
      over Σ′rest ([mvp_k_model_repl]).

    The premises are those of the existing steps, stated at the renamed block
    over Σ′rest; discharging them from the source derivation over Σ is STR-K
    (see [NESTED_MODEL_HANDOFF.md], run 77).  Nothing new is assumed. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICPositivityDefault.
From MetaRocq.SetModel Require Import SetTheory SupportedSpec SupportedNestedSpec NestedMvpIContainer NestedMvpCompile NestedMvpTarget
  NestedMvpInfer ModelNestedGenv ModelNestedEnv NestedMvpMutualize NestedMvpMutualizeK.

Module NestedMvpMutualizeKModel (Import Z : IZFU) (Import C : ChoiceOp Z).
Module Import E := ModelNestedEnv.ModelNestedEnv Z C.
Import E.TauGenv.

Section KModel.
Context {orc : NestedMvpInfer.mvp_orc} {ft : NestedMvpCompile.mvp_ftab} {hxf : NestedMvpIContainer.mvp_hxf}.
Context (cs : list kername).

Local Abbreviation mk := (mvp_mutualize_k cs).

(** A kept block: the τ step at the renamed block over Σ′rest. *)
Theorem mvp_k_model_kept {cf : checker_flags} {pc : PositivityCriterion} {pst : PositivityStable}
  univs retro rest kn md (g : genv)
  {hup : NestedMvpInfer.mvp_up_sound univs.2} {hpxs : NestedMvpIContainer.mvp_px_sound hxf} :
  let d' := (mk rest).1 in
  let md' := mvp_rename_mib (mvp_rho (mk rest).2) md in
  let tg := mvp_target_name d' kn in
  mvp_k_replb cs kn md = false ->
  mvp_s2_keys_okb d' kn tg md' = true ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs d' retro) ->
  accepts_production_positivity pc -> fresh_global kn d' ->
  realized_env_model (mk_global_env univs d' retro) g ->
  on_udecl univs md'.(ind_universes) ->
  on_inductive (pc := pc) (lift_typing typing) (mk_global_env univs d' retro, md'.(ind_universes)) kn md' ->
  mvp_closedb (declared_name (mk_global_env ContextSet.empty ((kn, InductiveDecl md') :: d') Retroknowledge.empty)) md' ->
  mvp_tbl_fok d' tg md' kn -> mvp_nested_cap_okb d' kn md' ->
  realized_env_model (mk_global_env univs (mk ((kn, InductiveDecl md) :: rest)).1 retro)
    (nested_tau_step g kn tg (mvp_compile d' kn tg md') (mvp_caps_fn d' kn tg md') #|md'.(ind_bodies)|).
Proof.
  intros d' md' tg hr. rw /= (mvp_k_step_kept cs _ _ kn md hr) /=.
  exact (nested_tau_cons_checked_gen_c univs retro d' kn md' g).
Qed.

(** A replaced block: the target step at the renamed block over Σ′rest. *)
Theorem mvp_k_model_repl {cf : checker_flags} {pc : PositivityCriterion} {pst : PositivityStable}
  univs retro rest kn md (g : genv)
  {hup : NestedMvpInfer.mvp_up_sound univs.2} {hpxs : NestedMvpIContainer.mvp_px_sound hxf} :
  let d' := (mk rest).1 in
  let md' := mvp_rename_mib (mvp_rho (mk rest).2) md in
  let tg := mvp_target_name d' kn in
  let mt := mvp_compile d' kn tg md' in
  let Σ0 := mk_global_env univs d' retro in
  mvp_k_replb cs kn md ->
  wf (positivity_criterion := pcuic_positivity_criterion) Σ0 -> accepts_production_positivity pc ->
  realized_env_model Σ0 g -> on_udecl univs md'.(ind_universes) -> fresh_global kn d' ->
  on_inductive (pc := pc) (lift_typing typing) (Σ0, md'.(ind_universes)) kn md' ->
  mvp_source_okb md' -> mvp_block_okb md' -> forallb is_assumption md'.(ind_params) ->
  mvp_indexed_capb d' kn tg md' ->
  mvp_fields_okb d' kn tg md' -> mvp_copies_validb d' kn tg md' ->
  mvp_order_capb d' kn tg md' -> mvp_copy_sorts_okb d' kn tg md' -> mvp_copy_capb d' kn tg md' ->
  mvp_deps_capb d' kn tg md' -> mvp_s2_keys_okb d' kn tg md' = true ->
  mvp_rho (mk ((kn, InductiveDecl md) :: rest)).2 kn = tg ×
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs (mk ((kn, InductiveDecl md) :: rest)).1 retro) ×
  realized_env_model (mk_global_env univs (mk ((kn, InductiveDecl md) :: rest)).1 retro) (block_step g tg mt) ×
  (forall sel, ModelNestedBlockRealization.iblock_shape mt sel).
Proof.
  intros d' md' tg mt Σ0 hr. rw /= (mvp_k_step_repl cs _ _ kn md hr) /=.
  intros wfr acc IH hud fkn onI hsrc hblk hpa hidx hfo hcv hord hsorts hcopy hdeps hs2.
  have [wf' [rm sh]] := nested_target_step_cap_gen univs retro d' kn md' g wfr acc IH hud fkn onI
    hsrc hblk hpa hidx hfo hcv hord hsorts hcopy hdeps hs2.
  split; [|exact (wf', (rm, sh))].
  exact (mvp_rho_hit _ _ _).
Qed.

End KModel.
End NestedMvpMutualizeKModel.
