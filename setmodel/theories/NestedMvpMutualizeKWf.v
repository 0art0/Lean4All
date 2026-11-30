(* Distributed under the terms of the MIT license. *)
(** * Run 76 (V2, design K): well-formedness steps of Σ′ = [mvp_mutualize_k]

    One step of [mvp_mutualize_k cs] preserves well-formedness over the
    translated prefix Σ′rest := [(mvp_mutualize_k cs rest).1]:
    - [mvp_k_wf_const]: a constant is carried verbatim; the step needs
      [on_constant_decl] of the {e same} body over Σ′rest (obligation OBL-C);
    - [mvp_k_wf_kept]: a kept block (plain, or nested and used as a container
      by no block) is added under its own name renamed by the aliases; the
      step needs [on_inductive] of the renamed block over Σ′rest
      (obligation OBL-B; no plainness is required);
    - [mvp_k_wf_repl]: a replaced block, as run 74's nested step
      ([mvp_compiled_target_environment_gen]); same [on_inductive] premise.
    - [mvp_k_wf_norepl]: until the first replaced block Σ′ = Σ, so the
      obligations are the source ones verbatim ([mvp_k_norepl]).

    OBL-C and OBL-B past the first replaced block are the stage S2
    obligations; they need a typing transport from Σrest to Σ′rest (the
    strengthening route, see the handoff) and are hypotheses here.  Not read
    by any gate. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICPositivityDefault.
From MetaRocq.SafeChecker Require Import PCUICStructuralGuardCorrect.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMvpCompile NestedMvpTarget
  NestedMvpInfer NestedSupportedTarget ModelNestedBlockRealization NestedMvpBodyCheck ModelNestedGenv
  NestedMvpMutualize NestedMvpMutualizeK.
Set Default Goal Selector "!".

Section WfK.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf} {cf : checker_flags} (cs : list kername).
Local Abbreviation mk := (mvp_mutualize_k cs).

Theorem mvp_k_wf_norepl univs retro decls :
  mvp_k_repl cs decls = [] ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs decls retro) ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs (mk decls).1 retro).
Proof. intros h. by rw (proj2 (mvp_k_norepl cs decls h)). Qed.

Theorem mvp_k_wf_const univs retro rest kn cb :
  let d' := (mk rest).1 in
  let Σ0 := mk_global_env univs d' retro in
  wf (positivity_criterion := pcuic_positivity_criterion) Σ0 ->
  fresh_global kn d' -> on_udecl univs cb.(cst_universes) ->
  on_constant_decl (lift_typing typing) (Σ0, cb.(cst_universes)) kn cb ->
  wf (positivity_criterion := pcuic_positivity_criterion)
    (mk_global_env univs (mk ((kn, ConstantDecl cb) :: rest)).1 retro).
Proof.
  intros d' Σ0 [hu hd] f hud onC. cbn.
  split; [exact hu|]. constructor; [exact hd|]. constructor; [exact f|exact hud|exact onC].
Qed.

Theorem mvp_k_wf_kept univs retro rest kn md :
  let d' := (mk rest).1 in
  let md' := mvp_rename_mib (mvp_rho (mk rest).2) md in
  let Σ0 := mk_global_env univs d' retro in
  mvp_k_replb cs kn md = false ->
  wf (positivity_criterion := pcuic_positivity_criterion) Σ0 ->
  fresh_global kn d' -> on_udecl univs md.(ind_universes) ->
  on_inductive (pc := pcuic_positivity_criterion) (lift_typing typing) (Σ0, md.(ind_universes)) kn md' ->
  wf (positivity_criterion := pcuic_positivity_criterion)
    (mk_global_env univs (mk ((kn, InductiveDecl md) :: rest)).1 retro).
Proof.
  intros d' md' Σ0 hr [hu hd] f hud onI.
  rw /= (mvp_k_step_kept cs _ _ kn md hr) /=.
  split; [exact hu|]. constructor; [exact hd|]. constructor; [exact f|exact hud|exact onI].
Qed.

Theorem mvp_k_wf_repl {pc : PositivityCriterion} {pst : PositivityStable}
  univs retro rest kn md {hup : mvp_up_sound univs.2} {hpxs : mvp_px_sound hxf} :
  let d' := (mk rest).1 in
  let md' := mvp_rename_mib (mvp_rho (mk rest).2) md in
  let tg := mvp_target_name d' kn in
  let Σ0 := mk_global_env univs d' retro in
  mvp_k_replb cs kn md ->
  wf (positivity_criterion := pcuic_positivity_criterion) Σ0 -> accepts_production_positivity pc ->
  on_udecl univs md.(ind_universes) ->
  fresh_global kn d' ->
  on_inductive (pc := pc) (lift_typing typing) (Σ0, md.(ind_universes)) kn md' ->
  mvp_source_okb md' -> mvp_block_okb md' -> forallb is_assumption md'.(ind_params) ->
  mvp_indexed_capb d' kn tg md' ->
  mvp_fields_okb d' kn tg md' -> mvp_copies_validb d' kn tg md' ->
  mvp_order_capb d' kn tg md' -> mvp_copy_sorts_okb d' kn tg md' -> mvp_copy_capb d' kn tg md' ->
  mvp_deps_capb d' kn tg md' -> mvp_s2_keys_okb d' kn tg md' = true ->
  mvp_rho (mk ((kn, InductiveDecl md) :: rest)).2 kn = tg ×
  wf (positivity_criterion := pcuic_positivity_criterion)
    (mk_global_env univs (mk ((kn, InductiveDecl md) :: rest)).1 retro) ×
  (on_inductive (pc := pcuic_positivity_criterion) (lift_typing typing) (Σ0, md.(ind_universes)) tg
     (mvp_k_block cs rest kn md) ×
   (supported_decl tg (mvp_k_block cs rest kn md) /\ plain_decl tg (mvp_k_block cs rest kn md)) ×
   (forall sel, iblock_shape (mvp_k_block cs rest kn md) sel)).
Proof.
  intros d' md' tg Σ0 hr wfr acc hud fkn onI hsrc hblk hpa hidx hfo hcv hord hsorts hcopy hdeps hs2.
  have ftg : fresh_global tg d' := mvp_target_name_fresh d' kn.
  have ne : kn <> tg by (intros e; exact (mvp_target_name_neq d' kn (eq_sym e))).
  rw /mvp_k_block /= (mvp_k_step_repl cs _ _ kn md hr) /= mvp_rho_hit.
  split; [reflexivity|].
  exact (mvp_compiled_target_environment_gen (gcc := structural_guard_checker_correct) (pst := pst) (wd := true)
    univs retro d' kn tg md' wfr acc hud fkn ftg ne onI hsrc hblk hpa hidx hfo hcv hord hsorts hcopy hdeps hs2).
Qed.

End WfK.
