(* Distributed under the terms of the MIT license. *)
(** * Run 74 (V2, stage 1): well-formedness steps of the translated environment

    One step of [mvp_mutualize] preserves well-formedness, given the typing
    of the renamed source block over the translated prefix Σ′rest:
    - plain step: the renamed block is added under its own name;
    - nested step: [mvp_compiled_target_environment_gen] (the typing piece of
      [nested_target_step_cap_gen]) applied over Σ′rest to the renamed block.

    The premise [on_inductive … (Σ′rest) kn (ρ md)] is the stage 2
    obligation (transport of the source typing from Σrest to Σ′rest, see
    the handoff); it is a hypothesis here.  Not read by any gate. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICPositivityDefault.
From MetaRocq.SafeChecker Require Import PCUICStructuralGuardCorrect.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMvpCompile NestedMvpTarget
  NestedMvpInfer NestedSupportedTarget ModelNestedBlockRealization NestedMvpBodyCheck ModelNestedGenv
  NestedMvpMutualize.
Set Default Goal Selector "!".

Section Wf.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf} {cf : checker_flags}.

Theorem mvp_mutualize_wf_plain univs retro rest kn md :
  let d' := mvp_env' rest in
  let md' := mvp_rename_mib (mvp_rho_of rest) md in
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs d' retro) ->
  fresh_global kn d' -> on_udecl univs md.(ind_universes) ->
  on_inductive (pc := pcuic_positivity_criterion) (lift_typing typing)
    (mk_global_env univs d' retro, md.(ind_universes)) kn md' ->
  mvp_mu_plainb kn md' ->
  wf (positivity_criterion := pcuic_positivity_criterion)
    (mk_global_env univs (mvp_env' ((kn, InductiveDecl md) :: rest)) retro).
Proof.
  intros d' md' [hu hd] f hud onI hp.
  rw /mvp_env' /= (mvp_mu_step_plain _ _ kn md hp) /=.
  split; [exact hu|]. constructor; [exact hd|]. constructor; [exact f|exact hud|exact onI].
Qed.

Theorem mvp_mutualize_wf_nested {pc : PositivityCriterion} {pst : PositivityStable}
  univs retro rest kn md {hup : mvp_up_sound univs.2} {hpxs : mvp_px_sound hxf} :
  let d' := mvp_env' rest in
  let md' := mvp_rename_mib (mvp_rho_of rest) md in
  let tg := mvp_target_name d' kn in
  let Σ0 := mk_global_env univs d' retro in
  mvp_mu_plainb kn md' = false ->
  wf (positivity_criterion := pcuic_positivity_criterion) Σ0 -> accepts_production_positivity pc ->
  on_udecl univs md.(ind_universes) ->
  fresh_global kn d' ->
  on_inductive (pc := pc) (lift_typing typing) (Σ0, md.(ind_universes)) kn md' ->
  mvp_source_okb md' -> mvp_block_okb md' -> forallb is_assumption md'.(ind_params) ->
  mvp_indexed_capb d' kn tg md' ->
  mvp_fields_okb d' kn tg md' -> mvp_copies_validb d' kn tg md' ->
  mvp_order_capb d' kn tg md' -> mvp_copy_sorts_okb d' kn tg md' -> mvp_copy_capb d' kn tg md' ->
  mvp_deps_capb d' kn tg md' -> mvp_s2_keys_okb d' kn tg md' = true ->
  mvp_rho_of ((kn, InductiveDecl md) :: rest) kn = tg ×
  wf (positivity_criterion := pcuic_positivity_criterion)
    (mk_global_env univs (mvp_env' ((kn, InductiveDecl md) :: rest)) retro) ×
  (on_inductive (pc := pcuic_positivity_criterion) (lift_typing typing) (Σ0, md.(ind_universes)) tg
     (mvp_mu_block rest kn md) ×
   (supported_decl tg (mvp_mu_block rest kn md) /\ plain_decl tg (mvp_mu_block rest kn md)) ×
   (forall sel, iblock_shape (mvp_mu_block rest kn md) sel)).
Proof.
  intros d' md' tg Σ0 hnp wfr acc hud fkn onI hsrc hblk hpa hidx hfo hcv hord hsorts hcopy hdeps hs2.
  have ftg : fresh_global tg d' := mvp_target_name_fresh d' kn.
  have ne : kn <> tg by (intros e; exact (mvp_target_name_neq d' kn (eq_sym e))).
  rw /mvp_mu_block /mvp_rho_of /mvp_env' /= (mvp_mu_step_nested _ _ kn md hnp) /= mvp_rho_hit.
  split; [reflexivity|].
  exact (mvp_compiled_target_environment_gen (gcc := structural_guard_checker_correct) (pst := pst) (wd := true)
    univs retro d' kn tg md' wfr acc hud fkn ftg ne onI hsrc hblk hpa hidx hfo hcv hord hsorts hcopy hdeps hs2).
Qed.

End Wf.

(* ---- run 211: merged from NestedMvpMutualizePos.v ---- *)
(** * Run 75 (V2, stage 2a): positivity is not transported to Σ′

    [mvp_compiled_target_environment_gen] accepts any positivity criterion
    [pc] that is [PositivityStable] and accepts every production-positive
    constructor; it re-establishes production positivity of the compiled
    target itself.  So the stage 2 obligation needs no positivity transport:
    take the permissive criterion [mvp_true_pc] (every constructor positive).

    - [mvp_true_pc], [mvp_true_pc_stable], [mvp_true_pc_accepts];
    - [mvp_on_inductive_true_pc]: any [on_inductive] gives the permissive one;
    - [mvp_mutualize_wf_nested_tp]: the run 74 nested step with [pc :=
      mvp_true_pc]; its typing premise no longer carries positivity.

    Not read by any gate. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICPositivityDefault.
From MetaRocq.SafeChecker Require Import PCUICStructuralGuardCorrect.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMvpCompile NestedMvpTarget NestedMvpInfer NestedSupportedTarget ModelNestedBlockRealization NestedMvpBodyCheck ModelNestedGenv NestedMvpMutualize.
Set Default Goal Selector "!".

Definition mvp_true_pc : PositivityCriterion :=
  {| positive_inductive _ _ _ := unit |}.

#[local] Instance mvp_true_pc_stable : @PositivityStable mvp_true_pc.
Proof. constructor; intros; exact tt. Qed.

Lemma mvp_true_pc_accepts {cf : checker_flags} {gc : GuardChecker} : accepts_production_positivity mvp_true_pc.
Proof. intros ? ? ? _. exact tt. Qed.

Lemma mvp_on_inductive_true_pc {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} P Σ kn md :
  on_inductive (pc := pc) P Σ kn md -> on_inductive (pc := mvp_true_pc) P Σ kn md.
Proof.
  intros onI.
  exact (on_global_decl_criterion_transfer (pc := pc) (pc' := mvp_true_pc) P Σ kn (InductiveDecl md)
    (fun _ _ => tt) onI).
Qed.

Section Wf.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf} {cf : checker_flags}.

Theorem mvp_mutualize_wf_nested_tp univs retro rest kn md {hup : mvp_up_sound univs.2} {hpxs : mvp_px_sound hxf} :
  let d' := mvp_env' rest in
  let md' := mvp_rename_mib (mvp_rho_of rest) md in
  let tg := mvp_target_name d' kn in
  let Σ0 := mk_global_env univs d' retro in
  mvp_mu_plainb kn md' = false ->
  wf (positivity_criterion := pcuic_positivity_criterion) Σ0 ->
  on_udecl univs md.(ind_universes) ->
  fresh_global kn d' ->
  on_inductive (pc := mvp_true_pc) (lift_typing typing) (Σ0, md.(ind_universes)) kn md' ->
  mvp_source_okb md' -> mvp_block_okb md' -> forallb is_assumption md'.(ind_params) ->
  mvp_indexed_capb d' kn tg md' ->
  mvp_fields_okb d' kn tg md' -> mvp_copies_validb d' kn tg md' ->
  mvp_order_capb d' kn tg md' -> mvp_copy_sorts_okb d' kn tg md' -> mvp_copy_capb d' kn tg md' ->
  mvp_deps_capb d' kn tg md' -> mvp_s2_keys_okb d' kn tg md' = true ->
  mvp_rho_of ((kn, InductiveDecl md) :: rest) kn = tg ×
  wf (positivity_criterion := pcuic_positivity_criterion)
    (mk_global_env univs (mvp_env' ((kn, InductiveDecl md) :: rest)) retro) ×
  (on_inductive (pc := pcuic_positivity_criterion) (lift_typing typing) (Σ0, md.(ind_universes)) tg
     (mvp_mu_block rest kn md) ×
   (supported_decl tg (mvp_mu_block rest kn md) /\ plain_decl tg (mvp_mu_block rest kn md)) ×
   (forall sel, iblock_shape (mvp_mu_block rest kn md) sel)).
Proof.
  intros d' md' tg Σ0 hnp wfr hud fkn onI.
  exact (mvp_mutualize_wf_nested (pc := mvp_true_pc) (pst := mvp_true_pc_stable) univs retro rest kn md
    hnp wfr mvp_true_pc_accepts hud fkn onI).
Qed.

End Wf.
