(* Distributed under the terms of the MIT license. *)
(** * Run 123 (link L5): the model of the born block at the final acceptance

    The run 83 layer (ModelNestedKKBorn.v) restated over the born step of
    NestedMvpBornFinalStep.v: the block is the one the born compiler emits
    ([mvp_bshare_bixk_n3]), the acceptance is [mvp_born_okb_final], and the
    old-chain hypotheses ([mvp_source_okb], [mvp_block_okb],
    [mvp_indexed_capb], [mvp_fields_okb], [mvp_order_capb],
    [mvp_copy_sorts_okb], [mvp_caps_okb], [mvp_deps_capb]) are gone.

    - [mvp_kkb_mt_final], [mvp_kk_born_top_final]: the emitted block at the
      fresh name and the environment that carries it under the renamed top;
    - [mvp_kkb_step_final]: the born step over the renamed rest with the
      plain mutual model of the emitted block ([G.realized_cons_block]);
    - [mvp_kkb_env_model_final]: the composed layer of
      [mvp_kkb_env_model].

    Both theorems keep the premise [mvp_born_final_bodies] (the body check
    of the emitted block, link L2, open): they are conditional on it.  The
    model of the top name itself (copy = container, link L6) is not here.
    Nothing is wired into the gate.  The block is built under the oracle
    [orc0] and checked under [orc] (see NestedMvpBornFinalStep.v). *)

From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker Require Import PCUICStructuralGuardCorrect.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelSets ModelPCUICLemmas ModelInterp ModelSound
  ModelGlobal ModelInductive ConsistencySpec ModelTypedOccurrences ModelNestedTau ModelNestedNewInd
  SupportedSpec SupportedNestedSpec NestedMvpIContainer NestedMvpCompile NestedMvpTarget NestedMvpInfer
  ModelNestedGenv ModelNestedEnv NestedMvpMutualize NestedMvpMutualizeK NestedMvpMutualizePos
  NestedMvpMutualizeKLast NestedMvpMutualizeKKeptP NestedMvpMutualizeKK NestedMvpMutualizeKKModel
  NestedMvpMutualizeKKEnv NestedMvpShare NestedMvpBorn NestedMvpBornChecks NestedMvpBornBody
  ModelNestedBlockRealization ModelNestedKKBorn NestedMutualDeclarations
  NestedMvpBornBeta2 NestedMvpBornNu NestedMvpBornFinal NestedMvpBornFinalStep.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedKKBorn.ModelNestedBornStep.

Set Default Goal Selector "!".

(** The block the born compiler emits for the renamed top over the renamed
    rest, at the fresh name. *)
Definition mvp_kkb_mt_final {cf : checker_flags} {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2}
  (sb : bool) (d' : global_declarations) (kn : kername) (md' : mutual_inductive_body) : mutual_inductive_body :=
  (mvp_bshare_bixk_n3 sb d' kn (mvp_target_name d' kn) md').(bsh_mt).

(** The renamed top over the emitted block over the renamed rest. *)
Definition mvp_kk_born_top_final {cf : checker_flags} {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2}
  (sb : bool) (cs : list kername) (rest : global_declarations)
  (kn : kername) (md : mutual_inductive_body) : global_declarations :=
  let r := mvp_mutualize_kk cs rest in
  let md' := mvp_kk_ren r.2 kn md in
  (kn, InductiveDecl md') :: (mvp_target_name r.1 kn, InductiveDecl (mvp_kkb_mt_final sb r.1 kn md')) :: r.1.

Module ModelNestedKKBornFinal (Import Z : IZFU) (Import C : ChoiceOp Z).
Module Import KE := NestedMvpMutualizeKKEnv.NestedMvpMutualizeKKEnv Z C.
Import KE.KM.E KE.KM.E.TauGenv KE.KM.E.L.

Section KKBornFinal.
(* [orc0] first: instance resolution must pick [orc] for the checks. *)
Context (orc0 : mvp_orc).
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf} {cf : checker_flags}.
(** [orc0]: the oracle under which the born table is built (data); [orc]:
    the one under which the acceptance is checked (NestedMvpBornFinalStep.v). *)
Context (sb : bool) (Lf : mvp_btab -> LevelSet.t).

(** The born step over the renamed rest, with the plain mutual model of
    the emitted block. *)
Lemma mvp_kkb_step_final {pc : PositivityCriterion} {pst : PositivityStable} univs retro d' kn md' (g : genv) :
  let Σ0 := mk_global_env univs d' retro in
  let tg := mvp_target_name d' kn in
  let mt := mvp_kkb_mt_final (orc := orc0) sb d' kn md' in
  wf (positivity_criterion := pcuic_positivity_criterion) Σ0 -> accepts_production_positivity pc ->
  realized_env_model Σ0 g -> on_udecl univs md'.(ind_universes) -> fresh_global kn d' ->
  on_inductive (pc := pc) (lift_typing typing) (Σ0, md'.(ind_universes)) kn md' ->
  forallb is_assumption md'.(ind_params) ->
  mvp_born_origs_itargetb d' kn tg md' ->
  mvp_born_okb_final sb d' kn tg md' Lf (mvp_bshare_bixk_n3 (orc := orc0) sb d' kn tg md') ->
  mvp_born_final_bodies orc0 sb Σ0 kn tg md' ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs ((tg, InductiveDecl mt) :: d') retro) ×
  realized_env_model (mk_global_env univs ((tg, InductiveDecl mt) :: d') retro) (block_step g tg mt) ×
  (forall sel, iblock_shape mt sel).
Proof.
  intros Σ0 tg mt wfr acc IH hud fkn onI hpa ho hok hbodies.
  have ftg : fresh_global tg d' := mvp_target_name_fresh d' kn.
  destruct (nested_target_step_born_final orc0 sb Lf univs retro d' kn md' wfr acc hud fkn onI hpa ho hok hbodies)
    as [wft [onT [[hsup hpl] hsh]]].
  split; [exact wft|]. split; [|exact hsh].
  exact (G.realized_cons_block univs retro tg mt d' g wfr ftg IH hud onT hsup hpl).
Qed.

#[local] Instance mvp_kkbf_true_pst : @PositivityStable mvp_true_pc.
Proof. constructor; intros; exact tt. Qed.

(** The composed layer (as [mvp_kkb_env_model]). *)
Theorem mvp_kkb_env_model_final cs univs retro base (g0 : genv) kn md pre
  {hup : mvp_up_sound univs.2} {hpxs : mvp_px_sound hxf} :
  let decls := (kn, InductiveDecl md) :: pre ++ base in
  let r := mvp_mutualize_kk cs (pre ++ base) in
  let d' := r.1 in
  let md' := mvp_kk_ren r.2 kn md in
  let tg := mvp_target_name d' kn in
  let mt := mvp_kkb_mt_final (orc := orc0) sb d' kn md' in
  mvp_kk_lastb cs decls ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs (mvp_mutualize_kk cs base).1 retro) ->
  extends (mk_global_env univs base retro) (mk_global_env univs (mvp_mutualize_kk cs base).1 retro) ->
  realized_env_model (mk_global_env univs (mvp_mutualize_kk cs base).1 retro) g0 ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs decls retro) ->
  axiom_free (mk_global_env univs decls retro) ->
  mvp_kk_envb univs retro cs ((kn, InductiveDecl md) :: pre) base ->
  mvp_k_nestsb (map fst r.2) kn md ->
  forallb is_assumption md'.(ind_params) ->
  mvp_born_origs_itargetb d' kn tg md' ->
  mvp_born_okb_final sb d' kn tg md' Lf (mvp_bshare_bixk_n3 (orc := orc0) sb d' kn tg md') ->
  mvp_born_final_bodies orc0 sb (mk_global_env univs d' retro) kn tg md' ->
  wf (positivity_criterion := mvp_true_pc) (mk_global_env univs (mvp_kk_born_top_final (orc := orc0) sb cs (pre ++ base) kn md) retro) ×
  ∑ g, realized_env_model (mk_global_env univs ((tg, InductiveDecl mt) :: d') retro) g ×
       (forall sel, iblock_shape mt sel).
Proof.
  intros decls r d' md' tg mt hl wfb extb Rb wfs haf hb hn hpa ho hok hbodies.
  move: hl; rw /decls /mvp_kk_lastb; cbn [tl]; rw forallb_app => /andP [hpl _].
  have inc : incl (mvp_k_repl cs (pre ++ base)) (mvp_k_repl cs ((kn, InductiveDecl md) :: pre ++ base))
    := fun k hk => mvp_k_repl_app cs [(kn, InductiveDecl md)] (pre ++ base) k hk.
  move: hb; cbn [mvp_kk_envb]; move=> /andP [hst hb].
  have [haf' hax] := mvp_kk_axf_tail univs retro (kn, InductiveDecl md) (pre ++ base) haf.
  have [w [e [g Rg]]] := mvp_kk_env_plain cs univs retro base g0 _ wfb extb Rb pre inc hpl
    (mvp_kk_wf_tail univs retro _ _ wfs) haf' hb.
  move: hst; rw /mvp_kk_stepb; cbn [fst snd]; rw hn.
  move=> /andP [/mvp_kk_freshb_spec fkn /andP [/andP [/andP [/andP [hs2 clo] htbl] hck] /andP [/negbTE hr hk]]].
  have wfs' : wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs ((kn, InductiveDecl md) :: pre ++ base) retro) := wfs.
  destruct wfs' as [hu hd]. depelim hd. destruct o as [_ ud hud on].
  have wT := mvp_kk_wf_kept_chk (hup := hup) cs univs retro (pre ++ base) kn md hr w fkn hud on hk.
  have wT' : wf (positivity_criterion := mvp_true_pc)
      (mk_global_env univs ((kn, InductiveDecl md') :: d') retro)
    by move: wT; rw /= (mvp_kk_step_kept cs _ _ kn md hr).
  have wT2 := wT'. destruct wT2 as [hu' hd']. depelim hd'. destruct o as [fkn' ud' hud' onI'].
  have [wft [Rt hsh]] := mvp_kkb_step_final (pc := mvp_true_pc)
    univs retro d' kn md' g w mvp_true_pc_accepts Rg hud' fkn' onI' hpa ho hok hbodies.
  have ne : kn <> tg by (intros e'; exact (mvp_target_name_neq d' kn (eq_sym e'))).
  split.
  - exact (mvp_kkb_top_wf (pc := mvp_true_pc) (pst := mvp_kkbf_true_pst) univs retro d' kn _ tg _ ne wT'
      (wf_production_transfer mvp_true_pc_accepts _ wft)).
  - exists (block_step g tg mt). split; [exact Rt|exact hsh].
Qed.

End KKBornFinal.

End ModelNestedKKBornFinal.
