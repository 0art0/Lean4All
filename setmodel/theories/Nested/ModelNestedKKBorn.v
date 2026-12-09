(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool MetaRocq.Utils.utils MetaRocq.Common.config.
Require MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping.
Require MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.SafeChecker.GuardChecker.PCUICStructuralGuardCorrect.
Require MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMvpIContainer.
Require MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpTarget.
Require MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedSupportedTarget.
Require MetaRocq.SetModel.Nested.ModelNestedBlockRealization MetaRocq.SetModel.Nested.NestedMvpShare.
Require MetaRocq.SetModel.Nested.NestedMvpBornChecks MetaRocq.SetModel.Nested.NestedMvpBornBody.
Require MetaRocq.SetModel.Nested.ModelNestedGenv MetaRocq.SetModel.Nested.NestedMutualDeclarations.
Require MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMvpBorn.

(* ---- run 212: merged from ModelNestedBornStep.v ---- *)
Module ModelNestedBornStep.
(** * Run 69: the born compiled target at the fresh target name

    Functor-free part of the born analogue of [nested_target_step_cap_gen]
    (ModelNestedEnv.v): the born block, at [mvp_target_name], extends the
    environment well-formedly, is plain supported, and has the indexed block
    shape.  The remaining step ([G.realized_cons_block]) is one line inside
    the [ModelNestedEnv] functor and is left to the gate switch (item 3). *)
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICPositivityDefault.
Import MetaRocq.SafeChecker.GuardChecker.PCUICStructuralGuardCorrect.
Import MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedSupportedTarget MetaRocq.SetModel.Nested.ModelNestedBlockRealization MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.NestedMvpBornChecks MetaRocq.SetModel.Nested.NestedMvpBornBody MetaRocq.SetModel.Nested.ModelNestedGenv MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMvpBorn.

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
End ModelNestedBornStep.

(* ---- run 212: host file ModelNestedKKBorn.v ---- *)
(** * Run 83: option (e), first layer.

    In the insertion (KK) layout the newest block (the renamed [typing]) is
    no longer modelled by the τ step: it is ALSO compiled with the
    repeated-specialisation compiler [mvp_compile_born] under a fresh name
    over Σ′rest, and the compiled block is modelled by the plain mutual
    model ([G.realized_cons_block]), which keeps its leastness.

      Σ″ = (kn, ρ md) :: (tg, born Σ′rest kn tg (ρ md)) :: Σ′rest

    This file gives the born step over Σ′rest ([mvp_kkb_step]), the
    weakening of the re-checked renamed top over the inserted block
    ([mvp_kkb_top_wf]) and the composed layer ([mvp_kkb_env_model]).  The
    model of [kn] itself (copy = container) is the next layer. *)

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
  ModelNestedBlockRealization NestedMutualDeclarations.
Import ModelNestedKKBorn.ModelNestedBornStep.

Set Default Goal Selector "!".

(** The born-compiled block of the renamed top over Σ′rest, in the form the
    born step produces it. *)
Definition mvp_kkb_mt {hxf : mvp_hxf} {ft : mvp_ftab} (d' : global_declarations) (kn : kername)
  (md' : mutual_inductive_body) : mutual_inductive_body :=
  let tg := mvp_target_name d' kn in
  let b := mvp_bshare d' kn tg md' in
  nested_declaration_block tg md'.(ind_universes) (mvp_params md') (mvp_originals d' kn tg md')
    (mvp_copies_T d' tg md' b.(bsh_sh).(msh_ik) b.(bsh_sh).(msh_keys) b.(bsh_T)).

Lemma mvp_kkb_mt_born {hxf : mvp_hxf} {ft : mvp_ftab} d' kn md' :
  mvp_kkb_mt d' kn md' = mvp_compile_born d' kn (mvp_target_name d' kn) md'.
Proof.
  rw -mvp_bshare_mt /mvp_kkb_mt /mvp_bshare /mvp_bshare_of. cbn [bsh_mt bsh_sh bsh_T].
  rw mvp_share_origs. reflexivity.
Qed.

(** Σ″: the renamed top over its born compile over Σ′rest. *)
Definition mvp_kk_born_top {hxf : mvp_hxf} {ft : mvp_ftab} (cs : list kername) (rest : global_declarations)
  (kn : kername) (md : mutual_inductive_body) : global_declarations :=
  let r := mvp_mutualize_kk cs rest in
  let md' := mvp_kk_ren r.2 kn md in
  (kn, InductiveDecl md') :: (mvp_target_name r.1 kn, InductiveDecl (mvp_kkb_mt r.1 kn md')) :: r.1.

(** The weakening of a re-checked top over a fresh inserted declaration, at
    any stable criterion. *)
Lemma mvp_kkb_top_wf {cf : checker_flags} {pc : PositivityCriterion} {pst : PositivityStable}
  univs retro d' kn dc tg dt :
  kn <> tg ->
  wf (positivity_criterion := pc) (mk_global_env univs ((kn, dc) :: d') retro) ->
  wf (positivity_criterion := pc) (mk_global_env univs ((tg, dt) :: d') retro) ->
  wf (positivity_criterion := pc) (mk_global_env univs ((kn, dc) :: (tg, dt) :: d') retro).
Proof.
  intros ne [hu hd] wft. depelim hd. destruct o as [fkn ud hud on].
  have ext : extends (mk_global_env univs d' retro) (mk_global_env univs ((tg, dt) :: d') retro)
    := mvp_kk_ext_cons_fresh univs retro d' d' (tg, dt) (extends_refl _).
  have wfd : wf (positivity_criterion := pc) (mk_global_env univs d' retro) := (hu, hd).
  pose proof (@weakening_on_global_decl pc pst _ _ (lift_typing typing) _ _ _ kn dc
    (weaken_env_prop_typing (gcc := structural_guard_checker_correct))
    (weaken_arities_prop_typing (gcc := structural_guard_checker_correct)) wfd wft ext on) as on'.
  destruct wft as [hu' hd']. split; [exact hu'|]. constructor; [exact hd'|].
  constructor; [|exact hud|exact on'].
  constructor; [cbn; intros e; exact (ne (eq_sym e))|exact fkn].
Qed.

Module ModelNestedKKBorn (Import Z : IZFU) (Import C : ChoiceOp Z).
Module Import KE := NestedMvpMutualizeKKEnv.NestedMvpMutualizeKKEnv Z C.
Import KE.KM.E KE.KM.E.TauGenv KE.KM.E.L.

Section KKBorn.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf} {cf : checker_flags}.

(** The born step over Σ′rest, with the plain mutual model of the compiled
    block (leastness kept: [G.realized_cons_block]). *)
Lemma mvp_kkb_step {pc : PositivityCriterion} {pst : PositivityStable} univs retro d' kn md' (g : genv)
  {hup : mvp_up_sound univs.2} {hpxs : mvp_px_sound hxf} :
  let Σ0 := mk_global_env univs d' retro in
  let tg := mvp_target_name d' kn in
  let mt := mvp_kkb_mt d' kn md' in
  wf (positivity_criterion := pcuic_positivity_criterion) Σ0 -> accepts_production_positivity pc ->
  realized_env_model Σ0 g -> on_udecl univs md'.(ind_universes) -> fresh_global kn d' ->
  on_inductive (pc := pc) (lift_typing typing) (Σ0, md'.(ind_universes)) kn md' ->
  mvp_source_okb md' -> mvp_block_okb md' -> forallb is_assumption md'.(ind_params) ->
  mvp_indexed_capb d' kn tg md' ->
  mvp_fields_okb d' kn tg md' -> mvp_order_capb d' kn tg md' -> mvp_copy_sorts_okb d' kn tg md' ->
  mvp_caps_okb d' kn tg md' -> mvp_deps_capb d' kn tg md' ->
  mvp_born_okb_bsh d' kn tg md' (mvp_bshare d' kn tg md') ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs ((tg, InductiveDecl mt) :: d') retro) ×
  realized_env_model (mk_global_env univs ((tg, InductiveDecl mt) :: d') retro) (block_step g tg mt) ×
  (forall sel, iblock_shape mt sel).
Proof.
  intros Σ0 tg mt wfr acc IH hud fkn onI hsrc hblk hpa hidx hfo hord hsorts hcaps hdeps hok.
  have ftg : fresh_global tg d' := mvp_target_name_fresh d' kn.
  destruct (nested_target_step_born_env (pst := pst) (hup := hup) (hpxs := hpxs) univs retro d' kn md'
              wfr acc hud fkn onI hsrc hblk hpa hidx hfo hord hsorts hcaps hdeps hok)
    as [wft [onT [[hsup hpl] hsh]]].
  split; [exact wft|]. split; [|exact hsh].
  exact (G.realized_cons_block univs retro tg mt d' g wfr ftg IH hud onT hsup hpl).
Qed.

#[local] Instance mvp_kkb_true_pst : @PositivityStable mvp_true_pc.
Proof. constructor; intros; exact tt. Qed.

(** The composed layer.  Below the top the KK fold gives Σ′rest with its
    realized model; the top nests through a replaced name, is re-checked
    over Σ′rest ([mvp_kk_wf_kept_chk]) and is born-compiled under the fresh
    name [tg]; the compiled block gets the plain mutual model over the model
    of Σ′rest.  Σ″ is well formed at [mvp_true_pc] (as Σ′ in
    [mvp_kk_env_model]); the model of the top name [kn] is the next layer
    (copy = container). *)
Theorem mvp_kkb_env_model cs univs retro base (g0 : genv) kn md pre
  {hup : mvp_up_sound univs.2} {hpxs : mvp_px_sound hxf} :
  let decls := (kn, InductiveDecl md) :: pre ++ base in
  let r := mvp_mutualize_kk cs (pre ++ base) in
  let d' := r.1 in
  let md' := mvp_kk_ren r.2 kn md in
  let tg := mvp_target_name d' kn in
  let mt := mvp_kkb_mt d' kn md' in
  mvp_kk_lastb cs decls ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs (mvp_mutualize_kk cs base).1 retro) ->
  extends (mk_global_env univs base retro) (mk_global_env univs (mvp_mutualize_kk cs base).1 retro) ->
  realized_env_model (mk_global_env univs (mvp_mutualize_kk cs base).1 retro) g0 ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs decls retro) ->
  axiom_free (mk_global_env univs decls retro) ->
  mvp_kk_envb univs retro cs ((kn, InductiveDecl md) :: pre) base ->
  mvp_k_nestsb (map fst r.2) kn md ->
  mvp_source_okb md' -> mvp_block_okb md' -> forallb is_assumption md'.(ind_params) ->
  mvp_indexed_capb d' kn tg md' ->
  mvp_fields_okb d' kn tg md' -> mvp_order_capb d' kn tg md' -> mvp_copy_sorts_okb d' kn tg md' ->
  mvp_caps_okb d' kn tg md' -> mvp_deps_capb d' kn tg md' ->
  mvp_born_okb_bsh d' kn tg md' (mvp_bshare d' kn tg md') ->
  wf (positivity_criterion := mvp_true_pc) (mk_global_env univs (mvp_kk_born_top cs (pre ++ base) kn md) retro) ×
  ∑ g, realized_env_model (mk_global_env univs ((tg, InductiveDecl mt) :: d') retro) g ×
       (forall sel, iblock_shape mt sel).
Proof.
  intros decls r d' md' tg mt hl wfb extb Rb wfs haf hb hn hsrc hblk hpa hidx hfo hord hsorts hcaps hdeps hok.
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
  have [wft [Rt hsh]] := mvp_kkb_step (pc := mvp_true_pc) (pst := mvp_kkb_true_pst) (hup := hup) (hpxs := hpxs)
    univs retro d' kn md' g w mvp_true_pc_accepts Rg hud' fkn' onI'
    hsrc hblk hpa hidx hfo hord hsorts hcaps hdeps hok.
  have ne : kn <> tg by (intros e'; exact (mvp_target_name_neq d' kn (eq_sym e'))).
  split.
  - exact (mvp_kkb_top_wf (pc := mvp_true_pc) (pst := mvp_kkb_true_pst) univs retro d' kn _ tg _ ne wT'
      (wf_production_transfer mvp_true_pc_accepts _ wft)).
  - exists (block_step g tg mt). split; [exact Rt|exact hsh].
Qed.

End KKBorn.

End ModelNestedKKBorn.
