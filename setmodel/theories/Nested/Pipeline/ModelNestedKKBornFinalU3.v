(* Distributed under the terms of the MIT license. *)
(** * Run 129: the born model layers from the bundle extrab3

    The theorems of ModelNestedKKBornFinalU2.v with the bundle
    [mvp_born_final_extrab2] replaced by [mvp_born_final_extrab3] (late
    originals fields under [mvp_cv_d11]) and the same
    separate container-shape check [mvp_born_final_icontb]
    (NestedMvpBornFinalStepU3.v): [mvp_kkb_cert_bodies_u3],
    [mvp_kkb_step_final_u3], [mvp_kkb_env_model_final_u3].  Nothing is
    wired into the gate. *)

From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICPositivityDefault PCUICWeakeningEnvTyp
  PCUICWfUniverses PCUICGuardSpecification PCUICUnivSubstitutionConv.
From MetaRocq.SafeChecker Require Import PCUICStructuralGuardCorrect.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelSets ModelPCUICLemmas ModelInterp ModelSound
  ModelGlobal ModelInductive ConsistencySpec ModelTypedOccurrences ModelNestedTau ModelNestedNewInd
  SupportedSpec SupportedNestedSpec NestedMvpIContainer NestedMvpCompile NestedMvpTarget NestedMvpInfer
  NestedSupportedTarget NestedMvpBodyCheck NestedMvpConv NestedMvpConvD
  ModelNestedGenv ModelNestedEnv NestedMvpMutualize NestedMvpMutualizeK NestedMvpMutualizePos
  NestedMvpMutualizeKLast NestedMvpMutualizeKCheck NestedMvpMutualizeKKept
  NestedMvpMutualizeKKeptP NestedMvpMutualizeKK NestedMvpMutualizeKKModel
  NestedMvpMutualizeKKEnv NestedMvpShare NestedMvpBorn NestedMvpBornChecks NestedMvpBornBody
  ModelNestedBlockRealization ModelNestedKKBorn NestedMutualDeclarations
  NestedMvpNormPass NestedMvpNormGen NestedMvpBornPreG
  NestedMvpBornBeta2 NestedMvpBornNu NestedMvpBornFinal NestedMvpBornFinalStep
  ModelNestedKKBornFinal ModelNestedKKBornFold NestedMvpBornBodiesFinal NestedMvpBornFinalStepU
  NestedMvpBornBodiesFinalU2 ModelNestedKKBornFinalU
  NestedMvpBornOrigCv NestedMvpBornFinalStepU3.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpMutualizeKLast.NestedMvpMutualizeKWf MetaRocq.SetModel.Nested.Pipeline.ModelNestedKKBorn.ModelNestedBornStep MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal.NestedMvpEnvLevels.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinalStepU.NestedMvpBornFinalStepU2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinalStepU3.NestedMvpBornBodiesFinalU3.
Set Default Goal Selector "!".

(** ** The certificate field [kbc_bodies] *)
Section CertBodiesU3.
Context {orc : mvp_orc} {hxf : mvp_hxf} {cf : checker_flags} {hpxs : mvp_px_sound hxf}.
Context (sb : bool)
  (ftf : global_declarations -> kername -> kername -> mutual_inductive_body -> mvp_ftab)
  (ft2f : global_declarations -> kername -> kername -> mutual_inductive_body -> mvp_ftab2).

Lemma mvp_kkb_cert_bodies_u3 {pcd : PositivityCriterion} {pstd : PositivityStable}
  univs retro d' kn md' md2 {hup : mvp_up_sound univs.2} :
  let Σ0 := mk_global_env univs d' retro in
  let tg := mvp_target_name d' kn in
  wf (positivity_criterion := pcuic_positivity_criterion) Σ0 ->
  wf (positivity_criterion := pcd) (mk_global_env univs ((kn, InductiveDecl md') :: d') retro) ->
  mvp_born_pre_env d' kn md' = Some md2 ->
  mvp_kkb_born_okb orc sb ftf ft2f (fun d' _ md' md2 T => mvp_tab_levels_e d' md' md2 T) d' kn md' ->
  mvp_born_final_extrab3 (ft := ftf d' kn tg md2) (ft2 := ft2f d' kn tg md2) sb d' kn tg md2 ->
  mvp_born_final_icontb (ft := ftf d' kn tg md2) (ft2 := ft2f d' kn tg md2) sb d' kn tg md2 ->
  mvp_born_final_bodies (ft := ftf d' kn tg md2) (ft2 := ft2f d' kn tg md2) orc sb Σ0 kn tg md2.
Proof.
  intros Σ0 tg w wk hpre hok hx hic.
  have onI2 := mvp_born_pre_oi_g (gcc := structural_guard_checker_correct) (pcd := pcd) (pstd := pstd)
    univs retro d' kn md' md2 wk (mvp_born_pre_env_ex _ _ _ _ hpre).
  have hu2 := mvp_born_pre_univ_g d' kn md' md2 (mvp_born_pre_env_ex _ _ _ _ hpre).
  have [fkn [hud oi0]] : fresh_global kn d' × (on_udecl univs md'.(ind_universes) ×
      on_inductive (pc := mvp_triv_pc) (lift_typing typing) (Σ0, md'.(ind_universes)) kn md').
  { destruct wk as [hu hd]. cbn in hd. depelim hd. destruct o as [f ud hud' on].
    split; [exact f|]. split; [exact hud'|].
    exact (on_global_decl_criterion_transfer (pc:=pcd) (pc':=mvp_triv_pc) _ _ kn (InductiveDecl md')
      (mvp_triv_link_g _ kn) on). }
  move: hok. rw /mvp_kkb_born_okb hpre. fold tg.
  move=> /andP [/andP [hpa ho] hok].
  have hud2 := hud. rw -hu2 in onI2, hud2.
  have ftg : fresh_global tg d' := mvp_target_name_fresh d' kn.
  have ne : kn <> tg by (intros e; exact (mvp_target_name_neq d' kn (eq_sym e))).
  exact (mvp_born_final_bodies_u3 (ft := ftf d' kn tg md2) (ft2 := ft2f d' kn tg md2)
    (gcc := structural_guard_checker_correct) (pc := mvp_triv_pc) (pst := mvp_triv_pst) (hpxs := hpxs)
    sb Σ0 kn tg md2 md' (hup := hup) w mvp_triv_accepts hud2 fkn ftg ne onI2 hud oi0 hpa hok hx hic).
Qed.
End CertBodiesU3.

Module ModelNestedKKBornFinalU3 (Import Z : IZFU) (Import C : ChoiceOp Z).
Module Import BF := ModelNestedKKBornFinal.ModelNestedKKBornFinal Z C.
Import BF.KE BF.KE.KM BF.KE.KM.E BF.KE.KM.E.TauGenv BF.KE.KM.E.L.

Section KKBornFinalU3.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf} {cf : checker_flags}.
Context (sb : bool).

(** The born step over the renamed rest without the body premise. *)
Lemma mvp_kkb_step_final_u3 {pc : PositivityCriterion} {pst : PositivityStable} {hpxs : mvp_px_sound hxf}
  univs retro d' kn md' md0 (g : genv) {hup : mvp_up_sound univs.2} :
  let Σ0 := mk_global_env univs d' retro in
  let tg := mvp_target_name d' kn in
  let mt := mvp_kkb_mt_final sb d' kn md' in
  wf (positivity_criterion := pcuic_positivity_criterion) Σ0 -> accepts_production_positivity pc ->
  realized_env_model Σ0 g -> on_udecl univs md'.(ind_universes) -> fresh_global kn d' ->
  on_inductive (pc := pc) (lift_typing typing) (Σ0, md'.(ind_universes)) kn md' ->
  on_udecl univs md0.(ind_universes) ->
  on_inductive (pc := pc) (lift_typing typing) (Σ0, md0.(ind_universes)) kn md0 ->
  forallb is_assumption md'.(ind_params) ->
  mvp_born_origs_itargetb d' kn tg md' ->
  mvp_born_okb_final sb d' kn tg md' (fun T => mvp_tab_levels_e d' md0 md' T) (mvp_bshare_bixk_n3 sb d' kn tg md') ->
  mvp_born_final_extrab3 sb d' kn tg md' ->
  mvp_born_final_icontb sb d' kn tg md' ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs ((tg, InductiveDecl mt) :: d') retro) ×
  realized_env_model (mk_global_env univs ((tg, InductiveDecl mt) :: d') retro) (block_step g tg mt) ×
  (forall sel, iblock_shape mt sel).
Proof.
  intros Σ0 tg mt wfr acc IH hud fkn onI hud0 onI0 hpa ho hok hx hic.
  have ftg : fresh_global tg d' := mvp_target_name_fresh d' kn.
  have ne : kn <> tg by (intros e; exact (mvp_target_name_neq d' kn (eq_sym e))).
  have hbodies := mvp_born_final_bodies_u3 (gcc := structural_guard_checker_correct) (pst := pst) (hpxs := hpxs)
    sb Σ0 kn tg md' md0 (hup := hup) wfr acc hud fkn ftg ne onI hud0 onI0 hpa hok hx hic.
  exact (mvp_kkb_step_final orc sb _ univs retro d' kn md' g wfr acc IH hud fkn onI hpa ho hok hbodies).
Qed.

#[local] Instance mvp_kkbu3_true_pst : @PositivityStable mvp_true_pc.
Proof. constructor; intros; exact tt. Qed.

(** The composed layer without the body premise (level table at the
    renamed source block). *)
Theorem mvp_kkb_env_model_final_u3 cs univs retro base (g0 : genv) kn md pre
  {hup : mvp_up_sound univs.2} {hpxs : mvp_px_sound hxf} :
  let decls := (kn, InductiveDecl md) :: pre ++ base in
  let r := mvp_mutualize_kk cs (pre ++ base) in
  let d' := r.1 in
  let md' := mvp_kk_ren r.2 kn md in
  let tg := mvp_target_name d' kn in
  let mt := mvp_kkb_mt_final sb d' kn md' in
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
  mvp_born_okb_final sb d' kn tg md' (fun T => mvp_tab_levels_e d' md' md' T) (mvp_bshare_bixk_n3 sb d' kn tg md') ->
  mvp_born_final_extrab3 sb d' kn tg md' ->
  mvp_born_final_icontb sb d' kn tg md' ->
  wf (positivity_criterion := mvp_true_pc) (mk_global_env univs (mvp_kk_born_top_final sb cs (pre ++ base) kn md) retro) ×
  ∑ g, realized_env_model (mk_global_env univs ((tg, InductiveDecl mt) :: d') retro) g ×
       (forall sel, iblock_shape mt sel).
Proof.
  intros decls r d' md' tg mt hl wfb extb Rb wfs haf hb hn hpa ho hok hx hic.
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
  have [wft [Rt hsh]] := mvp_kkb_step_final_u3 (pc := mvp_true_pc) (pst := mvp_kkbu3_true_pst) (hpxs := hpxs)
    univs retro d' kn md' md' g (hup := hup) w mvp_true_pc_accepts Rg hud' fkn' onI' hud' onI' hpa ho hok hx hic.
  have ne : kn <> tg by (intros e'; exact (mvp_target_name_neq d' kn (eq_sym e'))).
  split.
  - exact (mvp_kkb_top_wf (pc := mvp_true_pc) (pst := mvp_kkbu3_true_pst) univs retro d' kn _ tg _ ne wT'
      (wf_production_transfer mvp_true_pc_accepts _ wft)).
  - exists (block_step g tg mt). split; [exact Rt|exact hsh].
Qed.

End KKBornFinalU3.

End ModelNestedKKBornFinalU3.
