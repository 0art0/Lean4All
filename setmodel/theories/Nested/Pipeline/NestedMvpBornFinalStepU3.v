(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes.
Require MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping MetaRocq.PCUIC.PCUICAst.
Require MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.Syntax.PCUICLiftSubst.
Require MetaRocq.PCUIC.Syntax.PCUICClosed MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification.
Require MetaRocq.PCUIC.PCUICWfUniverses MetaRocq.PCUIC.Typing.PCUICWeakeningTyp.
Require MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.SetModel.Nested.SupportedNestedSpec.
Require MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMutualSyntax.
Require MetaRocq.SetModel.Nested.NestedMutualChecking.
Require MetaRocq.SetModel.Nested.NestedStagedTyping MetaRocq.SetModel.Nested.NestedMvpCompile.
Require MetaRocq.SetModel.Nested.NestedMvpCvLead MetaRocq.SetModel.Nested.NestedMvpTarget.
Require MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer.
Require MetaRocq.SetModel.Nested.NestedMvpILead MetaRocq.SetModel.Nested.NestedMvpCtorTyping.
Require MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxW.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornNu MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgSOpenD15.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBeta2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornGxS MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornL11.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornGxS MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinal.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinal.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornArity MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornLevels.
Require MetaRocq.SetModel.Nested.NestedMvpBodyCheck MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorN2.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinalStep MetaRocq.SetModel.Nested.NestedMvpCapT.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornOrigBx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinal.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorAsm MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFieldCkC.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorN15.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornLp MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornN2Bridge MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorN2.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorN2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornLeadGx2.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornLx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornN2Bridge.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornOld MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornTyping.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecksN3 MetaRocq.SetModel.Nested.NestedMvpLateG.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtor MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodyFinalU2.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinalU2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpConvRup3.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornOrigCv Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.

Module NestedMvpBornBodiesFinalU3.
(** * Run 129: the final born bodies from the weakened originals check

    [mvp_orig_orderb3] (NestedMvpBornOrigCv.v) is [mvp_orig_orderb] with
    the late fields checked under the oracle [mvp_late_cv3] (adds
    [mvp_cv_d11], NestedMvpConvRup3.v).  This file is
    NestedMvpBornBodiesFinalU2.v's [mvp_born_final_bodies_of_u2] from
    [mvp_orig_orderb3] instead of [mvp_orig_orderb]; the copies part is
    reused unchanged.  Nothing is wired into the gate. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.Syntax.PCUICLiftSubst MetaRocq.PCUIC.Syntax.PCUICClosed MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification MetaRocq.PCUIC.PCUICWfUniverses MetaRocq.PCUIC.Typing.PCUICWeakeningTyp MetaRocq.PCUIC.PCUICPositivityDefault.
Import MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMutualChecking MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping MetaRocq.SetModel.Nested.NestedStagedTyping MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpCvLead MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpILead MetaRocq.SetModel.Nested.NestedMvpCtorTyping MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxW MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornNu MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgSOpenD15 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBeta2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.NestedMvpBornKey MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornGxS MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornL11 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornGxS.NestedMvpBornN15 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinal MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinal.NestedMvpBornArityN2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinal.NestedMvpBornArityFinal MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornArity MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornLevels MetaRocq.SetModel.Nested.NestedMvpBodyCheck MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorN2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinalStep MetaRocq.SetModel.Nested.NestedMvpCapT MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornOrigBx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinal.NestedMvpBornValidN2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorAsm MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal.NestedMvpBornBodyFinal MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal.NestedMvpBornTyckAll MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFieldCkC MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorN15 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorN15.NestedMvpUeMono MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornLp MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal.NestedMvpEnvLevels MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornN2Bridge MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornN2Bridge.NestedMvpFixLeq MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorN2.NestedMvpFixN2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorN2.NestedMvpBornLeadN2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornLeadGx2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornLx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornOld MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornTyping MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecksN3 MetaRocq.SetModel.Nested.NestedMvpLateG MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtor MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodyFinalU2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodyFinalU2.NestedMvpFixLeq2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinalU2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpConvRup3 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornOrigCv.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section BodiesFinalU3.
Context {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2} {cf : checker_flags}
  {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).
Let univs := md.(ind_universes).
Let Σ : global_env_ext := (Σ0, univs).
Local Abbreviation D := Σ0.(declarations).
Context (sb : bool) (Lf : mvp_btab -> LevelSet.t).
Let b := mvp_bshare_bixk_n3 sb D kn target md.
Let T := b.(bsh_T).
Let ik := b.(bsh_sh).(msh_ik).
Let keys := b.(bsh_sh).(msh_keys).
Let cps := b.(bsh_cps).
Let mt := nested_declaration_block target univs (mvp_params md) (mvp_originals D kn target md) cps.
Let o := #|mvp_originals D kn target md|.
Let Σt := arities_env Σ target mt.
Context {hup : mvp_up_sound (global_constraints Σ0)}.
Context (wfp : wf (positivity_criterion := pcuic_positivity_criterion) Σ0)
  (acc : accepts_production_positivity pc).
Let wfΣ0 : wf Σ0 := wf_production_transfer acc Σ0 wfp.
Context (hud : on_udecl Σ0.(universes) univs)
  (fkn : fresh_global kn D) (ftg : fresh_global target D) (ne : kn <> target)
  (onI : on_inductive (lift_typing typing) Σ kn md)
  (hsrc : mvp_source_okb md) (hblk : mvp_block_okb md)
  (hpa : forallb is_assumption md.(ind_params))
  (hidx : mvp_indexed_capb D kn target md)
  (hue : mvp_ue_ok (Some (Lf T)) (global_ext_levels Σ))
  (hok : mvp_born_okb_final sb D kn target md Lf b).


Section OriginalsU3.
Context {hpxs : mvp_px_sound hxf} {wd : bool} (hord : mvp_orig_orderb3 D kn target md) (hsorts : mvp_copy_sorts_okb D kn target md)
  (hccl : mvp_caps_closedb D kn target md) (hcaps : mvp_caps_okb D kn target md)
  (hdeps : mvp_deps_gokb wd D kn target md)
  (hokk : mvp_born_oldkeyb D kn target md T) (hcps0b : mvp_born_cps0b md cps).

Let hcps0 := mvp_born_cps0b_spec md cps hcps0b.
Let wfΣt := mvp_born_final_target_arities_wf_pc (pst := pst) (gcc := gcc) Σ0 kn target md sb Lf (hup := hup) wfp acc hud fkn ftg onI hsrc hpa hidx hue hok.
Let mvp_born_final_hkx := mvp_born_final_hkx Σ0 kn target md sb Lf hue hok hokk.

Lemma mvp_born_final_original_body_check_cv i bo : nth_error md.(ind_bodies) i = Some bo ->
  nested_body_check Σ kn target mt o (mvp_params md) i (mvp_original_body D kn target md bo).
Proof.
  intros hb.
  have hor : nth_error (mvp_originals D kn target md) i = Some (mvp_original_body D kn target md bo).
  { rw /mvp_originals nth_error_map hb. reflexivity. }
  have hr : nth_error (mvp_originals D kn target md ++ cps) i = Some (mvp_original_body D kn target md bo).
  { rw nth_error_app_lt; [rw mvp_originals_length; now apply nth_error_Some_length in hb|]. exact hor. }
  have hnd : forallb (fun c => forallb is_assumption (List.rev c.(cstr_args))) bo.(ind_ctors).
  { move: (proj1 (forallb_forall _ _) hsrc bo (nth_error_In _ _ hb)) => /andP [_ h].
    apply forallb_forall. intros c hc. move: (proj1 (forallb_forall _ _) h c hc) => /andP [? _]. done. }
  have hnp : Sort.is_propositional bo.(ind_sort) = false.
  { move: (proj1 (forallb_forall _ _) hsrc bo (nth_error_In _ _ hb)) => /andP [h _].
    destruct (Sort.is_propositional _); [discriminate|reflexivity]. }
  have ob := mvp_source_body Σ0 kn md onI i bo hb.
  have har : nested_arity_check Σ target mt o (mvp_params md) i (mvp_original_body D kn target md bo)
    := mvp_original_arity_check (ft := ft) (mvp_pst := pst) (gcc := gcc) Σ0 kn target md wfp acc fkn onI hpa (mvp_indexed_capb_asmb _ _ _ _ hidx) i bo hb.
  apply (nested_mvp_body_check_of Σ kn target univs (mvp_params md) _ _ i _ hr).
  - exact (fst har).
  - exact (All_nth_error _ _ _ _ _ (mvp_born_final_originals_valid sb D kn target md Lf hok) hor).
  - exact (All_nth_error _ _ _ _ _ (mvp_born_final_parameters sb D kn target md) hr).
  - apply forall_nth_error_All. intros j c hj. cbn in hj. rw nth_error_map in hj.
    destruct (nth_error bo.(ind_ctors) j) as [c'|] eqn:hc; [|discriminate]. injection hj as <-.
    exact (mvp_original_ncc_typed_cv (pst := pst) (gcc := gcc) sb Σ0 kn target md ik keys T
      (hup := hup) (hcvx := mvp_cvx_sound_cv10 Σ0 wfΣ0) wfΣ0 hud fkn ftg ne onI hsrc hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx) hcps0
      hidx wfΣt hord hsorts hccl mvp_born_final_hkx hcaps hdeps i bo j c' hb hc).
  - cbn [mvp_original_body nbv_constructors nbv_sort nbv_elimination].
    apply (mvp_check_ind_sorts_gen Σ Σ _ _ _ _ _ _ _ _ _ hnp hnp (ind_sorts ob)).
    have hsm : Forall (Forall (fun a => constructor_arg_smaller (PCUICLookup.global_ext_constraints Σ) a bo.(ind_sort)))
      (ind_cunivs ob).
    { destruct (ind_sorts ob) as [_ [hs]]. move: hs hnp. destruct (ind_sort bo); try discriminate. intros hs _. exact hs. }
    rw (on_ind_body_cunivs _ _ _ _ _ ob hnd) in hsm.
    move: hsm hnp. destruct (ind_sort bo) as [| |l]; try discriminate. intros hsm _.
    rw map_map. apply Forall_map. apply Forall_forall. intros c hc.
    apply (mvp_original_universes_smaller _ D kn target md bo c l hcaps (nth_error_In _ _ hb) hc).
    exact (proj1 (Forall_forall _ _) hsm _ (in_map (fun c => map decl_sort (cstr_args c)) _ _ hc)).
  - exact (snd har).
  - apply forall_nth_error_All. intros j c hj. cbn in hj. rw nth_error_map in hj.
    destruct (nth_error bo.(ind_ctors) j) as [c'|] eqn:hc; [|discriminate]. injection hj as <-.
    have hpl : #|mvp_params md| = #|md.(ind_params)| by rw /mvp_params List.length_rev length_map.
    rw (mvp_original_body_indices Σ0 kn target md wfΣ0 fkn onI (mvp_indexed_capb_asmb _ _ _ _ hidx) i bo hb) (mvp_params_context md hpa) hpl.
    exact (mvp_original_ncc_indices_cv (pst := pst) (gcc := gcc) sb Σ0 kn target md ik keys T
      (hup := hup) (hcvx := mvp_cvx_sound_cv10 Σ0 wfΣ0) wfΣ0 hud fkn ftg ne onI hsrc hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx) hcps0
      hidx wfΣt hord hsorts hccl mvp_born_final_hkx hcaps hdeps i bo j c' hb hc).
Qed.
End OriginalsU3.

Section AllU3.
Context {hpxs : mvp_px_sound hxf} {wd : bool} (hord : mvp_orig_orderb3 D kn target md)
  (hsorts : mvp_copy_sorts_okb D kn target md)
  (hccl : mvp_caps_closedb D kn target md) (hcaps : mvp_caps_okb D kn target md)
  (hdeps : mvp_deps_gokb wd D kn target md)
  (hokk : mvp_born_oldkeyb D kn target md T) (hcps0b : mvp_born_cps0b md cps)
  (hicb : mvp_born_keys_icontb D b) (hkeys : mvp_born_keys_chkb2 sb D target md b)
  (htyall : mvp_born_tyck_allb sb D target md (mvp_tab_levels_e D md md T) b).
Local Abbreviation lsc10 := (mvp_lsc_p (mvp_copy_cvy10 D) D).

(** T4 from the weaker key checks: every body of the final born block
    passes [nested_body_check]. *)
Theorem mvp_born_final_bodies_of_u3 : mvp_born_final_bodies orc sb Σ0 kn target md.
Proof.
  rw /mvp_born_final_bodies. fold b cps.
  have hnd := mvp_bixk_final_nodup Σ0 kn target md sb Lf hok.
  apply forall_nth_error_Alli. intros r view hr. cbn [Nat.add].
  destruct (lt_dec r o) as [lt|ge].
  - rw nth_error_app_lt // in hr. rw /mvp_originals nth_error_map in hr.
    destruct (nth_error md.(ind_bodies) r) as [bo|] eqn:hb; [|discriminate]. injection hr as <-.
    exact (@mvp_born_final_original_body_check_cv hpxs wd hord hsorts hccl hcaps hdeps hokk hcps0b r bo hb).
  - rw nth_error_app_ge in hr; [lia|].
    destruct (mvp_copies_T_bixk_n2_in_inv sb D kn target md ik keys T _ _ hnd hr) as (k & cmd & b0 & bc & [hin hc hb er ev]).
    subst view.
    have -> : r = #|md.(ind_bodies)| + (mvp_base_in D (mvp_bkeys T) k + b0).
    { rw -er. move: ge. rw /o mvp_originals_length. lia. }
    exact (@mvp_born_final_copy_body_u2 orc hxf ft ft2 cf gc pc pst gcc Σ0 kn target md sb Lf hup wfp acc hud fkn ftg onI
      hsrc hblk hpa hidx hue hok hpxs hcps0b hicb hkeys htyall k cmd b0 bc hin hc hb).
Qed.
End AllU3.

End BodiesFinalU3.
End NestedMvpBornBodiesFinalU3.

(* ---- run 212: host file NestedMvpBornFinalStepU3.v ---- *)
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
  NestedMvpBornOrigBx NestedMvpBornBodiesFinal
  NestedMvpBornBodiesFinalU2 NestedMvpBornFinalStepU NestedMvpBornOrigCv.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal.NestedMvpBornTyckAll MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal.NestedMvpEnvLevels.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinalStepU.NestedMvpBornFinalStepU2 NestedMvpBornFinalStepU3.NestedMvpBornBodiesFinalU3.
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".

Section FinalStepU3.
Context {cf : checker_flags} {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.

(** The bundle of the added decidable checks with the weaker key checks
    [mvp_born_keys_chkb2]; the container-shape check of the keys
    [mvp_born_keys_icontb] is a separate premise. *)
Definition mvp_born_final_extrab3_at (sb : bool) (D : global_declarations) (kn target : kername)
  (md : mutual_inductive_body) (b : mvp_bshared) : bool :=
  mvp_source_okb md && mvp_block_okb md && mvp_indexed_capb D kn target md &&
  mvp_orig_orderb3 D kn target md && mvp_copy_sorts_okb D kn target md &&
  mvp_caps_closedb D kn target md && mvp_caps_okb D kn target md && mvp_deps_gokb true D kn target md &&
  mvp_born_oldkeyb D kn target md b.(bsh_T) && mvp_born_cps0b md b.(bsh_cps) &&
  mvp_born_keys_chkb2 sb D target md b &&
  mvp_born_tyck_allb sb D target md (mvp_tab_levels_e D md md b.(bsh_T)) b.

Definition mvp_born_final_extrab3 (sb : bool) (D : global_declarations) (kn target : kername)
  (md : mutual_inductive_body) : bool :=
  mvp_born_final_extrab3_at sb D kn target md (mvp_bshare_bixk_n3 sb D kn target md).

(** The body premise from the acceptance and the bundle. *)
Theorem mvp_born_final_bodies_u3 {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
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
  mvp_born_final_extrab3 sb Σ0.(declarations) kn target md ->
  mvp_born_final_icontb sb Σ0.(declarations) kn target md ->
  mvp_born_final_bodies orc sb Σ0 kn target md.
Proof.
  intros Lf wfp acc hud fkn ftg ne onI hud0 onI0 hpa hok hx hic.
  have wfΣ0 : wf Σ0 := wf_production_transfer acc Σ0 wfp.
  pose proof (mvp_tab_levels_e_ue_ok (pst := pst) (gcc := gcc) Σ0 kn kn md md0 wfΣ0 hud fkn onI hud0 fkn onI0
    (mvp_bshare_bixk_n3 sb Σ0.(declarations) kn target md).(bsh_T) md.(ind_universes) Σ0 eq_refl) as hue.
  move: hx; rw /mvp_born_final_extrab3 /mvp_born_final_extrab3_at.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP
    [hsrc hblk] hidx] hord] hsorts] hccl] hcaps] hdeps] hokk] hcps0b] hkeys] htyall].
  exact (mvp_born_final_bodies_of_u3 (pst := pst) (gcc := gcc) Σ0 kn target md sb Lf (hup := hup) wfp acc hud fkn ftg ne onI
    hsrc hblk hpa hidx hue hok (hpxs := hpxs) (wd := true) hord hsorts hccl hcaps hdeps hokk hcps0b hic hkeys htyall).
Qed.

(** The born step with no undischarged premise (one oracle). *)
Theorem nested_target_step_born_final_u3 {pc : PositivityCriterion} {pst : PositivityStable}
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
  mvp_born_final_extrab3 sb rest kn tg md ->
  mvp_born_final_icontb sb rest kn tg md ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro) ×
  (on_inductive (pc := pcuic_positivity_criterion) (lift_typing typing) (Σ0, md.(ind_universes)) tg mt ×
   (supported_decl tg mt /\ plain_decl tg mt) ×
   (forall sel, iblock_shape mt sel)).
Proof.
  intros Σ0 tg b mt Lf wfr acc hud fkn onI hud0 onI0 hpa ho hok hx hic.
  have ftg : fresh_global tg rest := mvp_target_name_fresh rest kn.
  have ne : kn <> tg by (intros e; exact (mvp_target_name_neq rest kn (eq_sym e))).
  have hbodies := mvp_born_final_bodies_u3 (gcc := structural_guard_checker_correct) (pst := pst) (hpxs := hpxs)
    sb Σ0 kn tg md md0 (hup := hup) wfr acc hud fkn ftg ne onI hud0 onI0 hpa hok hx hic.
  exact (nested_target_step_born_final orc sb Lf univs retro rest kn md wfr acc hud fkn onI hpa ho hok hbodies).
Qed.

End FinalStepU3.
