(* Run 135: generated twin of NestedMvpBornBodiesFinalU3 at mvp_indexed_capb3 and the late oracle mvp_late_cv3. *)
(* Distributed under the terms of the MIT license. *)
(** * Run 129: the final born bodies from the weakened originals check

    [mvp_orig_orderb4] (NestedMvpBornOrigCv.v) is [mvp_orig_orderb] with
    the late fields checked under the oracle [mvp_late_cv3] (adds
    [mvp_cv_d11], NestedMvpConvRup3.v).  This file is
    NestedMvpBornBodiesFinalU2.v's [mvp_born_final_bodies_of_u2] from
    [mvp_orig_orderb4] instead of [mvp_orig_orderb]; the copies part is
    reused unchanged.  Nothing is wired into the gate. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICClosed PCUICTyping
  PCUICGuardSpecification PCUICWfUniverses PCUICWeakeningTyp PCUICPositivityDefault.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax
  NestedMutualTyping NestedMutualChecking NestedStagedTyping
  NestedMvpCompile NestedMvpCvLead NestedMvpTarget NestedMvpInfer NestedMvpIContainer NestedMvpILead
  NestedMvpCtorTyping NestedMvpShare NestedMvpBorn NestedMvpBornChecks NestedMvpBornIxW NestedMvpBornNu
  NestedMvpArgSOpenD15 NestedMvpBornBeta2 NestedMvpBornKey NestedMvpBornGxS NestedMvpBornL11 NestedMvpBornN15
  NestedMvpBornFinal NestedMvpBornArityN2 NestedMvpBornArityFinal NestedMvpBornArity NestedMvpBornLevels
  NestedMvpBodyCheck NestedMvpBornCtorN2 NestedMvpBornFinalStep
  NestedMvpCapT NestedMvpBornOrigBx NestedMvpBornValidN2 NestedMvpBornCtorAsm NestedMvpBornBodyFinal
  NestedMvpBornTyckAll NestedMvpBornFieldCkC NestedMvpUeMono NestedMvpBornCtorN15
  NestedMvpBornLp NestedMvpEnvLevels NestedMvpFixLeq NestedMvpFixN2 NestedMvpBornLeadN2 NestedMvpBornLeadGx2 NestedMvpBornLx
  NestedMvpBornN2Bridge NestedMvpBornOld NestedMvpBornTyping NestedMvpBornChecksN3 NestedMvpLateG NestedMvpBornCtor
  NestedMvpBornBodiesFinal NestedMvpFixLeq2 NestedMvpBornBodyFinalU2 NestedMvpBornBodiesFinalU2
  NestedMvpConvRup3 NestedMvpBornOrigCv.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.SetModel Require Import NestedMvpBornBodiesFinalU3 NestedMvpIndexed3 NestedMvpBornGxS NestedMvpConvRup3 NestedMvpBornOrigCv NestedMvpBornTwinsIx NestedMvpXOracleSTypI5 NestedMvpSrcArityI5 NestedMvpCtorTypingI5 NestedMvpArgUpI5 NestedMvpArgSOpenZI5 NestedMvpArgSOpenZ11I5 NestedMvpArgSOpenZ12I5 NestedMvpArgSOpenZ13I5 NestedMvpArgSOpenZ14I5 NestedMvpArgSOpenD15I5 NestedMvpBornCtorAsmI5 NestedMvpBodyCheckI5 NestedMvpBornBodiesFinalI5 NestedMvpBornOrigCvI5 NestedMvpBornBodiesFinalU2I5.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section BodiesFinalU3.
Context {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2} {cf : checker_flags}
  {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).
Let univs := md.(ind_universes).
Let Σ : global_env_ext := (Σ0, univs).
Local Notation D := Σ0.(declarations).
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
  (hidx : mvp_indexed_capb3 D kn target md)
  (hue : mvp_ue_ok (Some (Lf T)) (global_ext_levels Σ))
  (hok : mvp_born_okb_final sb D kn target md Lf b).


Section OriginalsU3.
Context {wd : bool} (hord : mvp_orig_orderb4 D kn target md) (hsorts : mvp_copy_sorts_okb D kn target md)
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
  { rewrite /mvp_originals nth_error_map hb. reflexivity. }
  have hr : nth_error (mvp_originals D kn target md ++ cps) i = Some (mvp_original_body D kn target md bo).
  { rewrite nth_error_app_lt; [rewrite mvp_originals_length; now apply nth_error_Some_length in hb|]. exact hor. }
  have hnd : forallb (fun c => forallb is_assumption (List.rev c.(cstr_args))) bo.(ind_ctors).
  { move: (proj1 (forallb_forall _ _) hsrc bo (nth_error_In _ _ hb)) => /andP [_ h].
    apply forallb_forall. intros c hc. move: (proj1 (forallb_forall _ _) h c hc) => /andP [? _]. done. }
  have hnp : Sort.is_propositional bo.(ind_sort) = false.
  { move: (proj1 (forallb_forall _ _) hsrc bo (nth_error_In _ _ hb)) => /andP [h _].
    destruct (Sort.is_propositional _); [discriminate|reflexivity]. }
  have ob := mvp_source_body Σ0 kn md onI i bo hb.
  have har : nested_arity_check Σ target mt o (mvp_params md) i (mvp_original_body D kn target md bo)
    := mvp_original_arity_check (ft := ft) (mvp_pst := pst) (gcc := gcc) Σ0 kn target md wfp acc fkn onI hpa hidx i bo hb.
  apply (nested_mvp_body_check_of Σ kn target univs (mvp_params md) _ _ i _ hr).
  - exact (fst har).
  - exact (All_nth_error _ _ _ _ _ (mvp_born_final_originals_valid sb D kn target md Lf hok) hor).
  - exact (All_nth_error _ _ _ _ _ (mvp_born_final_parameters sb D kn target md) hr).
  - apply forall_nth_error_All. intros j c hj. cbn in hj. rewrite nth_error_map in hj.
    destruct (nth_error bo.(ind_ctors) j) as [c'|] eqn:hc; [|discriminate]. injection hj as <-.
    exact (mvp_original_ncc_typed_cv (pst := pst) (gcc := gcc) sb Σ0 kn target md ik keys T
      (hup := hup) (hcvx := mvp_cvx_sound_cv10 Σ0 wfΣ0) wfΣ0 hud fkn ftg ne onI hsrc hblk hpa hidx hcps0
      wfΣt hord hsorts hccl mvp_born_final_hkx hcaps hdeps i bo j c' hb hc).
  - cbn [mvp_original_body nbv_constructors nbv_sort nbv_elimination].
    apply (mvp_check_ind_sorts_gen Σ Σ _ _ _ _ _ _ _ _ _ hnp hnp (ind_sorts ob)).
    have hsm : Forall (Forall (fun a => constructor_arg_smaller (PCUICLookup.global_ext_constraints Σ) a bo.(ind_sort)))
      (ind_cunivs ob).
    { destruct (ind_sorts ob) as [_ [hs]]. move: hs hnp. destruct (ind_sort bo); try discriminate. intros hs _. exact hs. }
    rewrite (on_ind_body_cunivs _ _ _ _ _ ob hnd) in hsm.
    move: hsm hnp. destruct (ind_sort bo) as [| |l]; try discriminate. intros hsm _.
    rewrite map_map. apply Forall_map. apply Forall_forall. intros c hc.
    apply (mvp_original_universes_smaller _ D kn target md bo c l hcaps (nth_error_In _ _ hb) hc).
    exact (proj1 (Forall_forall _ _) hsm _ (in_map (fun c => map decl_sort (cstr_args c)) _ _ hc)).
  - exact (snd har).
  - apply forall_nth_error_All. intros j c hj. cbn in hj. rewrite nth_error_map in hj.
    destruct (nth_error bo.(ind_ctors) j) as [c'|] eqn:hc; [|discriminate]. injection hj as <-.
    have hpl : #|mvp_params md| = #|md.(ind_params)| by rewrite /mvp_params List.length_rev length_map.
    rewrite (mvp_original_body_indices Σ0 kn target md wfΣ0 fkn onI hidx i bo hb) (mvp_params_context md hpa) hpl.
    exact (mvp_original_ncc_indices_cv (pst := pst) (gcc := gcc) sb Σ0 kn target md ik keys T
      (hup := hup) (hcvx := mvp_cvx_sound_cv10 Σ0 wfΣ0) wfΣ0 hud fkn ftg ne onI hsrc hblk hpa hidx hcps0
      wfΣt hord hsorts hccl mvp_born_final_hkx hcaps hdeps i bo j c' hb hc).
Qed.
End OriginalsU3.

Section AllU3.
Context {hpxs : mvp_px_sound hxf} {wd : bool} (hord : mvp_orig_orderb4 D kn target md)
  (hsorts : mvp_copy_sorts_okb D kn target md)
  (hccl : mvp_caps_closedb D kn target md) (hcaps : mvp_caps_okb D kn target md)
  (hdeps : mvp_deps_gokb wd D kn target md)
  (hokk : mvp_born_oldkeyb D kn target md T) (hcps0b : mvp_born_cps0b md cps)
  (hicb : mvp_born_keys_icontb D b) (hkeys : mvp_born_keys_chkb2 sb D target md b)
  (htyall : mvp_born_tyck_allb sb D target md (mvp_tab_levels_e D md md T) b).
Local Notation lsc10 := (mvp_lsc_p (mvp_copy_cvy10 D) D).

(** T4 from the weaker key checks: every body of the final born block
    passes [nested_body_check]. *)
Theorem mvp_born_final_bodies_of_u3 : mvp_born_final_bodies orc sb Σ0 kn target md.
Proof.
  rewrite /mvp_born_final_bodies. fold b cps.
  have hnd := mvp_bixk_final_nodup Σ0 kn target md sb Lf hok.
  apply forall_nth_error_Alli. intros r view hr. cbn [Nat.add].
  destruct (lt_dec r o) as [lt|ge].
  - rewrite nth_error_app_lt // in hr. rewrite /mvp_originals nth_error_map in hr.
    destruct (nth_error md.(ind_bodies) r) as [bo|] eqn:hb; [|discriminate]. injection hr as <-.
    exact (@mvp_born_final_original_body_check_cv wd hord hsorts hccl hcaps hdeps hokk hcps0b r bo hb).
  - rewrite nth_error_app_ge in hr; [lia|].
    destruct (mvp_copies_T_bixk_n2_in_inv sb D kn target md ik keys T _ _ hnd hr) as (k & cmd & b0 & bc & [hin hc hb er ev]).
    subst view.
    have -> : r = #|md.(ind_bodies)| + (mvp_base_in D (mvp_bkeys T) k + b0).
    { rewrite -er. move: ge. rewrite /o mvp_originals_length. lia. }
    exact (@mvp_born_final_copy_body_u2 orc hxf ft ft2 cf gc pc pst gcc Σ0 kn target md sb Lf hup wfp acc hud fkn ftg onI
      hsrc hblk hpa hidx hue hok hpxs hcps0b hicb hkeys htyall k cmd b0 bc hin hc hb).
Qed.
End AllU3.

End BodiesFinalU3.
