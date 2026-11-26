(* Run 135: generated twin of NestedMvpBornBodiesFinal at mvp_indexed_capb3 and the late oracle mvp_late_cv3. *)
(** * Run 127 (T4): the body checks of the final born block

    From the final acceptance [mvp_born_okb_final] (and the old decidable
    source checks), every body of the emitted block -- originals and
    copies -- passes [nested_body_check]: [mvp_born_final_bodies].
    This file holds the structural layer: the inversion of the emitted
    copy list, the key consistency and the arity checks (hence the
    well-formedness of the arity environment). *)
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
  NestedMvpBornN2Bridge NestedMvpBornOld NestedMvpBornTyping NestedMvpBornChecksN3 NestedMvpLateG NestedMvpBornCtor.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.SetModel Require Import NestedMvpBornBodiesFinal NestedMvpIndexed3 NestedMvpBornGxS NestedMvpConvRup3 NestedMvpBornOrigCv NestedMvpBornTwinsIx NestedMvpXOracleSTypI5 NestedMvpSrcArityI5 NestedMvpCtorTypingI5 NestedMvpArgUpI5 NestedMvpArgSOpenZI5 NestedMvpArgSOpenZ11I5 NestedMvpArgSOpenZ12I5 NestedMvpArgSOpenZ13I5 NestedMvpArgSOpenZ14I5 NestedMvpArgSOpenD15I5 NestedMvpBornCtorAsmI5 NestedMvpBodyCheckI5.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section InvN2.
Context {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Local Abbreviation mvp_bixk_nodup_n2 := (NestedMvpBornBodiesFinal.mvp_bixk_nodup_n2 (orc:=orc) (hxf:=hxf) (ft:=ft) (ft2:=ft2)) (only parsing).
Local Abbreviation mvp_copies_T_bixk_n2_in_inv := (NestedMvpBornBodiesFinal.mvp_copies_T_bixk_n2_in_inv (orc:=orc) (hxf:=hxf) (ft:=ft) (ft2:=ft2)) (only parsing).
End InvN2.
Local Abbreviation mvp_bixk_nodup_n2 := (NestedMvpBornBodiesFinal.mvp_bixk_nodup_n2) (only parsing).
Local Abbreviation mvp_copies_T_bixk_n2_in_inv := (NestedMvpBornBodiesFinal.mvp_copies_T_bixk_n2_in_inv) (only parsing).

(** The old-key check of the originals (L2e, two cap lists): every key of
    the source block is a key of the final table, at the same base, with the
    same captures, accepted by the oracle cap-sort check, over
    non-propositional bodies. *)
Section OldKeys.
Context {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2} {cf : checker_flags}.
Local Abbreviation mvp_born_oldkeyb := (NestedMvpBornBodiesFinal.mvp_born_oldkeyb (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_binders_eqb_eq := (NestedMvpBornBodiesFinal.mvp_binders_eqb_eq) (only parsing).
Local Abbreviation mvp_born_oldkeyb_at := (NestedMvpBornBodiesFinal.mvp_born_oldkeyb_at (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_born_cps0b := (NestedMvpBornBodiesFinal.mvp_born_cps0b) (only parsing).
Local Abbreviation mvp_born_cps0b_spec := (NestedMvpBornBodiesFinal.mvp_born_cps0b_spec) (only parsing).
End OldKeys.
Local Abbreviation mvp_born_oldkeyb := (NestedMvpBornBodiesFinal.mvp_born_oldkeyb) (only parsing).
Local Abbreviation mvp_binders_eqb_eq := (NestedMvpBornBodiesFinal.mvp_binders_eqb_eq) (only parsing).
Local Abbreviation mvp_born_oldkeyb_at := (NestedMvpBornBodiesFinal.mvp_born_oldkeyb_at) (only parsing).
Local Abbreviation mvp_born_cps0b := (NestedMvpBornBodiesFinal.mvp_born_cps0b) (only parsing).
Local Abbreviation mvp_born_cps0b_spec := (NestedMvpBornBodiesFinal.mvp_born_cps0b_spec) (only parsing).

(** The constructor and key checks added by the final body layer: the
    constructor check bundles the pi-capture list check, the lead check at
    the n2 lead, the n2 fix check of the non-born fixed fields, the index
    lead check and the [mvp_fix_leqb] check of every field; the key check
    adds the source container shape, the order check at [None] when the
    entry uses [None], the base of old keys and [mvp_copy_orderb]. *)
Section FinalChecks.
Context {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2} {cf : checker_flags}.
Local Abbreviation mvp_born_ctor_chkb := (NestedMvpBornBodiesFinal.mvp_born_ctor_chkb (orc:=orc) (hxf:=hxf) (ft:=ft) (ft2:=ft2) (cf:=cf)) (only parsing).
Local Abbreviation mvp_born_key_chkb := (NestedMvpBornBodiesFinal.mvp_born_key_chkb (orc:=orc) (hxf:=hxf) (ft:=ft) (ft2:=ft2) (cf:=cf)) (only parsing).
Local Abbreviation mvp_born_keys_chkb := (NestedMvpBornBodiesFinal.mvp_born_keys_chkb (orc:=orc) (hxf:=hxf) (ft:=ft) (ft2:=ft2) (cf:=cf)) (only parsing).
End FinalChecks.
Local Abbreviation mvp_born_ctor_chkb := (NestedMvpBornBodiesFinal.mvp_born_ctor_chkb) (only parsing).
Local Abbreviation mvp_born_key_chkb := (NestedMvpBornBodiesFinal.mvp_born_key_chkb) (only parsing).
Local Abbreviation mvp_born_keys_chkb := (NestedMvpBornBodiesFinal.mvp_born_keys_chkb) (only parsing).

Section BodiesFinal.
Context {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2} {cf : checker_flags}
  {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).
Local Abbreviation univs := (md.(ind_universes)) (only parsing).
Local Abbreviation Σ := ((Σ0, univs)) (only parsing).
Local Notation D := Σ0.(declarations).
Context (sb : bool) (Lf : mvp_btab -> LevelSet.t).
Local Abbreviation b := (mvp_bshare_bixk_n3 sb D kn target md) (only parsing).
Local Abbreviation T := (b.(bsh_T)) (only parsing).
Local Abbreviation ik := (b.(bsh_sh).(msh_ik)) (only parsing).
Local Abbreviation keys := (b.(bsh_sh).(msh_keys)) (only parsing).
Local Abbreviation cps := (b.(bsh_cps)) (only parsing).
Local Abbreviation mt := (nested_declaration_block target univs (mvp_params md) (mvp_originals D kn target md) cps) (only parsing).
Local Abbreviation o := (#|mvp_originals D kn target md|) (only parsing).
Local Abbreviation Σt := (arities_env Σ target mt) (only parsing).
Context {hup : mvp_up_sound (global_constraints Σ0)}.
Context (wfp : wf (positivity_criterion := pcuic_positivity_criterion) Σ0)
  (acc : accepts_production_positivity pc).
Local Abbreviation wfΣ0 := (wf_production_transfer acc Σ0 wfp) (only parsing).
Let wfΣ0__h := wfΣ0.
Context (hud : on_udecl Σ0.(universes) univs)
  (fkn : fresh_global kn D) (ftg : fresh_global target D) (ne : kn <> target)
  (onI : on_inductive (lift_typing typing) Σ kn md)
  (hsrc : mvp_source_okb md) (hblk : mvp_block_okb md)
  (hpa : forallb is_assumption md.(ind_params))
  (hidx : mvp_indexed_capb3 D kn target md)
  (hue : mvp_ue_ok (Some (Lf T)) (global_ext_levels Σ))
  (hok : mvp_born_okb_final sb D kn target md Lf b).
Local Abbreviation mvp_bixk_final_nodup := (NestedMvpBornBodiesFinal.mvp_bixk_final_nodup (orc:=orc) (hxf:=hxf) (ft:=ft) (ft2:=ft2) (cf:=cf) Σ0 kn target md sb Lf hok) (only parsing).
Local Abbreviation mvp_bixk_final_key_consistent := (NestedMvpBornBodiesFinal.mvp_bixk_final_key_consistent (orc:=orc) (hxf:=hxf) (ft:=ft) (ft2:=ft2) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md sb Lf wfp acc hud fkn onI hsrc hok) (only parsing).

Lemma mvp_born_final_arities_check : Alli (nested_arity_check Σ target mt o (mvp_params md)) 0
  (mvp_originals D kn target md ++ cps).
Proof.
  have hnd := mvp_bixk_final_nodup.
  apply forall_nth_error_Alli. intros r view hr. cbn [Nat.add].
  destruct (lt_dec r o) as [lt|ge].
  - rewrite nth_error_app_lt // in hr. rewrite /mvp_originals nth_error_map in hr.
    destruct (nth_error md.(ind_bodies) r) as [bo|] eqn:hb; [|discriminate]. injection hr as <-.
    exact (mvp_original_arity_check Σ0 kn target md wfp acc fkn onI hpa hidx r bo hb).
  - rewrite nth_error_app_ge in hr; [lia|].
    destruct (mvp_copies_T_bixk_n2_in_inv sb D kn target md ik keys T _ _ hnd hr) as (k & cmd & b0 & bc & [hin hc hb er ev]).
    subst view.
    have -> : r = #|md.(ind_bodies)| + (mvp_base_in D (mvp_bkeys T) k + b0).
    { rewrite -er. move: ge. rewrite  mvp_originals_length. lia. }
    exact (mvp_born_final_arity_check Σ0 kn target md wfΣ0 onI hpa sb Lf b hue hok ik keys wfp mt o _ k cmd hin hc
      (mvp_bixk_final_key_consistent k cmd hin hc) b0 bc hb).
Qed.

Lemma mvp_born_final_target_arities_wf : wf (positivity_criterion := pcuic_positivity_criterion) (arities_env Σ target mt).1.
Proof.
  have h := mvp_born_final_arities_check. have ht := mvp_params_typed_ext Σ0 kn md onI hpa.
  idtac. move: wfp ftg hud h ht. clear.
  destruct Σ0 as [u r rt]. cbn. intros wfΣ0' ftg' hud' h ht.
  exact (nested_arities_env_wf_of_arities u rt r target md.(ind_universes) (mvp_params md) _ _ wfΣ0' ftg' hud' ht h).
Qed.

Lemma mvp_born_final_target_arities_wf_pc : wf Σt.1.
Proof. exact (wf_production_transfer acc _ mvp_born_final_target_arities_wf). Qed.

Section Originals.
Context {wd : bool} (hord : mvp_orig_orderb D kn target md) (hsorts : mvp_copy_sorts_okb D kn target md)
  (hccl : mvp_caps_closedb D kn target md) (hcaps : mvp_caps_okb D kn target md)
  (hdeps : mvp_deps_gokb wd D kn target md)
  (hokk : mvp_born_oldkeyb D kn target md T) (hcps0b : mvp_born_cps0b md cps).

Local Abbreviation hcps0 := (mvp_born_cps0b_spec md cps hcps0b) (only parsing).
Let hcps0__h := hcps0.
Local Abbreviation wfΣt := (mvp_born_final_target_arities_wf_pc) (only parsing).
Let wfΣt__h := wfΣt.
Local Abbreviation mvp_born_final_hkx := (NestedMvpBornBodiesFinal.mvp_born_final_hkx (orc:=orc) (hxf:=hxf) (ft:=ft) (ft2:=ft2) (cf:=cf) Σ0 kn target md sb Lf hue hok hokk) (only parsing).
End Originals.
Local Abbreviation mvp_born_final_hkx := (NestedMvpBornBodiesFinal.mvp_born_final_hkx (orc:=orc) (hxf:=hxf) (ft:=ft) (ft2:=ft2) (cf:=cf) Σ0 kn target md sb Lf hue hok) (only parsing).

Section Copies.
Context {hpxs : mvp_px_sound hxf} (hcps0b : mvp_born_cps0b md cps)
  (hkeys : mvp_born_keys_chkb sb D target md b)
  (htyall : mvp_born_tyck_allb sb D target md (mvp_tab_levels_e D md md T) b).

Local Abbreviation hcps0 := (mvp_born_cps0b_spec md cps hcps0b) (only parsing).
Let hcps0__h := hcps0.
Local Abbreviation wfΣt := (mvp_born_final_target_arities_wf_pc) (only parsing).
Let wfΣt__h := wfΣt.
Local Notation lic10 := (mvp_lic_p (mvp_copy_cvy10 D) D).
Local Notation lsc10 := (mvp_lsc_p (mvp_copy_cvy10 D) D).
End Copies.

Section All.
Context {hpxs : mvp_px_sound hxf} {wd : bool} (hord : mvp_orig_orderb D kn target md)
  (hsorts : mvp_copy_sorts_okb D kn target md)
  (hccl : mvp_caps_closedb D kn target md) (hcaps : mvp_caps_okb D kn target md)
  (hdeps : mvp_deps_gokb wd D kn target md)
  (hokk : mvp_born_oldkeyb D kn target md T) (hcps0b : mvp_born_cps0b md cps)
  (hkeys : mvp_born_keys_chkb sb D target md b)
  (htyall : mvp_born_tyck_allb sb D target md (mvp_tab_levels_e D md md T) b).
End All.

End BodiesFinal.
Local Abbreviation mvp_bixk_final_nodup := (NestedMvpBornBodiesFinal.mvp_bixk_final_nodup) (only parsing).
Local Abbreviation mvp_bixk_final_key_consistent := (NestedMvpBornBodiesFinal.mvp_bixk_final_key_consistent) (only parsing).
Local Abbreviation mvp_born_final_hkx := (NestedMvpBornBodiesFinal.mvp_born_final_hkx) (only parsing).
