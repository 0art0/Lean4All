(* Run 135: generated twin of NestedMvpArgSOpenZ at mvp_indexed_capb3 and the late oracle mvp_late_cv3. *)
(** * Run 101 (D100-2 (a)): the source-open argument arm with lets (n6)

    [mvp_sopenz_arg_mb] is the arm [mvp_sopen_arg_mb] of run 100
    (NestedMvpArgSOpen.v) with the inference [mvp_infer_cv] /
    [mvp_check_cvi] replaced by its let-aware twin [mvp_infer_cvz] /
    [mvp_check_cviz] (NestedMvpInferZ.v): an argument (or a parameter
    type) may now contain [tLetIn], typed by [type_LetIn].  All the other
    restrictions of the run 100 arm stay (all decidable, checked by the
    arm itself): copy-body references are refused (they rename to [kn j]
    absent from [arities_decl md]); [tCase], [tProj], [tFix], [tCoFix]
    are refused (no inference case); the parameter type must be closed
    ([closedn 0]) and of a sort in [D] at [[]]; the levels of the renamed
    argument and of the parameter type must be in [L].

    The file is a mechanical twin of NestedMvpArgSOpen.v (n5 -> n6):
    [mvp_arg_capb_n6 := mvp_arg_capb_n4 || mvp_sopenz_arg_mb],
    [mvp_args_capb_n6] (run 11 route || dependent route), the
    old-implies-new lemmas [mvp_args_capb_n6_of] (from n4) and
    [mvp_args_capb_n6_of_n5] (from n5, by [mvp_sopenz_arg_mb_of]), and the
    soundness [copy_subslet_tgt_n6] (same statement as
    [copy_subslet_tgt_n5], hypothesis [hargs6]). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst
  PCUICTyping PCUICCumulativitySpec PCUICClosed PCUICClosedTyp PCUICCtxInst PCUICInductiveRenaming
  PCUICGuardSpecification PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICUnivSubstitutionConv
  PCUICUnivSubstitutionTyp PCUICCompletion PCUICWeakeningTyp PCUICSubstitution PCUICSubslet PCUICInductiveRenamingFacts.
From MetaRocq.PCUIC Require Import PCUICAbstractUniverseIdentity.
From MetaRocq.PCUIC Require PCUICAlphaAdmissible PCUICAlphaCase.
From MetaRocq.PCUIC Require PCUICUnivSubst.
From MetaRocq.PCUIC Require PCUICTelescopeWf.
From MetaRocq.PCUIC Require PCUICSigmaCalculus PCUICInstConv.
From MetaRocq.PCUIC Require PCUICConversionBoundary.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualTyping
  NestedMutualChecking NestedStagedTyping NestedInductiveRenaming NestedInductiveRenamingTyping
  NestedInductiveRenamingPrefix FreshNameInvariance NestedMvpCompile NestedMvpConv NestedMvpConvD NestedMvpCvLead NestedMvpTarget NestedMvpArgsMt NestedMvpLamX NestedMvpTyping NestedMutualSyntax NestedMvpInferX
  ModelPCUICLemmas NestedMvpInfer NestedMvpCtxInst NestedMvpILead NestedMvpIContainer NestedMvpNorm NestedMvpNormPass NestedMvpNctConv
  NestedMvpXOracle NestedMvpXOracleTyp NestedMvpShare NestedMvpCtorTyping.
From MetaRocq.SetModel Require Import NestedMvpBornLevels NestedMvpArgUp NestedMvpArgSOpen NestedMvpInferZ.
From MetaRocq.SafeChecker Require PCUICNestedPositivitySyntax.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.SetModel Require Import NestedMvpArgSOpenZ NestedMvpIndexed3 NestedMvpBornGxS NestedMvpConvRup3 NestedMvpBornOrigCv NestedMvpBornTwinsIx NestedMvpCtorTypingI5 NestedMvpArgUpI5 NestedMvpBodyCheckI5.

Section WithOrc.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.
Local Abbreviation mvp_sopenz_arg_mb := (NestedMvpArgSOpenZ.mvp_sopenz_arg_mb (orc:=orc)) (only parsing).
Local Abbreviation mvp_sopenz_arg_mb_inv := (NestedMvpArgSOpenZ.mvp_sopenz_arg_mb_inv (orc:=orc)) (only parsing).

Section ChecksN6.
Context {cf : checker_flags}.
Context (ue : option LevelSet.t) (D : global_declarations) (kn target : kername) (md mt : mutual_inductive_body).
Local Abbreviation mvp_arg_capb_n6 := (NestedMvpArgSOpenZ.mvp_arg_capb_n6 (orc:=orc) (hxf:=hxf) (cf:=cf) ue D kn target md mt) (only parsing).
Local Abbreviation mvp_args_r11_capb_n6 := (NestedMvpArgSOpenZ.mvp_args_r11_capb_n6 (orc:=orc) (hxf:=hxf) (cf:=cf) ue D kn target md mt) (only parsing).
Local Abbreviation mvp_dargs_go_n6 := (NestedMvpArgSOpenZ.mvp_dargs_go_n6 (orc:=orc) (hxf:=hxf) (cf:=cf) ue D kn target md mt) (only parsing).
Local Abbreviation mvp_dargs_capb_n6 := (NestedMvpArgSOpenZ.mvp_dargs_capb_n6 (orc:=orc) (hxf:=hxf) (cf:=cf) ue D kn target md mt) (only parsing).
Local Abbreviation mvp_args_capb_n6 := (NestedMvpArgSOpenZ.mvp_args_capb_n6 (orc:=orc) (hxf:=hxf) (cf:=cf) ue D kn target md mt) (only parsing).
Local Abbreviation mvp_arg_capb_n6_of := (NestedMvpArgSOpenZ.mvp_arg_capb_n6_of (orc:=orc) (hxf:=hxf) (cf:=cf) ue D kn target md mt) (only parsing).
Local Abbreviation mvp_dargs_go_n6_of := (NestedMvpArgSOpenZ.mvp_dargs_go_n6_of (orc:=orc) (hxf:=hxf) (cf:=cf) ue D kn target md mt) (only parsing).
Local Abbreviation mvp_args_capb_n6_of := (NestedMvpArgSOpenZ.mvp_args_capb_n6_of (orc:=orc) (hxf:=hxf) (cf:=cf) ue D kn target md mt) (only parsing).
Local Abbreviation mvp_args_capb_n6_of_mt := (NestedMvpArgSOpenZ.mvp_args_capb_n6_of_mt (orc:=orc) (hxf:=hxf) (cf:=cf) ue D kn target md mt) (only parsing).
Local Abbreviation mvp_sopenz_arg_mb_of := (NestedMvpArgSOpenZ.mvp_sopenz_arg_mb_of (orc:=orc) (cf:=cf) ue D kn target md) (only parsing).
Local Abbreviation mvp_arg_capb_n6_of_n5 := (NestedMvpArgSOpenZ.mvp_arg_capb_n6_of_n5 (orc:=orc) (hxf:=hxf) (cf:=cf) ue D kn target md mt) (only parsing).
Local Abbreviation mvp_dargs_go_n6_of_n5 := (NestedMvpArgSOpenZ.mvp_dargs_go_n6_of_n5 (orc:=orc) (hxf:=hxf) (cf:=cf) ue D kn target md mt) (only parsing).
Local Abbreviation mvp_args_capb_n6_of_n5 := (NestedMvpArgSOpenZ.mvp_args_capb_n6_of_n5 (orc:=orc) (hxf:=hxf) (cf:=cf) ue D kn target md mt) (only parsing).
Local Abbreviation mvp_args_capb_n6_telescope := (NestedMvpArgSOpenZ.mvp_args_capb_n6_telescope (orc:=orc) (hxf:=hxf) (cf:=cf) ue D kn target md mt) (only parsing).

End ChecksN6.
Local Abbreviation mvp_arg_capb_n6 := (NestedMvpArgSOpenZ.mvp_arg_capb_n6 (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_args_r11_capb_n6 := (NestedMvpArgSOpenZ.mvp_args_r11_capb_n6 (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_dargs_go_n6 := (NestedMvpArgSOpenZ.mvp_dargs_go_n6 (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_dargs_capb_n6 := (NestedMvpArgSOpenZ.mvp_dargs_capb_n6 (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_args_capb_n6 := (NestedMvpArgSOpenZ.mvp_args_capb_n6 (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_arg_capb_n6_of := (NestedMvpArgSOpenZ.mvp_arg_capb_n6_of (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_dargs_go_n6_of := (NestedMvpArgSOpenZ.mvp_dargs_go_n6_of (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_args_capb_n6_of := (NestedMvpArgSOpenZ.mvp_args_capb_n6_of (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_args_capb_n6_of_mt := (NestedMvpArgSOpenZ.mvp_args_capb_n6_of_mt (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_sopenz_arg_mb_of := (NestedMvpArgSOpenZ.mvp_sopenz_arg_mb_of (orc:=orc)) (only parsing).
Local Abbreviation mvp_arg_capb_n6_of_n5 := (NestedMvpArgSOpenZ.mvp_arg_capb_n6_of_n5 (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_dargs_go_n6_of_n5 := (NestedMvpArgSOpenZ.mvp_dargs_go_n6_of_n5 (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_args_capb_n6_of_n5 := (NestedMvpArgSOpenZ.mvp_args_capb_n6_of_n5 (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_args_capb_n6_telescope := (NestedMvpArgSOpenZ.mvp_args_capb_n6_telescope (orc:=orc) (hxf:=hxf)) (only parsing).

(** ** Soundness *)

Section SoundN6.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).
Local Notation D := Σ0.(declarations).
Local Abbreviation univs := (md.(ind_universes)) (only parsing).
Local Abbreviation Σ := ((Σ0, univs)) (only parsing).
Local Abbreviation Σs := (arities_env Σ kn md) (only parsing).
Context (cps : list nested_body_view).
Local Abbreviation mt := (nested_declaration_block target univs (mvp_params md) (mvp_originals Σ0.(declarations) kn target md) cps) (only parsing).
Local Abbreviation Σt := (arities_env Σ target mt) (only parsing).
Context {hup : mvp_up_sound (global_constraints Σ0)}.
Context {hpxs : mvp_px_sound hxf}.
Context (wfΣ0 : wf Σ0) (hud : on_udecl Σ0.(universes) univs)
  (fkn : fresh_global kn Σ0.(declarations)) (ftg : fresh_global target Σ0.(declarations))
  (onI : on_inductive (lift_typing typing) Σ kn md)
  (hblk : mvp_block_okb md)
  (hpa : forallb is_assumption md.(ind_params))
  (hidx : mvp_indexed_capb3 Σ0.(declarations) kn target md).
Context (hcps0 : md.(ind_bodies) = [] -> cps = [])
  (hcpsa : forall i v, nth_error (mvp_copies Σ0.(declarations) kn target md) i = Some v ->
     ∑ v', (nth_error cps i = Some v') × (mvp_varity v' = mvp_varity v)).
Context (ue : option LevelSet.t) (hue : mvp_ue_ok ue (global_ext_levels Σ))
  (k : mvp_key) (cmd : mutual_inductive_body)
  (hico : mvp_ico cmd k) (hcm : mvp_container D k = Some cmd)
  (hcons : consistent_instance_ext Σ cmd.(ind_universes) k.1.2)
  (kc : list nested_binder)
  (mt0 : mutual_inductive_body)
  (hmt0 : forall i b, nth_error mt0.(ind_bodies) i = Some b ->
    ∑ b', (nth_error mt.(ind_bodies) i = Some b') × (b'.(ind_sort) = b.(ind_sort)) × (b'.(ind_indices) = b.(ind_indices)))
  (hargs6 : mvp_args_capb_n6 ue D kn target md mt0 kc k cmd = true).
Local Abbreviation ui := (k.1.2) (only parsing).
Local Abbreviation Γc := (nested_binders_context kc) (only parsing).
Local Abbreviation sw := (mvp_swap kn target) (only parsing).

Local Abbreviation cmd' := ({| ind_finite := cmd.(ind_finite); ind_npars := 0; ind_npars_rec := 0; ind_params := [];
     ind_bodies := cmd.(ind_bodies); ind_universes := cmd.(ind_universes); ind_variance := cmd.(ind_variance) |}) (only parsing).
Local Abbreviation k' := ((k.1, [])) (only parsing).
Local Abbreviation copy_n6_twin_args4 := (NestedMvpArgSOpenZ.copy_n6_twin_args4 (orc:=orc) (hxf:=hxf) (cf:=cf) Σ0 kn target md ue k cmd kc mt0 hargs6) (only parsing).
Local Abbreviation copy_n6_twin_args := (NestedMvpArgSOpenZ.copy_n6_twin_args (orc:=orc) (hxf:=hxf) (cf:=cf) Σ0 kn target md ue k cmd kc mt0 hargs6) (only parsing).
Local Abbreviation mvp_swap_invol := (NestedMvpArgSOpenZ.mvp_swap_invol kn target) (only parsing).

(** Run 100: soundness of the source-environment open arm. *)
Lemma copy_arg_tgt_sopenz (wfΣt : wf Σt.1) a p :
  mvp_sopenz_arg_mb ue D kn target md kc ui a p = true ->
  closedn 0 (p.(decl_type)@[ui]) × Σt ;;; md.(ind_params) ,,, Γc |- a : p.(decl_type)@[ui].
Proof.
  intros hh.
  destruct (mvp_sopenz_arg_mb_inv _ _ _ _ _ _ _ _ _ hh) as (L & s & eL & cT & hla & hlT & hinf & hck).
  split; [exact cT|].
  set (T := p.(decl_type)@[ui]) in *.
  set (a' := nested_map_names sw a) in *.
  have hL : LevelSet.Subset L (global_ext_levels Σ). { move: hue. rw eL. exact id. }
  have hwT : wf_universes Σ T := mvp_levels_all_wf Σ L T hL hlT.
  have hw : wf_local Σ (md.(ind_params) ,,, Γc)
    := @copy_params_caps_wf0 orc hxf cf gc pc gcc Σ0 kn target md hup wfΣ0 onI ue hue k' cmd' kc mt0 copy_n6_twin_args.
  have hcvs : mvp_cv_sound Σ (mvp_copy_dv D)
    by exact (mvp_cv_d2_sound (lookup_global D) mvp_poly_inst Σ wfΣ0 (fun _ => eq_refl) (mvp_poly_inst_sound Σ) D).
  have hT0 : Σ ;;; [] |- T : tSort s.
  { exact (mvp_infer_cvz_sound (lookup_global D) mvp_poly_inst Σ wfΣ0 (fun _ => eq_refl) (mvp_poly_inst_sound Σ) _ hcvs
      T [] _ hinf localenv_nil hwT). }
  have hTΓ : Σ ;;; md.(ind_params) ,,, Γc |- T : tSort s := @copy_closed_0 cf gc pc gcc Σ0 md wfΣ0 _ T (tSort s) hT0 cT eq_refl hw.
  have [hfT _] := typing_fixed Σ _ _ _ sw wfΣ0 hT0 (mvp_swap_fixes Σ0 kn target fkn ftg).
  have wfs : wf Σs.1 := @mvp_wf_source cf gc pc Σ0 kn md wfΣ0 hud fkn onI.
  pose proof (PCUICWeakeningEnvTyp.weaken_wf_local Σ Σs.1 _ wfΣ0 (nested_arities_extends Σ kn md) wfs hw) as hws.
  change (wf_local Σs (mvp_hole_pctx md kc)) in hws.
  pose proof (weakening_env_typing Σ _ _ _ hTΓ Σs.1 wfs (nested_arities_extends Σ kn md)) as hTs.
  change (Σs ;;; mvp_hole_pctx md kc |- T : tSort s) in hTs.
  have hcvss : mvp_cv_sound Σs (mvp_copy_dv (mvp_src_decls D kn md))
    by exact (mvp_cv_d2_sound (lookup_global (mvp_src_decls D kn md)) mvp_poly_inst Σs wfs (fun _ => eq_refl)
      (mvp_poly_inst_sound Σs) (hup := hup) (mvp_src_decls D kn md)).
  have hLs : LevelSet.Subset L (global_ext_levels Σs) by exact hL.
  have hwa : wf_universes Σs a' := mvp_levels_all_wf Σs L a' hLs hla.
  have hA0 : Σs ;;; md.(ind_params) ,,, Γc |- a' : T.
  { move: hck. rw /mvp_check_cviz.
    case ha: (mvp_infer_cvz _ _ _ _ a') => [T0|] // hc.
    have ta : Σs ;;; md.(ind_params) ,,, Γc |- a' : T0.
    { exact (mvp_infer_cvz_sound (lookup_global (mvp_src_decls D kn md)) mvp_poly_inst Σs wfs (fun _ => eq_refl)
        (mvp_poly_inst_sound Σs) (hup := hup) _ hcvss a' _ _ ha hws hwa). }
    exact (mvp_cmp_cv_sound Σs _ hcvss _ s a' T0 T hc hws ta hTs). }
  have h5 := mvp_typing_swap Σ0 kn target md cps wfΣ0 fkn ftg onI hblk hpa hidx hcps0 _ _ _ hA0.
  rw hfT (mvp_params_app Σ0 kn target md wfΣ0 fkn ftg onI)
    (@copy_caps_fixed orc hxf cf gc pc Σ0 kn target md hup wfΣ0 fkn ftg ue hue k' cmd' kc mt0 copy_n6_twin_args) in h5.
  rw /a' mvp_swap_invol in h5. exact (h5 gcc).
Qed.

Lemma copy_arg_tgt_n6_g (wfΣt : wf Σt.1) a p : copy_ptype_ok Σ0 kn target md (p.(decl_type)@[ui]) ->
  mvp_arg_capb_n6 ue D kn target md mt0 kc ui a p = true ->
  closedn 0 (p.(decl_type)@[ui]) × Σt ;;; md.(ind_params) ,,, Γc |- a : p.(decl_type)@[ui].
Proof.
  intros hp. rw /mvp_arg_capb_n6.
  destruct (mvp_arg_capb_n4 ue D target md mt0 kc ui a p) eqn:h => /= h'.
  - have hargs4 : mvp_args_capb_n4 ue D target md mt0 kc k' cmd' = true := copy_n6_twin_args4.
    exact (copy_arg_tgt_n4_g Σ0 kn target md cps wfΣ0 hud fkn ftg onI hblk hpa hidx hcps0 ue hue k' cmd'
      kc mt0 hmt0 hargs4 wfΣt a p hp h).
  - exact (copy_arg_tgt_sopenz wfΣt a p h').
Qed.

End SoundN6.
Local Abbreviation copy_n6_twin_args4 := (NestedMvpArgSOpenZ.copy_n6_twin_args4 (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_n6_twin_args := (NestedMvpArgSOpenZ.copy_n6_twin_args (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_swap_invol := (NestedMvpArgSOpenZ.mvp_swap_invol) (only parsing).
End WithOrc.
Local Abbreviation mvp_sopenz_arg_mb := (NestedMvpArgSOpenZ.mvp_sopenz_arg_mb) (only parsing).
Local Abbreviation mvp_sopenz_arg_mb_inv := (NestedMvpArgSOpenZ.mvp_sopenz_arg_mb_inv) (only parsing).
Local Abbreviation mvp_arg_capb_n6 := (NestedMvpArgSOpenZ.mvp_arg_capb_n6) (only parsing).
Local Abbreviation mvp_args_r11_capb_n6 := (NestedMvpArgSOpenZ.mvp_args_r11_capb_n6) (only parsing).
Local Abbreviation mvp_dargs_go_n6 := (NestedMvpArgSOpenZ.mvp_dargs_go_n6) (only parsing).
Local Abbreviation mvp_dargs_capb_n6 := (NestedMvpArgSOpenZ.mvp_dargs_capb_n6) (only parsing).
Local Abbreviation mvp_args_capb_n6 := (NestedMvpArgSOpenZ.mvp_args_capb_n6) (only parsing).
Local Abbreviation mvp_arg_capb_n6_of := (NestedMvpArgSOpenZ.mvp_arg_capb_n6_of) (only parsing).
Local Abbreviation mvp_dargs_go_n6_of := (NestedMvpArgSOpenZ.mvp_dargs_go_n6_of) (only parsing).
Local Abbreviation mvp_args_capb_n6_of := (NestedMvpArgSOpenZ.mvp_args_capb_n6_of) (only parsing).
Local Abbreviation mvp_args_capb_n6_of_mt := (NestedMvpArgSOpenZ.mvp_args_capb_n6_of_mt) (only parsing).
Local Abbreviation mvp_sopenz_arg_mb_of := (NestedMvpArgSOpenZ.mvp_sopenz_arg_mb_of) (only parsing).
Local Abbreviation mvp_arg_capb_n6_of_n5 := (NestedMvpArgSOpenZ.mvp_arg_capb_n6_of_n5) (only parsing).
Local Abbreviation mvp_dargs_go_n6_of_n5 := (NestedMvpArgSOpenZ.mvp_dargs_go_n6_of_n5) (only parsing).
Local Abbreviation mvp_args_capb_n6_of_n5 := (NestedMvpArgSOpenZ.mvp_args_capb_n6_of_n5) (only parsing).
Local Abbreviation mvp_args_capb_n6_telescope := (NestedMvpArgSOpenZ.mvp_args_capb_n6_telescope) (only parsing).
Local Abbreviation copy_n6_twin_args4 := (NestedMvpArgSOpenZ.copy_n6_twin_args4) (only parsing).
Local Abbreviation copy_n6_twin_args := (NestedMvpArgSOpenZ.copy_n6_twin_args) (only parsing).
Local Abbreviation mvp_swap_invol := (NestedMvpArgSOpenZ.mvp_swap_invol) (only parsing).
