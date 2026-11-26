(* Run 135: generated twin of NestedMvpArgSOpenZ13 at mvp_indexed_capb3 and the late oracle mvp_late_cv3. *)
(** * Run 115 (D114-2): the n13 argument check

    [mvp_sopenz13_arg_mb] is [mvp_sopenz12_arg_mb] (NestedMvpArgSOpenZ12.v)
    with the oracle [mvp_copy_dv7 = mvp_cv_d7 = d6 || c7] (NestedMvpConvCert.v): on top
    of [mvp_cv_d5] the inference may close a comparison by a certified
    normalisation (constants, the lift push [conv_up_Ind] of
    [NestedMvpUpInd]) followed by equality up to binder names.  This makes
    the template/lift step reachable inside the λ/Prod congruence of the
    inference (the lambda's codomain check and the final [T ≤ B] check).
    [mvp_arg_capb_n13 := n12 || sopenz13] (old implies new:
    [mvp_args_capb_n13_of_n12]); the soundness chain
    ([copy_arg_tgt_sopenz13], [copy_arg_tgt_n13_g], [copy_dsubslet_n13],
    [copy_subslet_tgt_n13]) has the n12 statements; the n12 case reuses
    [copy_arg_tgt_n12_g] at the parameter-free twin key.  Soundness of the
    new oracle is [mvp_cv_d7_sound] (same hypotheses as [mvp_cv_d5_sound]).
    No new model hypothesis.  Not wired into the gate. *)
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
  NestedInductiveRenamingPrefix FreshNameInvariance NestedMvpCompile NestedMvpConv NestedMvpConvD NestedMvpConvZ NestedMvpCvLead NestedMvpTarget NestedMvpArgsMt NestedMvpLamX NestedMvpTyping NestedMutualSyntax NestedMvpInferX
  ModelPCUICLemmas NestedMvpInfer NestedMvpCtxInst NestedMvpILead NestedMvpIContainer NestedMvpNorm NestedMvpNormPass NestedMvpNctConv
  NestedMvpXOracle NestedMvpXOracleTyp NestedMvpShare NestedMvpCtorTyping.
From MetaRocq.SetModel Require Import NestedMvpBornLevels NestedMvpArgUp NestedMvpArgSOpen NestedMvpInferZ NestedMvpArgSOpenZ NestedMvpArgSOpenZ7 NestedMvpInferS NestedMvpConvZT NestedMvpConvTmpl NestedMvpInferA NestedMvpArgSOpenZ10 NestedMvpArgSOpenZ11 NestedMvpCopyArity NestedMvpSrcArity
  NestedMvpConvCert NestedMvpArgSOpenZ12.
From MetaRocq.SafeChecker Require PCUICNestedPositivitySyntax.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.SetModel Require Import NestedMvpArgSOpenZ13 NestedMvpIndexed3 NestedMvpBornGxS NestedMvpConvRup3 NestedMvpBornOrigCv NestedMvpBornTwinsIx NestedMvpSrcArityI5 NestedMvpCtorTypingI5 NestedMvpArgUpI5 NestedMvpArgSOpenZI5 NestedMvpArgSOpenZ11I5 NestedMvpArgSOpenZ12I5 NestedMvpBodyCheckI5.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section WithOrc.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.
Local Abbreviation mvp_copy_dv7 := (NestedMvpArgSOpenZ13.mvp_copy_dv7 (orc:=orc)) (only parsing).
Local Abbreviation mvp_sopenz13_arg_mb := (NestedMvpArgSOpenZ13.mvp_sopenz13_arg_mb (orc:=orc)) (only parsing).
Local Abbreviation mvp_sopenz13_arg_mb_inv := (NestedMvpArgSOpenZ13.mvp_sopenz13_arg_mb_inv (orc:=orc)) (only parsing).

Section ChecksN12.
Context {cf : checker_flags}.
Context (ue : option LevelSet.t) (D : global_declarations) (kn target : kername) (md mt : mutual_inductive_body).
Local Abbreviation mvp_arg_capb_n13 := (NestedMvpArgSOpenZ13.mvp_arg_capb_n13 (orc:=orc) (hxf:=hxf) (cf:=cf) ue D kn target md mt) (only parsing).
Local Abbreviation mvp_args_r11_capb_n13 := (NestedMvpArgSOpenZ13.mvp_args_r11_capb_n13 (orc:=orc) (hxf:=hxf) (cf:=cf) ue D kn target md mt) (only parsing).
Local Abbreviation mvp_dargs_go_n13 := (NestedMvpArgSOpenZ13.mvp_dargs_go_n13 (orc:=orc) (hxf:=hxf) (cf:=cf) ue D kn target md mt) (only parsing).
Local Abbreviation mvp_dargs_capb_n13 := (NestedMvpArgSOpenZ13.mvp_dargs_capb_n13 (orc:=orc) (hxf:=hxf) (cf:=cf) ue D kn target md mt) (only parsing).
Local Abbreviation mvp_args_capb_n13 := (NestedMvpArgSOpenZ13.mvp_args_capb_n13 (orc:=orc) (hxf:=hxf) (cf:=cf) ue D kn target md mt) (only parsing).
Local Abbreviation mvp_arg_capb_n13_of_n12 := (NestedMvpArgSOpenZ13.mvp_arg_capb_n13_of_n12 (orc:=orc) (hxf:=hxf) (cf:=cf) ue D kn target md mt) (only parsing).
Local Abbreviation mvp_dargs_go_n13_of_n12 := (NestedMvpArgSOpenZ13.mvp_dargs_go_n13_of_n12 (orc:=orc) (hxf:=hxf) (cf:=cf) ue D kn target md mt) (only parsing).
Local Abbreviation mvp_args_capb_n13_of_n12 := (NestedMvpArgSOpenZ13.mvp_args_capb_n13_of_n12 (orc:=orc) (hxf:=hxf) (cf:=cf) ue D kn target md mt) (only parsing).
Local Abbreviation mvp_args_capb_n13_telescope := (NestedMvpArgSOpenZ13.mvp_args_capb_n13_telescope (orc:=orc) (hxf:=hxf) (cf:=cf) ue D kn target md mt) (only parsing).

End ChecksN12.
Local Abbreviation mvp_arg_capb_n13 := (NestedMvpArgSOpenZ13.mvp_arg_capb_n13 (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_args_r11_capb_n13 := (NestedMvpArgSOpenZ13.mvp_args_r11_capb_n13 (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_dargs_go_n13 := (NestedMvpArgSOpenZ13.mvp_dargs_go_n13 (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_dargs_capb_n13 := (NestedMvpArgSOpenZ13.mvp_dargs_capb_n13 (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_args_capb_n13 := (NestedMvpArgSOpenZ13.mvp_args_capb_n13 (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_arg_capb_n13_of_n12 := (NestedMvpArgSOpenZ13.mvp_arg_capb_n13_of_n12 (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_dargs_go_n13_of_n12 := (NestedMvpArgSOpenZ13.mvp_dargs_go_n13_of_n12 (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_args_capb_n13_of_n12 := (NestedMvpArgSOpenZ13.mvp_args_capb_n13_of_n12 (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_args_capb_n13_telescope := (NestedMvpArgSOpenZ13.mvp_args_capb_n13_telescope (orc:=orc) (hxf:=hxf)) (only parsing).
Section SoundN12.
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
  (hmt0r : mvp_mt0_r mt mt0)
  (hargs13 : mvp_args_capb_n13 ue D kn target md mt0 kc k cmd = true).
Local Abbreviation mdS := (mvp_src_block kn target md mt0) (only parsing).
Local Abbreviation ΣS := (arities_env Σ kn mdS) (only parsing).
Local Abbreviation ui := (k.1.2) (only parsing).
Local Abbreviation Γc := (nested_binders_context kc) (only parsing).
Local Abbreviation sw := (mvp_swap kn target) (only parsing).

Local Abbreviation cmd' := ({| ind_finite := cmd.(ind_finite); ind_npars := 0; ind_npars_rec := 0; ind_params := [];
     ind_bodies := cmd.(ind_bodies); ind_universes := cmd.(ind_universes); ind_variance := cmd.(ind_variance) |}) (only parsing).
Local Abbreviation k' := ((k.1, [])) (only parsing).
Local Abbreviation copy_n13_twin_args11 := (NestedMvpArgSOpenZ13.copy_n13_twin_args11 (orc:=orc) (hxf:=hxf) (cf:=cf) Σ0 kn target md ue k cmd kc mt0 hargs13) (only parsing).
Local Abbreviation copy_n13_twin_args := (NestedMvpArgSOpenZ13.copy_n13_twin_args (orc:=orc) (hxf:=hxf) (cf:=cf) Σ0 kn target md ue k cmd kc mt0 hargs13) (only parsing).
Local Abbreviation copy_n13_twin_args12 := (NestedMvpArgSOpenZ13.copy_n13_twin_args12 (orc:=orc) (hxf:=hxf) (cf:=cf) Σ0 kn target md ue k cmd kc mt0 hargs13) (only parsing).
Local Abbreviation mvp_swap_invol13 := (NestedMvpArgSOpenZ13.mvp_swap_invol13 kn target) (only parsing).

Lemma copy_arg_tgt_sopenz13 (wfΣt : wf Σt.1) a p :
  mvp_sopenz13_arg_mb ue D kn target md mt0 kc ui a p = true ->
  closedn 0 (p.(decl_type)@[ui]) × Σt ;;; md.(ind_params) ,,, Γc |- a : p.(decl_type)@[ui].
Proof.
  intros hh.
  destruct (mvp_sopenz13_arg_mb_inv _ _ _ _ _ _ _ _ _ _ hh) as (L & s & eL & cT & hla & hlT & hinf & hck).
  split; [exact cT|].
  set (T := p.(decl_type)@[ui]) in *.
  set (a' := nested_map_names sw a) in *.
  have hL : LevelSet.Subset L (global_ext_levels Σ). { move: hue. rw eL. exact id. }
  have hwT : wf_universes Σ T := mvp_levels_all_wf Σ L T hL hlT.
  have hw : wf_local Σ (md.(ind_params) ,,, Γc)
    := @copy_params_caps_wf0 orc hxf cf gc pc gcc Σ0 kn target md hup wfΣ0 onI ue hue k' cmd' kc mt0 copy_n13_twin_args.
  have hcvs : mvp_cv_sound Σ (mvp_copy_dv7 D)
    by exact (mvp_cv_d7_sound (lookup_global D) mvp_poly_inst Σ wfΣ0 (fun _ => eq_refl) (mvp_poly_inst_sound Σ) D).
  have hT0 : Σ ;;; [] |- T : tSort s.
  { exact (mvp_infer_cva_sound (lookup_global D) mvp_poly_inst Σ wfΣ0 (fun _ => eq_refl) (mvp_poly_inst_sound Σ) _ hcvs
      T [] _ hinf localenv_nil hwT). }
  have hTΓ : Σ ;;; md.(ind_params) ,,, Γc |- T : tSort s := @copy_closed_0 cf gc pc gcc Σ0 md wfΣ0 _ T (tSort s) hT0 cT eq_refl hw.
  have [hfT _] := typing_fixed Σ _ _ _ sw wfΣ0 hT0 (mvp_swap_fixes Σ0 kn target fkn ftg).
  have wfs : wf ΣS.1 := @mvp_src_wf orc hxf cf gc pc Σ0 kn target md cps hup wfΣ0 hud fkn ftg onI hpa hidx mt0 hmt0r wfΣt.
  pose proof (PCUICWeakeningEnvTyp.weaken_wf_local Σ ΣS.1 _ wfΣ0 (nested_arities_extends Σ kn mdS) wfs hw) as hws.
  change (wf_local ΣS (mvp_hole_pctx md kc)) in hws.
  pose proof (weakening_env_typing Σ _ _ _ hTΓ ΣS.1 wfs (nested_arities_extends Σ kn mdS)) as hTs.
  change (ΣS ;;; mvp_hole_pctx md kc |- T : tSort s) in hTs.
  have hcvss : mvp_cv_sound ΣS (mvp_copy_dv7 (mvp_src_decls D kn mdS))
    by exact (mvp_cv_d7_sound (lookup_global (mvp_src_decls D kn mdS)) mvp_poly_inst ΣS wfs (fun _ => eq_refl)
      (mvp_poly_inst_sound ΣS) (hup := hup) (mvp_src_decls D kn mdS)).
  have hLs : LevelSet.Subset L (global_ext_levels ΣS) by exact hL.
  have hwa : wf_universes ΣS a' := mvp_levels_all_wf ΣS L a' hLs hla.
  have hA0 : ΣS ;;; md.(ind_params) ,,, Γc |- a' : T.
  { move: hck. rw /mvp_check_cvia.
    case ha: (mvp_infer_cva _ _ _ _ a') => [T0|] // hc.
    have ta : ΣS ;;; md.(ind_params) ,,, Γc |- a' : T0.
    { exact (mvp_infer_cva_sound (lookup_global (mvp_src_decls D kn mdS)) mvp_poly_inst ΣS wfs (fun _ => eq_refl)
        (mvp_poly_inst_sound ΣS) (hup := hup) _ hcvss a' _ _ ha hws hwa). }
    exact (mvp_cmp_cv_sound ΣS _ hcvss _ s a' T0 T hc hws ta hTs). }
  have h5 := mvp_src_typing_swap Σ0 kn target md cps wfΣ0 fkn ftg onI hblk hpa hidx hcps0 mt0 hmt0r _ _ _ hA0.
  rw hfT (mvp_params_app Σ0 kn target md wfΣ0 fkn ftg onI)
    (@copy_caps_fixed orc hxf cf gc pc Σ0 kn target md hup wfΣ0 fkn ftg ue hue k' cmd' kc mt0 copy_n13_twin_args) in h5.
  rw /a' mvp_swap_invol13 in h5. exact (h5 gcc).
Qed.

Lemma copy_arg_tgt_n13_g (wfΣt : wf Σt.1) a p : copy_ptype_ok Σ0 kn target md (p.(decl_type)@[ui]) ->
  mvp_arg_capb_n13 ue D kn target md mt0 kc ui a p = true ->
  closedn 0 (p.(decl_type)@[ui]) × Σt ;;; md.(ind_params) ,,, Γc |- a : p.(decl_type)@[ui].
Proof.
  intros hp. rw /mvp_arg_capb_n13.
  destruct (mvp_arg_capb_n12 ue D kn target md mt0 kc ui a p) eqn:h => /= h'.
  - exact (copy_arg_tgt_n12_g Σ0 kn target md cps wfΣ0 hud fkn ftg onI hblk hpa hidx hcps0 ue hue k' cmd'
      kc mt0 hmt0r copy_n13_twin_args12 wfΣt a p hp h).
  - exact (copy_arg_tgt_sopenz13 wfΣt a p h').
Qed.

End SoundN12.
Local Abbreviation copy_n13_twin_args11 := (NestedMvpArgSOpenZ13.copy_n13_twin_args11 (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_n13_twin_args := (NestedMvpArgSOpenZ13.copy_n13_twin_args (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_n13_twin_args12 := (NestedMvpArgSOpenZ13.copy_n13_twin_args12 (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_swap_invol13 := (NestedMvpArgSOpenZ13.mvp_swap_invol13) (only parsing).
End WithOrc.
Local Abbreviation mvp_copy_dv7 := (NestedMvpArgSOpenZ13.mvp_copy_dv7) (only parsing).
Local Abbreviation mvp_sopenz13_arg_mb := (NestedMvpArgSOpenZ13.mvp_sopenz13_arg_mb) (only parsing).
Local Abbreviation mvp_sopenz13_arg_mb_inv := (NestedMvpArgSOpenZ13.mvp_sopenz13_arg_mb_inv) (only parsing).
Local Abbreviation mvp_arg_capb_n13 := (NestedMvpArgSOpenZ13.mvp_arg_capb_n13) (only parsing).
Local Abbreviation mvp_args_r11_capb_n13 := (NestedMvpArgSOpenZ13.mvp_args_r11_capb_n13) (only parsing).
Local Abbreviation mvp_dargs_go_n13 := (NestedMvpArgSOpenZ13.mvp_dargs_go_n13) (only parsing).
Local Abbreviation mvp_dargs_capb_n13 := (NestedMvpArgSOpenZ13.mvp_dargs_capb_n13) (only parsing).
Local Abbreviation mvp_args_capb_n13 := (NestedMvpArgSOpenZ13.mvp_args_capb_n13) (only parsing).
Local Abbreviation mvp_arg_capb_n13_of_n12 := (NestedMvpArgSOpenZ13.mvp_arg_capb_n13_of_n12) (only parsing).
Local Abbreviation mvp_dargs_go_n13_of_n12 := (NestedMvpArgSOpenZ13.mvp_dargs_go_n13_of_n12) (only parsing).
Local Abbreviation mvp_args_capb_n13_of_n12 := (NestedMvpArgSOpenZ13.mvp_args_capb_n13_of_n12) (only parsing).
Local Abbreviation mvp_args_capb_n13_telescope := (NestedMvpArgSOpenZ13.mvp_args_capb_n13_telescope) (only parsing).
Local Abbreviation copy_n13_twin_args11 := (NestedMvpArgSOpenZ13.copy_n13_twin_args11) (only parsing).
Local Abbreviation copy_n13_twin_args := (NestedMvpArgSOpenZ13.copy_n13_twin_args) (only parsing).
Local Abbreviation copy_n13_twin_args12 := (NestedMvpArgSOpenZ13.copy_n13_twin_args12) (only parsing).
Local Abbreviation mvp_swap_invol13 := (NestedMvpArgSOpenZ13.mvp_swap_invol13) (only parsing).
