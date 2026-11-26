(* Run 135: generated twin of NestedMvpArgSOpenD15 at mvp_indexed_capb3 and the late oracle mvp_late_cv3. *)
(* Distributed under the terms of the MIT license. *)
(** * Run 116 (D115-3): the n15 dependent pass

    The dependent pass [mvp_dargs_go_n14] refuses two kinds of keys whose
    arguments are all accepted, because two of its side checks are literal:
    - [mvp_dtype_wb] types the instantiated parameter type with
      [mvp_infer_app], which compares a product domain's inferred sort with
      the binder annotation syntactically (a template inductive at a
      container level [l] has the literal sort [max(0, .., l)], equal to
      [l] only through the constraints);
    - [mvp_dsafe_argb] (an earlier argument that a later parameter type
      depends on must be "safe": closed, universe closed, typed in the
      environment without the block) uses the monomorphic instance test or
      the literal lift-aware check.
    [mvp_dtype_cvb] and [mvp_dsafe_cvb] add, lazily and only when the old
    test fails, the conversion-aware inference [mvp_infer_cva] /
    [mvp_check_cvia] over the oracle [mvp_copy_dv8], in the empty context
    and in the declarations [D] WITHOUT the block (so a safe argument is
    still closed, universe closed and block free: [mvp_dsafe_cvb_typed]).
    The restriction itself is unchanged and decidable: a later parameter
    type may only depend on safe arguments ([mvp_ddeps_okb]).
    [mvp_args_capb_n15 := if n14 then true else dargs_n15]
    ([mvp_args_capb_n15_of_n14]); soundness [copy_dsubslet_n15],
    [copy_subslet_tgt_n15] with the n14 statements.  The argument arm is
    [mvp_arg_capb_n14], unchanged.  No new hypothesis.  Not wired. *)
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
  NestedMvpConvCert NestedMvpArgSOpenZ12
  NestedMvpConvRup NestedMvpArgSOpenZ13 NestedMvpArgSOpenZ14.
From MetaRocq.SafeChecker Require PCUICNestedPositivitySyntax.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.SetModel Require Import NestedMvpArgSOpenD15 NestedMvpIndexed3 NestedMvpBornGxS NestedMvpConvRup3 NestedMvpBornOrigCv NestedMvpBornTwinsIx NestedMvpSrcArityI5 NestedMvpCtorTypingI5 NestedMvpArgUpI5 NestedMvpArgSOpenZI5 NestedMvpArgSOpenZ11I5 NestedMvpArgSOpenZ12I5 NestedMvpArgSOpenZ13I5 NestedMvpArgSOpenZ14I5 NestedMvpBodyCheckI5.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section WithOrc.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.
Local Abbreviation mvp_dtype_cvb := (NestedMvpArgSOpenD15.mvp_dtype_cvb (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_dtype_cvb_of_wb := (NestedMvpArgSOpenD15.mvp_dtype_cvb_of_wb (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_dtype_cvb_inv := (NestedMvpArgSOpenD15.mvp_dtype_cvb_inv (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_dsafe_cvb := (NestedMvpArgSOpenD15.mvp_dsafe_cvb (orc:=orc)) (only parsing).
Local Abbreviation mvp_dsafe_cvb_of_argb := (NestedMvpArgSOpenD15.mvp_dsafe_cvb_of_argb (orc:=orc)) (only parsing).
Local Abbreviation mvp_dsafe_cvb_inv := (NestedMvpArgSOpenD15.mvp_dsafe_cvb_inv (orc:=orc)) (only parsing).

Section ChecksN15.
Context {cf : checker_flags}.
Context (ue : option LevelSet.t) (D : global_declarations) (kn target : kername) (md mt : mutual_inductive_body).
Local Abbreviation mvp_dargs_go_n15 := (NestedMvpArgSOpenD15.mvp_dargs_go_n15 (orc:=orc) (hxf:=hxf) (cf:=cf) ue D kn target md mt) (only parsing).
Local Abbreviation mvp_dargs_go_n15_cons := (NestedMvpArgSOpenD15.mvp_dargs_go_n15_cons (orc:=orc) (hxf:=hxf) (cf:=cf) ue D kn target md mt) (only parsing).
Local Abbreviation mvp_dargs_capb_n15 := (NestedMvpArgSOpenD15.mvp_dargs_capb_n15 (orc:=orc) (hxf:=hxf) (cf:=cf) ue D kn target md mt) (only parsing).
Local Abbreviation mvp_args_capb_n15 := (NestedMvpArgSOpenD15.mvp_args_capb_n15 (orc:=orc) (hxf:=hxf) (cf:=cf) ue D kn target md mt) (only parsing).
Local Abbreviation mvp_args_capb_n15_of_n14 := (NestedMvpArgSOpenD15.mvp_args_capb_n15_of_n14 (orc:=orc) (hxf:=hxf) (cf:=cf) ue D kn target md mt) (only parsing).
Local Abbreviation mvp_args_capb_n15_telescope := (NestedMvpArgSOpenD15.mvp_args_capb_n15_telescope (orc:=orc) (hxf:=hxf) (cf:=cf) ue D kn target md mt) (only parsing).

End ChecksN15.
Local Abbreviation mvp_dargs_go_n15 := (NestedMvpArgSOpenD15.mvp_dargs_go_n15 (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_dargs_go_n15_cons := (NestedMvpArgSOpenD15.mvp_dargs_go_n15_cons (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_dargs_capb_n15 := (NestedMvpArgSOpenD15.mvp_dargs_capb_n15 (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_args_capb_n15 := (NestedMvpArgSOpenD15.mvp_args_capb_n15 (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_args_capb_n15_of_n14 := (NestedMvpArgSOpenD15.mvp_args_capb_n15_of_n14 (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_args_capb_n15_telescope := (NestedMvpArgSOpenD15.mvp_args_capb_n15_telescope (orc:=orc) (hxf:=hxf)) (only parsing).
Section SoundN15.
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
  (hargs15 : mvp_args_capb_n15 ue D kn target md mt0 kc k cmd = true).
Local Abbreviation mdS := (mvp_src_block kn target md mt0) (only parsing).
Local Abbreviation ΣS := (arities_env Σ kn mdS) (only parsing).
Local Abbreviation ui := (k.1.2) (only parsing).
Local Abbreviation Γc := (nested_binders_context kc) (only parsing).
Local Abbreviation sw := (mvp_swap kn target) (only parsing).

Local Abbreviation cmd' := ({| ind_finite := cmd.(ind_finite); ind_npars := 0; ind_npars_rec := 0; ind_params := [];
     ind_bodies := cmd.(ind_bodies); ind_universes := cmd.(ind_universes); ind_variance := cmd.(ind_variance) |}) (only parsing).
Local Abbreviation k' := ((k.1, [])) (only parsing).
Local Abbreviation copy_n15_twin_args14 := (NestedMvpArgSOpenD15.copy_n15_twin_args14 (orc:=orc) (hxf:=hxf) (cf:=cf) Σ0 kn target md ue k cmd kc mt0 hargs15) (only parsing).
Local Abbreviation copy_n15_twin_args := (NestedMvpArgSOpenD15.copy_n15_twin_args (orc:=orc) (hxf:=hxf) (cf:=cf) Σ0 kn target md ue k cmd kc mt0 hargs15) (only parsing).
Local Abbreviation copy_dtype_cv_ok := (NestedMvpArgSOpenD15.copy_dtype_cv_ok (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md (hup:=hup) wfΣ0 fkn ftg ue hue) (only parsing).
Local Abbreviation mvp_dsafe_cvb_typed := (NestedMvpArgSOpenD15.mvp_dsafe_cvb_typed (orc:=orc) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md (hup:=hup) wfΣ0 ue hue k) (only parsing).

Lemma copy_dsubslet_n15 (wfΣt : wf Σt.1) : forall args (ps : context) prev safe (Δ : context),
  subslet Σt (md.(ind_params) ,,, Γc) prev Δ ->
  mvp_dargs_go_n15 ue D kn target md mt0 kc ui prev safe args ps = true ->
  subslet Σt (md.(ind_params) ,,, Γc) (List.rev args ++ prev) (List.rev (subst_instance ui ps) ++ Δ).
Proof.
  induction args as [|a args IH]; intros [|p ps] prev safe Δ hs h.
  - exact hs.
  - discriminate h.
  - discriminate h.
  - rw mvp_dargs_go_n15_cons in h.
    destruct (is_assumption p) eqn:hass; [|discriminate h].
    destruct (mvp_dtype_cvb ue D (mvp_inst_decl ui prev p).(decl_type)) eqn:hT; [|discriminate h].
    destruct (mvp_ddeps_okb safe (subst_instance ui p.(decl_type))); [|discriminate h].
    destruct (mvp_arg_capb_n14 ue D kn target md mt0 kc ui a (mvp_inst_decl ui prev p)) eqn:ha; [|discriminate h].
    rename h into hrest.
    destruct (copy_dtype_cv_ok _ hT) as [hcu hpt].
    have hpt' : copy_ptype_ok Σ0 kn target md ((mvp_inst_decl ui prev p).(decl_type)@[ui])
      by rw (PCUICUnivSubst.closedu_subst_instance ui _ hcu); exact hpt.
    destruct (copy_arg_tgt_n14_g Σ0 kn target md cps wfΣ0 hud fkn ftg onI hblk hpa hidx hcps0 ue hue k' cmd' kc mt0 hmt0r copy_n15_twin_args14 wfΣt a _ hpt' ha) as [_ hta].
    rw (PCUICUnivSubst.closedu_subst_instance ui _ hcu) in hta.
    destruct p as [na [bd|] ty srt]; [discriminate hass|].
    have hs' := cons_let_ass _ _ _ _ na (subst_instance_sort ui srt) a (subst_instance ui ty) hs hta.
    have h := IH ps (a :: prev) _ _ hs' hrest.
    cbn [List.rev]. rw -app_assoc. cbn [app].
    have e : List.rev (subst_instance ui ({| decl_name := na; decl_body := None; decl_type := ty; decl_sort := srt |} :: ps)) ++ Δ =
      List.rev (subst_instance ui ps) ++ (Δ ,, vass na (subst_instance_sort ui srt) (subst_instance ui ty)).
    { rw /subst_instance /subst_instance_context /map_context_su /=. rw -app_assoc. reflexivity. }
    rw e. exact h.
Qed.

(** The analogue of [copy_subslet_tgt_n14] for the n15 argument check. *)
Lemma copy_subslet_tgt_n15 (wfΣt : wf Σt.1) : subslet Σt (md.(ind_params) ,,, Γc) (List.rev k.2) cmd.(ind_params)@[ui].
Proof.
  have hg := hargs15. rw /mvp_args_capb_n15 in hg.
  destruct (mvp_args_capb_n14 ue D kn target md mt0 kc k cmd) eqn:h14.
  - exact (copy_subslet_tgt_n14 Σ0 kn target md cps wfΣ0 hud fkn ftg onI hblk hpa hidx hcps0 ue hue k cmd
      hico hcm hcons kc mt0 hmt0r h14 wfΣt).
  - rw /mvp_dargs_capb_n15 in hg.
    destruct (mvp_dargs_go_n15 ue D kn target md mt0 kc k.1.2 [] [] k.2 (List.rev cmd.(ind_params))) eqn:hd; [|discriminate hg].
    have h := copy_dsubslet_n15 wfΣt _ _ [] [] [] (emptyslet _ _) hd.
      rw !app_nil_r in h.
      have e : List.rev (subst_instance ui (List.rev cmd.(ind_params))) = cmd.(ind_params)@[ui].
      { rw /subst_instance /subst_instance_context /map_context_su /map_context map_rev List.rev_involutive. reflexivity. }
      rw e in h. exact h.
Qed.

End SoundN15.
Local Abbreviation copy_n15_twin_args14 := (NestedMvpArgSOpenD15.copy_n15_twin_args14 (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_n15_twin_args := (NestedMvpArgSOpenD15.copy_n15_twin_args (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_dtype_cv_ok := (NestedMvpArgSOpenD15.copy_dtype_cv_ok (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_dsafe_cvb_typed := (NestedMvpArgSOpenD15.mvp_dsafe_cvb_typed (orc:=orc)) (only parsing).
End WithOrc.
Local Abbreviation mvp_dtype_cvb := (NestedMvpArgSOpenD15.mvp_dtype_cvb) (only parsing).
Local Abbreviation mvp_dtype_cvb_of_wb := (NestedMvpArgSOpenD15.mvp_dtype_cvb_of_wb) (only parsing).
Local Abbreviation mvp_dtype_cvb_inv := (NestedMvpArgSOpenD15.mvp_dtype_cvb_inv) (only parsing).
Local Abbreviation mvp_dsafe_cvb := (NestedMvpArgSOpenD15.mvp_dsafe_cvb) (only parsing).
Local Abbreviation mvp_dsafe_cvb_of_argb := (NestedMvpArgSOpenD15.mvp_dsafe_cvb_of_argb) (only parsing).
Local Abbreviation mvp_dsafe_cvb_inv := (NestedMvpArgSOpenD15.mvp_dsafe_cvb_inv) (only parsing).
Local Abbreviation mvp_dargs_go_n15 := (NestedMvpArgSOpenD15.mvp_dargs_go_n15) (only parsing).
Local Abbreviation mvp_dargs_go_n15_cons := (NestedMvpArgSOpenD15.mvp_dargs_go_n15_cons) (only parsing).
Local Abbreviation mvp_dargs_capb_n15 := (NestedMvpArgSOpenD15.mvp_dargs_capb_n15) (only parsing).
Local Abbreviation mvp_args_capb_n15 := (NestedMvpArgSOpenD15.mvp_args_capb_n15) (only parsing).
Local Abbreviation mvp_args_capb_n15_of_n14 := (NestedMvpArgSOpenD15.mvp_args_capb_n15_of_n14) (only parsing).
Local Abbreviation mvp_args_capb_n15_telescope := (NestedMvpArgSOpenD15.mvp_args_capb_n15_telescope) (only parsing).
Local Abbreviation copy_n15_twin_args14 := (NestedMvpArgSOpenD15.copy_n15_twin_args14) (only parsing).
Local Abbreviation copy_n15_twin_args := (NestedMvpArgSOpenD15.copy_n15_twin_args) (only parsing).
Local Abbreviation copy_dtype_cv_ok := (NestedMvpArgSOpenD15.copy_dtype_cv_ok) (only parsing).
Local Abbreviation mvp_dsafe_cvb_typed := (NestedMvpArgSOpenD15.mvp_dsafe_cvb_typed) (only parsing).
