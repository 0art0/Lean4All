(** * Run 106: the n8 argument check (C4 fix)

    Twin of NestedMvpArgSOpenZ7.v (not edited): [mvp_sopenz8_arg_mb] is
    [mvp_sopenz7_arg_mb] with the inference [mvp_infer_cvz] replaced by
    [mvp_infer_cvs] (NestedMvpInferS.v: binder / let / lift sorts compared
    with their annotations through the oracle, two-sided, instead of
    syntactically).  [mvp_arg_capb_n8 := n6 || sopenz8]; the key-level
    checks and the soundness chain ([copy_arg_tgt_sopenz8],
    [copy_arg_tgt_n8_g], [copy_dsubslet_n8], [copy_subslet_tgt_n8]) are the
    n7 ones with the same statements.  Not wired into the gate. *)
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
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualChecking NestedStagedTyping NestedInductiveRenaming NestedInductiveRenamingTyping
  NestedInductiveRenamingPrefix FreshNameInvariance NestedMvpCompile NestedMvpConv NestedMvpConvD NestedMvpConvZ NestedMvpCvLead NestedMvpTarget NestedMvpArgsMt NestedMvpLamX NestedMvpTyping NestedMutualSyntax NestedMvpInferX
  ModelPCUICLemmas NestedMvpInfer NestedMvpCtxInst NestedMvpILead NestedMvpIContainer NestedMvpNorm NestedMvpNormPass NestedMvpNctConv
  NestedMvpXOracle NestedMvpBetaX NestedMvpShare NestedMvpCtorTyping.
Import MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping.
Import MetaRocq.SetModel.Nested.NestedMvpBetaX.NestedMvpXOracleTyp.
From MetaRocq.SetModel Require Import NestedMvpBornLevels NestedMvpArgUp NestedMvpArgSOpen NestedMvpInferZ NestedMvpArgSOpenZ NestedMvpArgSOpenZ7 NestedMvpInferS.
From MetaRocq.SafeChecker Require PCUICNestedPositivitySyntax.
From Stdlib Require Import ssreflect ssrbool.

Section WithOrc.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.

Definition mvp_sopenz8_arg_mb {cf : checker_flags} (ue : option LevelSet.t) (D : global_declarations) (kn target : kername)
  (md : mutual_inductive_body) (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  match ue with
  | Some L =>
    let T := subst_instance ui p.(decl_type) in
    let Ds := mvp_src_decls D kn md in
    let a' := nested_map_names (mvp_swap kn target) a in
    closedn 0 T && mvp_levels_all L a' && mvp_levels_all L T &&
    match mvp_infer_cvs (lookup_global D) mvp_poly_inst (mvp_copy_dv3 D) [] T with
    | Some (tSort s) => mvp_check_cvis (lookup_global Ds) mvp_poly_inst (mvp_copy_dv3 Ds) (mvp_hole_pctx md caps) s a' T
    | _ => false
    end
  | None => false
  end.

Lemma mvp_sopenz8_arg_mb_inv {cf : checker_flags} ue D kn target md caps ui a p : mvp_sopenz8_arg_mb ue D kn target md caps ui a p = true ->
  ∑ L s, ue = Some L /\ closedn 0 (subst_instance ui p.(decl_type)) /\
    mvp_levels_all L (nested_map_names (mvp_swap kn target) a) /\ mvp_levels_all L (subst_instance ui p.(decl_type)) /\
    mvp_infer_cvs (lookup_global D) mvp_poly_inst (mvp_copy_dv3 D) [] (subst_instance ui p.(decl_type)) = Some (tSort s) /\
    mvp_check_cvis (lookup_global (mvp_src_decls D kn md)) mvp_poly_inst (mvp_copy_dv3 (mvp_src_decls D kn md))
      (mvp_hole_pctx md caps) s (nested_map_names (mvp_swap kn target) a) (subst_instance ui p.(decl_type)).
Proof.
  rw /mvp_sopenz8_arg_mb. destruct ue as [L|]; [|discriminate].
  move=> /andP [/andP [/andP [h1 h2] h3] h4].
  destruct mvp_infer_cvs as [T0|] eqn:hi; [|discriminate].
  destruct T0; try discriminate.
  eexists L, _. repeat split; eassumption.
Qed.

Section ChecksN8.
Context {cf : checker_flags}.
Context (ue : option LevelSet.t) (D : global_declarations) (kn target : kername) (md mt : mutual_inductive_body).

Definition mvp_arg_capb_n8 (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  mvp_arg_capb_n6 ue D kn target md mt caps ui a p || mvp_sopenz8_arg_mb ue D kn target md caps ui a p.

Definition mvp_args_r11_capb_n8 (caps : list nested_binder) (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  forallb2 (mvp_arg_capb_n8 caps k.1.2) k.2 (List.rev cmd.(ind_params)) && mvp_cap_tel_wb ue D mvp_wx caps.

Fixpoint mvp_dargs_go_n8 (caps : list nested_binder) (ui : Instance.t) (prev : list term) (safe : list bool)
  (args : list term) (ps : context) : bool :=
  match args, ps with
  | [], [] => true
  | a :: args, p :: ps =>
    is_assumption p && mvp_dtype_wb ue D mvp_nx (mvp_inst_decl ui prev p).(decl_type) &&
    mvp_ddeps_okb safe (subst_instance ui p.(decl_type)) &&
    mvp_arg_capb_n8 caps ui a (mvp_inst_decl ui prev p) &&
    mvp_dargs_go_n8 caps ui (a :: prev) (mvp_dsafe_argb ue D ui a (mvp_inst_decl ui prev p) :: safe) args ps
  | _, _ => false
  end.

Definition mvp_dargs_capb_n8 (caps : list nested_binder) (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  mvp_dargs_go_n8 caps k.1.2 [] [] k.2 (List.rev cmd.(ind_params)) && mvp_cap_tel_wb ue D mvp_wx caps.

Definition mvp_args_capb_n8 (caps : list nested_binder) (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  mvp_args_r11_capb_n8 caps k cmd || mvp_dargs_capb_n8 caps k cmd.

Lemma mvp_arg_capb_n8_of_n6 caps ui a p : mvp_arg_capb_n6 ue D kn target md mt caps ui a p -> mvp_arg_capb_n8 caps ui a p.
Proof. rw /mvp_arg_capb_n8. by move=> ->. Qed.

Lemma mvp_dargs_go_n8_of_n6 caps ui prev safe args ps :
  mvp_dargs_go_n6 ue D kn target md mt caps ui prev safe args ps -> mvp_dargs_go_n8 caps ui prev safe args ps.
Proof.
  revert ui prev safe ps. induction args as [|a args IH]; intros ui prev safe [|p ps]; cbn; try done.
  move=> /andP [/andP [/andP [/andP [h1 h2] h3] h4] h5].
  rw h1 h2 h3 (mvp_arg_capb_n8_of_n6 _ _ _ _ h4) /=. exact (IH _ _ _ _ h5).
Qed.

Lemma mvp_args_capb_n8_of_n6 caps k cmd : mvp_args_capb_n6 ue D kn target md mt caps k cmd -> mvp_args_capb_n8 caps k cmd.
Proof.
  rw /mvp_args_capb_n6 /mvp_args_r11_capb_n6 /mvp_dargs_capb_n6 /mvp_args_capb_n8 /mvp_args_r11_capb_n8 /mvp_dargs_capb_n8.
  move=> /orP [/andP [h1 h2]|/andP [h1 h2]].
  - apply/orP; left. rw h2 andbT. move: h1.
    generalize k.2 (List.rev cmd.(ind_params)). induction l as [|a l IH]; intros [|p ps]; cbn; try done.
    move=> /andP [ha hl]. rw (mvp_arg_capb_n8_of_n6 _ _ _ _ ha). exact (IH _ hl).
  - apply/orP; right. rw h2 andbT. exact (mvp_dargs_go_n8_of_n6 _ _ _ _ _ _ h1).
Qed.

Lemma mvp_args_capb_n8_telescope caps k cmd : mvp_args_capb_n8 caps k cmd -> mvp_cap_tel_wb ue D mvp_wx caps.
Proof. rw /mvp_args_capb_n8 /mvp_args_r11_capb_n8 /mvp_dargs_capb_n8. by move=> /orP [/andP [_ ->]|/andP [_ ->]]. Qed.

(** Coverage: the n8 check accepts everything the n7 check accepts. *)
Lemma mvp_sopenz8_of_z7 caps ui a p : mvp_sopenz7_arg_mb ue D kn target md caps ui a p -> mvp_sopenz8_arg_mb ue D kn target md caps ui a p.
Proof.
  rw /mvp_sopenz7_arg_mb /mvp_sopenz8_arg_mb. destruct ue as [L|]; [|done].
  move=> /andP [h1 h2]. rw h1 /=. move: h2.
  destruct (mvp_infer_cvz _ _ _ [] _) as [T0|] eqn:hi; [|done].
  rw (mvp_infer_cvs_of _ _ _ _ _ _ hi). destruct T0; try done.
  exact (mvp_check_cvis_of _ _ _ _ _ _ _).
Qed.

Lemma mvp_arg_capb_n8_of_n7 caps ui a p : mvp_arg_capb_n7 ue D kn target md mt caps ui a p -> mvp_arg_capb_n8 caps ui a p.
Proof.
  rw /mvp_arg_capb_n7 /mvp_arg_capb_n8. move=> /orP [->|h] //. by rw (mvp_sopenz8_of_z7 _ _ _ _ h) orbT.
Qed.

Lemma mvp_dargs_go_n8_of_n7 caps ui prev safe args ps :
  mvp_dargs_go_n7 ue D kn target md mt caps ui prev safe args ps -> mvp_dargs_go_n8 caps ui prev safe args ps.
Proof.
  revert ui prev safe ps. induction args as [|a args IH]; intros ui prev safe [|p ps]; cbn; try done.
  move=> /andP [/andP [/andP [/andP [h1 h2] h3] h4] h5].
  rw h1 h2 h3 (mvp_arg_capb_n8_of_n7 _ _ _ _ h4) /=. exact (IH _ _ _ _ h5).
Qed.

Lemma mvp_args_capb_n8_of_n7 caps k cmd : mvp_args_capb_n7 ue D kn target md mt caps k cmd -> mvp_args_capb_n8 caps k cmd.
Proof.
  rw /mvp_args_capb_n7 /mvp_args_r11_capb_n7 /mvp_dargs_capb_n7 /mvp_args_capb_n8 /mvp_args_r11_capb_n8 /mvp_dargs_capb_n8.
  move=> /orP [/andP [h1 h2]|/andP [h1 h2]].
  - apply/orP; left. rw h2 andbT. move: h1.
    generalize k.2 (List.rev cmd.(ind_params)). induction l as [|a l IH]; intros [|p ps]; cbn; try done.
    move=> /andP [ha hl]. rw (mvp_arg_capb_n8_of_n7 _ _ _ _ ha). exact (IH _ hl).
  - apply/orP; right. rw h2 andbT. exact (mvp_dargs_go_n8_of_n7 _ _ _ _ _ _ h1).
Qed.

End ChecksN8.

(** ** Soundness *)
Section SoundN8.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).
Local Abbreviation D := Σ0.(declarations).
Let univs := md.(ind_universes).
Let Σ : global_env_ext := (Σ0, univs).
Let Σs := arities_env Σ kn md.
Context (cps : list nested_body_view).
Let mt := nested_declaration_block target univs (mvp_params md) (mvp_originals Σ0.(declarations) kn target md) cps.
Let Σt := arities_env Σ target mt.
Context {hup : mvp_up_sound (global_constraints Σ0)}.
Context {hpxs : mvp_px_sound hxf}.
Context (wfΣ0 : wf Σ0) (hud : on_udecl Σ0.(universes) univs)
  (fkn : fresh_global kn Σ0.(declarations)) (ftg : fresh_global target Σ0.(declarations))
  (onI : on_inductive (lift_typing typing) Σ kn md)
  (hblk : mvp_block_okb md)
  (hpa : forallb is_assumption md.(ind_params))
  (hidx : mvp_indexed_capb Σ0.(declarations) kn target md).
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
  (hargs8 : mvp_args_capb_n8 ue D kn target md mt0 kc k cmd = true).
Let ui := k.1.2.
Let Γc : context := nested_binders_context kc.
Let sw := mvp_swap kn target.

Let cmd' : mutual_inductive_body :=
  {| ind_finite := cmd.(ind_finite); ind_npars := 0; ind_npars_rec := 0; ind_params := [];
     ind_bodies := cmd.(ind_bodies); ind_universes := cmd.(ind_universes); ind_variance := cmd.(ind_variance) |}.
Let k' : mvp_key := (k.1, []).

Lemma copy_n8_twin_args6 : mvp_args_capb_n6 ue D kn target md mt0 kc k' cmd' = true.
Proof.
  rw /mvp_args_capb_n6 /mvp_args_r11_capb_n6 /=. by rw (mvp_args_capb_n8_telescope _ _ _ _ _ _ _ _ _ hargs8).
Qed.

Lemma copy_n8_twin_args : mvp_args_capb_mt ue D target md mt0 kc k' cmd' = true.
Proof.
  rw /mvp_args_capb_mt /mvp_args_r11_capb_mt /=. by rw (mvp_args_capb_n8_telescope _ _ _ _ _ _ _ _ _ hargs8).
Qed.

Lemma mvp_swap_invol8 t : nested_map_names sw (nested_map_names sw t) = t.
Proof.
  rw (nested_map_names_compose sw sw (fun k => k)).
  - intros x. rw /sw /mvp_swap.
    destruct (eqb_spec x kn) as [->|nk].
    + destruct (eqb_spec target kn) as [etk|nt]; [by rw etk|]. rw eqb_refl. reflexivity.
    + destruct (eqb_spec x target) as [->|nt].
      * rw eqb_refl. reflexivity.
      * destruct (eqb_spec x kn); [congruence|]. destruct (eqb_spec x target); [congruence|reflexivity].
  - exact (PCUICNestedPositivitySyntax.nested_map_names_id t).
Qed.

Lemma copy_arg_tgt_sopenz8 (wfΣt : wf Σt.1) a p :
  mvp_sopenz8_arg_mb ue D kn target md kc ui a p = true ->
  closedn 0 (p.(decl_type)@[ui]) × Σt ;;; md.(ind_params) ,,, Γc |- a : p.(decl_type)@[ui].
Proof.
  intros hh.
  destruct (mvp_sopenz8_arg_mb_inv _ _ _ _ _ _ _ _ _ hh) as (L & s & eL & cT & hla & hlT & hinf & hck).
  split; [exact cT|].
  set (T := p.(decl_type)@[ui]) in *.
  set (a' := nested_map_names sw a) in *.
  have hL : LevelSet.Subset L (global_ext_levels Σ). { move: hue. rw eL. exact id. }
  have hwT : wf_universes Σ T := mvp_levels_all_wf Σ L T hL hlT.
  have hw : wf_local Σ (md.(ind_params) ,,, Γc)
    := @copy_params_caps_wf0 orc hxf cf gc pc gcc Σ0 kn target md hup hpxs wfΣ0 onI ue hue k' cmd' kc mt0 copy_n8_twin_args.
  have hcvs : mvp_cv_sound Σ (mvp_copy_dv3 D)
    by exact (mvp_cv_d3_sound (lookup_global D) mvp_poly_inst Σ wfΣ0 (fun _ => eq_refl) (mvp_poly_inst_sound Σ) D).
  have hT0 : Σ ;;; [] |- T : tSort s.
  { exact (mvp_infer_cvs_sound (lookup_global D) mvp_poly_inst Σ wfΣ0 (fun _ => eq_refl) (mvp_poly_inst_sound Σ) _ hcvs
      T [] _ hinf localenv_nil hwT). }
  have hTΓ : Σ ;;; md.(ind_params) ,,, Γc |- T : tSort s := @copy_closed_0 cf gc pc gcc Σ0 md wfΣ0 _ T (tSort s) hT0 cT eq_refl hw.
  have [hfT _] := typing_fixed Σ _ _ _ sw wfΣ0 hT0 (mvp_swap_fixes Σ0 kn target fkn ftg).
  have wfs : wf Σs.1 := @mvp_wf_source cf gc pc Σ0 kn md wfΣ0 hud fkn onI.
  pose proof (PCUICWeakeningEnvTyp.weaken_wf_local Σ Σs.1 _ wfΣ0 (nested_arities_extends Σ kn md) wfs hw) as hws.
  change (wf_local Σs (mvp_hole_pctx md kc)) in hws.
  pose proof (weakening_env_typing Σ _ _ _ hTΓ Σs.1 wfs (nested_arities_extends Σ kn md)) as hTs.
  change (Σs ;;; mvp_hole_pctx md kc |- T : tSort s) in hTs.
  have hcvss : mvp_cv_sound Σs (mvp_copy_dv3 (mvp_src_decls D kn md))
    by exact (mvp_cv_d3_sound (lookup_global (mvp_src_decls D kn md)) mvp_poly_inst Σs wfs (fun _ => eq_refl)
      (mvp_poly_inst_sound Σs) (hup := hup) (mvp_src_decls D kn md)).
  have hLs : LevelSet.Subset L (global_ext_levels Σs) by exact hL.
  have hwa : wf_universes Σs a' := mvp_levels_all_wf Σs L a' hLs hla.
  have hA0 : Σs ;;; md.(ind_params) ,,, Γc |- a' : T.
  { move: hck. rw /mvp_check_cvis.
    case ha: (mvp_infer_cvs _ _ _ _ a') => [T0|] // hc.
    have ta : Σs ;;; md.(ind_params) ,,, Γc |- a' : T0.
    { exact (mvp_infer_cvs_sound (lookup_global (mvp_src_decls D kn md)) mvp_poly_inst Σs wfs (fun _ => eq_refl)
        (mvp_poly_inst_sound Σs) (hup := hup) _ hcvss a' _ _ ha hws hwa). }
    exact (mvp_cmp_cv_sound Σs _ hcvss _ s a' T0 T hc hws ta hTs). }
  have h5 := mvp_typing_swap Σ0 kn target md cps wfΣ0 fkn ftg onI hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx) hcps0 _ _ _ hA0.
  rw hfT (mvp_params_app Σ0 kn target md wfΣ0 fkn ftg onI)
    (@copy_caps_fixed orc hxf cf gc pc Σ0 kn target md hup hpxs wfΣ0 fkn ftg ue hue k' cmd' kc mt0 copy_n8_twin_args) in h5.
  rw /a' mvp_swap_invol8 in h5. exact (h5 gcc).
Qed.

Lemma copy_arg_tgt_n8_g (wfΣt : wf Σt.1) a p : copy_ptype_ok Σ0 kn target md (p.(decl_type)@[ui]) ->
  mvp_arg_capb_n8 ue D kn target md mt0 kc ui a p = true ->
  closedn 0 (p.(decl_type)@[ui]) × Σt ;;; md.(ind_params) ,,, Γc |- a : p.(decl_type)@[ui].
Proof.
  intros hp. rw /mvp_arg_capb_n8.
  destruct (mvp_arg_capb_n6 ue D kn target md mt0 kc ui a p) eqn:h => /= h'.
  - exact (copy_arg_tgt_n6_g Σ0 kn target md cps wfΣ0 hud fkn ftg onI hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx) hcps0 ue hue k' cmd'
      kc mt0 hmt0 copy_n8_twin_args6 wfΣt a p hp h).
  - exact (copy_arg_tgt_sopenz8 wfΣt a p h').
Qed.

Lemma copy_dsubslet_n8 (wfΣt : wf Σt.1) : forall args (ps : context) prev safe (Δ : context),
  subslet Σt (md.(ind_params) ,,, Γc) prev Δ ->
  mvp_dargs_go_n8 ue D kn target md mt0 kc ui prev safe args ps = true ->
  subslet Σt (md.(ind_params) ,,, Γc) (List.rev args ++ prev) (List.rev (subst_instance ui ps) ++ Δ).
Proof.
  induction args as [|a args IH]; intros [|p ps] prev safe Δ hs h; cbn in h; try discriminate.
  - exact hs.
  - move/andP: h => [/andP [/andP [/andP [hass hT] _] ha] hrest].
    destruct (copy_dtype_ok Σ0 kn target md wfΣ0 fkn ftg ue hue _ _ hT) as [hcu hpt].
    have hpt' : copy_ptype_ok Σ0 kn target md ((mvp_inst_decl ui prev p).(decl_type)@[ui])
      by rw (PCUICUnivSubst.closedu_subst_instance ui _ hcu); exact hpt.
    destruct (copy_arg_tgt_n8_g wfΣt a _ hpt' ha) as [_ hta].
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

(** The analogue of [copy_subslet_tgt] for the n7 argument check. *)
Lemma copy_subslet_tgt_n8 (wfΣt : wf Σt.1) : subslet Σt (md.(ind_params) ,,, Γc) (List.rev k.2) cmd.(ind_params)@[ui].
Proof.
  have hg := hargs8. rw /mvp_args_capb_n8 in hg.
  destruct (mvp_args_r11_capb_n8 ue D kn target md mt0 kc k cmd) eqn:h11.
  2:{ cbn [orb] in hg. destruct (andb_prop _ _ hg) as [hd _].
      have h := copy_dsubslet_n8 wfΣt _ _ [] [] [] (emptyslet _ _) hd.
      rw !app_nil_r in h.
      have e : List.rev (subst_instance ui (List.rev cmd.(ind_params))) = cmd.(ind_params)@[ui].
      { rw /subst_instance /subst_instance_context /map_context_su /map_context map_rev List.rev_involutive. reflexivity. }
      rw e in h. exact h. }
  apply subslet_closed. rw /subst_instance /subst_instance_context /map_context_su.
  apply All2_map_right.
  have hass : All (fun d => is_assumption d) cmd.(ind_params).
  { move: (proj1 (copy_icontainer_g k cmd hico)). rw /mvp_icontainer => /andP [/andP [_ h] _]. exact (forallb_All _ _ h). }
  have hall : All (fun p => In p cmd.(ind_params)) cmd.(ind_params).
  { eapply Forall_All; [exact (fun _ hx => hx)|]. apply Forall_forall. intros x hx. exact hx. }
  have h0 := All2_rev _ _ _ _ _ (forallb2_All2 (proj1 (andb_prop _ _ h11))). rw List.rev_involutive in h0.
  apply (All2_impl (All2_All_mix_right hall (All2_All_mix_right hass h0))). intros a p [[[ha] hp] hin].
  destruct (copy_arg_tgt_n8_g wfΣt a p (copy_ptype_ok_in Σ0 kn target md wfΣ0 fkn ftg k cmd hcm hcons p hin) ha) as [e ht].
  split; [|split].
  - destruct p as [na [bd|] ty s]; easy.
  - exact e.
  - exact ht.
Qed.

End SoundN8.
End WithOrc.
