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
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualChecking NestedStagedTyping NestedInductiveRenaming NestedInductiveRenamingTyping
  NestedInductiveRenamingPrefix FreshNameInvariance NestedMvpCompile NestedMvpConv NestedMvpConvD NestedMvpConvZ NestedMvpCvLead NestedMvpTarget NestedMvpArgsMt NestedMvpLamX NestedMvpTyping NestedMutualSyntax NestedMvpInferX
  ModelPCUICLemmas NestedMvpInfer NestedMvpCtxInst NestedMvpILead NestedMvpIContainer NestedMvpNorm NestedMvpNormPass NestedMvpNctConv
  NestedMvpXOracle NestedMvpBetaX NestedMvpShare NestedMvpCtorTyping.
Import MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping.
Import MetaRocq.SetModel.Nested.NestedMvpBetaX.NestedMvpXOracleTyp.
From MetaRocq.SetModel Require Import NestedMvpBornLevels NestedMvpArgUp NestedMvpArgSOpen NestedMvpInferZ NestedMvpArgSOpenZ NestedMvpArgSOpenZ7 NestedMvpInferS NestedMvpConvZ NestedMvpConvTmpl NestedMvpInferA NestedMvpArgSOpenZ10 NestedMvpArgSOpenZ11 NestedMvpSrcArity
  NestedMvpConvCert NestedMvpArgSOpenZ12
  NestedMvpConvRup NestedMvpArgSOpenZ13 NestedMvpArgSOpenZ14.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpConvZ.NestedMvpConvZT MetaRocq.SetModel.Nested.Pipeline.NestedMvpSrcArity.NestedMvpCopyArity.
From MetaRocq.SafeChecker Require PCUICNestedPositivitySyntax.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section WithOrc.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.

Definition mvp_dtype_cvb {cf : checker_flags} (ue : option LevelSet.t) (D : global_declarations) (T : term) : bool :=
  if mvp_dtype_wb ue D mvp_nx T then true else
  match ue with
  | Some L =>
    if closedn 0 T then if closedu 0 T then if mvp_levels_all L T then
      match mvp_infer_cva (lookup_global D) mvp_poly_inst (mvp_copy_dv8 D) [] T with
      | Some (tSort _) => true
      | _ => false
      end
    else false else false else false
  | None => false
  end.

Lemma mvp_dtype_cvb_of_wb {cf : checker_flags} ue D T : mvp_dtype_wb ue D mvp_nx T -> mvp_dtype_cvb ue D T.
Proof. rw /mvp_dtype_cvb. by move=> ->. Qed.

Lemma mvp_dtype_cvb_inv {cf : checker_flags} ue D T : mvp_dtype_cvb ue D T = true ->
  (mvp_dtype_wb ue D mvp_nx T = true) +
  (∑ L s, ue = Some L /\ closedn 0 T = true /\ closedu 0 T = true /\ mvp_levels_all L T = true /\
     mvp_infer_cva (lookup_global D) mvp_poly_inst (mvp_copy_dv8 D) [] T = Some (tSort s)).
Proof.
  rw /mvp_dtype_cvb. destruct (mvp_dtype_wb ue D mvp_nx T); [intros _; left; reflexivity|].
  destruct ue as [L|]; [|discriminate].
  destruct (closedn 0 T) eqn:hc; [|discriminate]. destruct (closedu 0 T) eqn:hcu; [|discriminate].
  destruct (mvp_levels_all L T) eqn:hl; [|discriminate].
  destruct mvp_infer_cva as [T0|] eqn:hi; [|discriminate].
  destruct T0; try discriminate. intros _. right. eexists L, _. repeat split; try eassumption; reflexivity.
Qed.

Definition mvp_dsafe_cvb {cf : checker_flags} (ue : option LevelSet.t) (D : global_declarations) (ui : Instance.t)
  (a : term) (p : context_decl) : bool :=
  if mvp_dsafe_argb ue D ui a p then true else
  match ue with
  | Some L =>
    let T := subst_instance ui p.(decl_type) in
    if closedu 0 a then if closedn 0 a then if closedn 0 T then if mvp_levels_all L a then if mvp_levels_all L T then
      match mvp_infer_cva (lookup_global D) mvp_poly_inst (mvp_copy_dv8 D) [] T with
      | Some (tSort s) => mvp_check_cvia (lookup_global D) mvp_poly_inst (mvp_copy_dv8 D) [] s a T
      | _ => false
      end
    else false else false else false else false else false
  | None => false
  end.

Lemma mvp_dsafe_cvb_of_argb {cf : checker_flags} ue D ui a p : mvp_dsafe_argb ue D ui a p -> mvp_dsafe_cvb ue D ui a p.
Proof. rw /mvp_dsafe_cvb. by move=> ->. Qed.

Lemma mvp_dsafe_cvb_inv {cf : checker_flags} ue D ui a p : mvp_dsafe_cvb ue D ui a p = true ->
  (mvp_dsafe_argb ue D ui a p = true) +
  (∑ L s, ue = Some L /\ closedu 0 a = true /\ closedn 0 a = true /\ closedn 0 (subst_instance ui p.(decl_type)) = true /\
     mvp_levels_all L a = true /\ mvp_levels_all L (subst_instance ui p.(decl_type)) = true /\
     mvp_infer_cva (lookup_global D) mvp_poly_inst (mvp_copy_dv8 D) [] (subst_instance ui p.(decl_type)) = Some (tSort s) /\
     mvp_check_cvia (lookup_global D) mvp_poly_inst (mvp_copy_dv8 D) [] s a (subst_instance ui p.(decl_type)) = true).
Proof.
  rw /mvp_dsafe_cvb. destruct (mvp_dsafe_argb ue D ui a p); [intros _; left; reflexivity|].
  destruct ue as [L|]; [|discriminate]. cbv zeta.
  destruct (closedu 0 a) eqn:hcu; [|discriminate]. destruct (closedn 0 a) eqn:hc; [|discriminate].
  destruct (closedn 0 (subst_instance ui p.(decl_type))) eqn:hcT; [|discriminate].
  destruct (mvp_levels_all L a) eqn:hla; [|discriminate].
  destruct (mvp_levels_all L (subst_instance ui p.(decl_type))) eqn:hlT; [|discriminate].
  destruct mvp_infer_cva as [T0|] eqn:hi; [|discriminate].
  destruct T0; try discriminate. intros hck. right. eexists L, _. repeat split; try eassumption; reflexivity.
Qed.

Section ChecksN15.
Context {cf : checker_flags}.
Context (ue : option LevelSet.t) (D : global_declarations) (kn target : kername) (md mt : mutual_inductive_body).

Fixpoint mvp_dargs_go_n15 (caps : list nested_binder) (ui : Instance.t) (prev : list term) (safe : list bool)
  (args : list term) (ps : context) : bool :=
  match args, ps with
  | [], [] => true
  | a :: args, p :: ps =>
    if is_assumption p then
    if mvp_dtype_cvb ue D (mvp_inst_decl ui prev p).(decl_type) then
    if mvp_ddeps_okb safe (subst_instance ui p.(decl_type)) then
    if mvp_arg_capb_n14 ue D kn target md mt caps ui a (mvp_inst_decl ui prev p) then
      mvp_dargs_go_n15 caps ui (a :: prev) (mvp_dsafe_cvb ue D ui a (mvp_inst_decl ui prev p) :: safe) args ps
    else false else false else false else false
  | _, _ => false
  end.

Lemma mvp_dargs_go_n15_cons caps ui prev safe a args p ps :
  mvp_dargs_go_n15 caps ui prev safe (a :: args) (p :: ps) =
  if is_assumption p then
  if mvp_dtype_cvb ue D (mvp_inst_decl ui prev p).(decl_type) then
  if mvp_ddeps_okb safe (subst_instance ui p.(decl_type)) then
  if mvp_arg_capb_n14 ue D kn target md mt caps ui a (mvp_inst_decl ui prev p) then
    mvp_dargs_go_n15 caps ui (a :: prev) (mvp_dsafe_cvb ue D ui a (mvp_inst_decl ui prev p) :: safe) args ps
  else false else false else false else false.
Proof. reflexivity. Qed.

Definition mvp_dargs_capb_n15 (caps : list nested_binder) (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  if mvp_dargs_go_n15 caps k.1.2 [] [] k.2 (List.rev cmd.(ind_params)) then mvp_cap_tel_wb ue D mvp_wx caps else false.

Definition mvp_args_capb_n15 (caps : list nested_binder) (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  if mvp_args_capb_n14 ue D kn target md mt caps k cmd then true else mvp_dargs_capb_n15 caps k cmd.

Lemma mvp_args_capb_n15_of_n14 caps k cmd : mvp_args_capb_n14 ue D kn target md mt caps k cmd -> mvp_args_capb_n15 caps k cmd.
Proof. rw /mvp_args_capb_n15. by move=> ->. Qed.

Lemma mvp_args_capb_n15_telescope caps k cmd : mvp_args_capb_n15 caps k cmd -> mvp_cap_tel_wb ue D mvp_wx caps.
Proof.
  rw /mvp_args_capb_n15. case: ifP.
  - move=> h _. exact (mvp_args_capb_n14_telescope ue D kn target md mt caps k cmd h).
  - move=> _. rw /mvp_dargs_capb_n15. by case: ifP.
Qed.

End ChecksN15.
Section SoundN15.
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
  (hidx : mvp_indexed_asmb orc hxf md).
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
Let mdS := mvp_src_block kn target md mt0.
Let ΣS := arities_env Σ kn mdS.
Let ui := k.1.2.
Let Γc : context := nested_binders_context kc.
Let sw := mvp_swap kn target.

Let cmd' : mutual_inductive_body :=
  {| ind_finite := cmd.(ind_finite); ind_npars := 0; ind_npars_rec := 0; ind_params := [];
     ind_bodies := cmd.(ind_bodies); ind_universes := cmd.(ind_universes); ind_variance := cmd.(ind_variance) |}.
Let k' : mvp_key := (k.1, []).

Lemma copy_n15_twin_args14 : mvp_args_capb_n14 ue D kn target md mt0 kc k' cmd' = true.
Proof.
  rw /mvp_args_capb_n14 /mvp_args_r11_capb_n14 /=. by rw (mvp_args_capb_n15_telescope _ _ _ _ _ _ _ _ _ hargs15).
Qed.

Lemma copy_n15_twin_args : mvp_args_capb_mt ue D target md mt0 kc k' cmd' = true.
Proof.
  rw /mvp_args_capb_mt /mvp_args_r11_capb_mt /=. by rw (mvp_args_capb_n15_telescope _ _ _ _ _ _ _ _ _ hargs15).
Qed.

(** The widened parameter-type test gives what [copy_dtype_ok] gives. *)
Lemma copy_dtype_cv_ok T : mvp_dtype_cvb ue D T = true -> closedu 0 T × copy_ptype_ok Σ0 kn target md T.
Proof.
  intros h. destruct (mvp_dtype_cvb_inv _ _ _ h) as [h0|(L & s & eL & hc & hcu & hlT & hinf)].
  - exact (copy_dtype_ok Σ0 kn target md wfΣ0 fkn ftg ue hue _ _ h0).
  - have hL : LevelSet.Subset L (global_ext_levels Σ). { move: hue. rw eL. exact id. }
    have hwT : wf_universes Σ T := mvp_levels_all_wf Σ L T hL hlT.
    have hcvs : mvp_cv_sound Σ (mvp_copy_dv8 D)
      by exact (mvp_cv_d8_sound (lookup_global D) mvp_poly_inst Σ wfΣ0 (fun _ => eq_refl) (mvp_poly_inst_sound Σ) D).
    have hT0 : Σ ;;; [] |- T : tSort s.
    { exact (mvp_infer_cva_sound (lookup_global D) mvp_poly_inst Σ wfΣ0 (fun _ => eq_refl) (mvp_poly_inst_sound Σ) _ hcvs
        T [] _ hinf localenv_nil hwT). }
    exact (copy_dtype_ok_of_typing Σ0 kn target md wfΣ0 fkn ftg T _ hcu hwT hT0).
Qed.

(** What the widened safety test means: the argument is closed, universe
    closed and typed, at the instantiated parameter type, in the empty
    context of the environment without the block. *)
Lemma mvp_dsafe_cvb_typed a p : mvp_dsafe_argb ue D ui a p = false -> mvp_dsafe_cvb ue D ui a p = true ->
  (closedu 0 a = true) × (closedn 0 a = true) × (closedn 0 (p.(decl_type)@[ui]) = true) ×
  ∑ s, (Σ ;;; [] |- p.(decl_type)@[ui] : tSort s) × (Σ ;;; [] |- a : p.(decl_type)@[ui]).
Proof.
  intros h0 h.
  destruct (mvp_dsafe_cvb_inv _ _ _ _ _ h) as [h1|(L & s & eL & hcu & hc & hcT & hla & hlT & hinf & hck)]; [congruence|].
  set (T := p.(decl_type)@[ui]) in *.
  have hL : LevelSet.Subset L (global_ext_levels Σ). { move: hue. rw eL. exact id. }
  have hwT : wf_universes Σ T := mvp_levels_all_wf Σ L T hL hlT.
  have hwa : wf_universes Σ a := mvp_levels_all_wf Σ L a hL hla.
  have hcvs : mvp_cv_sound Σ (mvp_copy_dv8 D)
    by exact (mvp_cv_d8_sound (lookup_global D) mvp_poly_inst Σ wfΣ0 (fun _ => eq_refl) (mvp_poly_inst_sound Σ) D).
  have hT0 : Σ ;;; [] |- T : tSort s.
  { exact (mvp_infer_cva_sound (lookup_global D) mvp_poly_inst Σ wfΣ0 (fun _ => eq_refl) (mvp_poly_inst_sound Σ) _ hcvs
      T [] _ hinf localenv_nil hwT). }
  repeat split; try assumption. exists s. split; [exact hT0|].
  move: hck. rw /mvp_check_cvia.
  case ha: (mvp_infer_cva _ _ _ _ a) => [T0|] // hc'.
  have ta : Σ ;;; [] |- a : T0.
  { exact (mvp_infer_cva_sound (lookup_global D) mvp_poly_inst Σ wfΣ0 (fun _ => eq_refl) (mvp_poly_inst_sound Σ) _ hcvs
      a _ _ ha localenv_nil hwa). }
  exact (mvp_cmp_cv_sound Σ _ hcvs _ s a T0 T hc' localenv_nil ta hT0).
Qed.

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
End WithOrc.
