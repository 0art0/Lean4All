(** * Run 96 (D95-2): the lift-stripping argument arm over the whole classifier

    [mvp_arg_capb_mt] accepts a lifted argument [tUp .. (tUp .. x)] only
    when the stripped term [x] is a copy reference ([mvp_upcopy_arg_mb_mt]).
    The arm [mvp_upc_wb (mvp_arg_capb_mt ..)] strips the lift chain with the
    same reader [mvp_upc] and hands [x] to the WHOLE classifier at the
    innermost lift source [tSort s0]: so a lifted reference to an original
    body ([tUp (tUp (target 0 ..))], run 95 entries 0, 2, 4, 7) and a lifted
    closed type ([tUp (tUp unit)], entry 0) are classified by the existing
    arms (original-body / closed-type arms of [mvp_arg_r9_capb]).  The arm
    is not recursive (the inner classifier is [mvp_arg_capb_mt], not the
    widened one), and decidable.

    [mvp_arg_capb_n4] is the widened classifier; [mvp_args_capb_n4] the
    widened argument check (both the run 11 and the dependent route).
    Soundness: [copy_arg_tgt_n4_g] (the analogue of [copy_arg_tgt_g]) and
    [copy_subslet_tgt_n4] (the analogue of [copy_subslet_tgt]), under the
    hypotheses of section [Copy] of [NestedMvpCtorTyping] with [hargs]
    replaced by the widened check [hargs4].  The inner arms are used through
    [copy_arg_tgt_g] instantiated at a parameter-free twin of the container
    (its statement reads the container only through [hargs], whose
    telescope conjunct is the one of [hargs4]). *)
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
From MetaRocq.SetModel Require Import GuardInst.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualChecking NestedStagedTyping NestedInductiveRenaming NestedInductiveRenamingTyping
  NestedInductiveRenamingPrefix FreshNameInvariance NestedMvpCompile NestedMvpConv NestedMvpConvD NestedMvpCvLead NestedMvpTarget NestedMvpArgsMt NestedMvpLamX NestedMvpTyping NestedMutualSyntax NestedMvpInferX
  ModelPCUICLemmas NestedMvpInfer NestedMvpCtxInst NestedMvpILead NestedMvpIContainer NestedMvpNorm NestedMvpNormPass NestedMvpNctConv
  NestedMvpXOracle NestedMvpBetaX NestedMvpShare NestedMvpCtorTyping.
Import MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping.
Import MetaRocq.SetModel.Nested.NestedMvpBetaX.NestedMvpXOracleTyp.
From Stdlib Require Import ssreflect ssrbool.

Section WithOrc.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.

Section ChecksN4.
Context (ue : option LevelSet.t) (D : global_declarations) (target : kername) (md mt : mutual_inductive_body).

Definition mvp_upg_arg_mb (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  mvp_upc_wb ue (mvp_arg_capb_mt ue D target md mt caps ui) ui a p.

Definition mvp_arg_capb_n4 (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  mvp_arg_capb_mt ue D target md mt caps ui a p || mvp_upg_arg_mb caps ui a p.

Definition mvp_args_r11_capb_n4 (caps : list nested_binder) (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  forallb2 (mvp_arg_capb_n4 caps k.1.2) k.2 (List.rev cmd.(ind_params)) && mvp_cap_tel_wb ue D mvp_wx caps.

Fixpoint mvp_dargs_go_n4 (caps : list nested_binder) (ui : Instance.t) (prev : list term) (safe : list bool)
  (args : list term) (ps : context) : bool :=
  match args, ps with
  | [], [] => true
  | a :: args, p :: ps =>
    is_assumption p && mvp_dtype_wb ue D mvp_nx (mvp_inst_decl ui prev p).(decl_type) &&
    mvp_ddeps_okb safe (subst_instance ui p.(decl_type)) &&
    mvp_arg_capb_n4 caps ui a (mvp_inst_decl ui prev p) &&
    mvp_dargs_go_n4 caps ui (a :: prev) (mvp_dsafe_argb ue D ui a (mvp_inst_decl ui prev p) :: safe) args ps
  | _, _ => false
  end.

Definition mvp_dargs_capb_n4 (caps : list nested_binder) (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  mvp_dargs_go_n4 caps k.1.2 [] [] k.2 (List.rev cmd.(ind_params)) && mvp_cap_tel_wb ue D mvp_wx caps.

Definition mvp_args_capb_n4 (caps : list nested_binder) (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  mvp_args_r11_capb_n4 caps k cmd || mvp_dargs_capb_n4 caps k cmd.

Lemma mvp_arg_capb_n4_of caps ui a p : mvp_arg_capb_mt ue D target md mt caps ui a p -> mvp_arg_capb_n4 caps ui a p.
Proof. rw /mvp_arg_capb_n4. by move=> ->. Qed.

Lemma mvp_dargs_go_n4_of caps ui prev safe args ps :
  mvp_dargs_go_mt ue D target md mt caps ui prev safe args ps -> mvp_dargs_go_n4 caps ui prev safe args ps.
Proof.
  induction args as [|a args IH] in prev, safe, ps |- *; destruct ps as [|p ps]; cbn; try done.
  move=> /andP [/andP [/andP [/andP [h1 h2] h3] h4] h5].
  rw h1 h2 h3 (mvp_arg_capb_n4_of _ _ _ _ h4) /=. exact (IH _ _ _ h5).
Qed.

(** The widened check accepts every key accepted by [mvp_args_capb_mt]. *)
Lemma mvp_args_capb_n4_of caps k cmd : mvp_args_capb_mt ue D target md mt caps k cmd -> mvp_args_capb_n4 caps k cmd.
Proof.
  rw /mvp_args_capb_mt /mvp_args_r11_capb_mt /mvp_dargs_capb_mt /mvp_args_capb_n4 /mvp_args_r11_capb_n4 /mvp_dargs_capb_n4.
  move=> /orP [/andP [h1 h2]|/andP [h1 h2]].
  - apply/orP; left. rw h2 andbT. move: h1. generalize (List.rev cmd.(ind_params)). generalize k.2.
    induction l as [|a l IH]; intros [|p ps]; cbn; try done.
    move=> /andP [ha hl]. rw (mvp_arg_capb_n4_of _ _ _ _ ha). exact (IH _ hl).
  - apply/orP; right. rw h2 andbT. exact (mvp_dargs_go_n4_of _ _ _ _ _ _ h1).
Qed.

Lemma mvp_args_capb_n4_telescope caps k cmd : mvp_args_capb_n4 caps k cmd -> mvp_cap_tel_wb ue D mvp_wx caps.
Proof. rw /mvp_args_capb_n4 /mvp_args_r11_capb_n4 /mvp_dargs_capb_n4. by move=> /orP [/andP [_ ->]|/andP [_ ->]]. Qed.

Lemma mvp_upg_arg_mb_inv caps ui a p : mvp_upg_arg_mb caps ui a p = true ->
  { s' : sort & { s0 : sort & { x : term |
    subst_instance ui p.(decl_type) = tSort s' /\
    mvp_upc ue a s' = Some (s0, x) /\ closedu 0 (tSort s0) /\
    mvp_arg_capb_mt ue D target md mt caps ui x (vass p.(decl_name) p.(decl_sort) (tSort s0)) = true } } }.
Proof.
  rw /mvp_upg_arg_mb /mvp_upc_wb.
  destruct (mvp_noup a) eqn:hn; [discriminate|].
  destruct (subst_instance ui p.(decl_type)) eqn:hT; try discriminate.
  lazymatch type of hT with _ = tSort ?s1 =>
    destruct (mvp_upc ue a s1) as [[s0 x]|] eqn:hu; [|discriminate];
    destruct (closedu 0 (tSort s0)) eqn:hc; [|discriminate];
    intros h; exists s1, s0, x; repeat split; assumption end.
Qed.

End ChecksN4.

(** ** Soundness *)

Section SoundN4.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).
Local Abbreviation D := Σ0.(declarations).
Let univs := md.(ind_universes).
Let Σ : global_env_ext := (Σ0, univs).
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
  (hmt0 : forall i b, nth_error mt0.(ind_bodies) i = Some b ->
    ∑ b', (nth_error mt.(ind_bodies) i = Some b') × (b'.(ind_sort) = b.(ind_sort)) × (b'.(ind_indices) = b.(ind_indices)))
  (hargs4 : mvp_args_capb_n4 ue D target md mt0 kc k cmd = true).
Let ui := k.1.2.
Let Γc : context := nested_binders_context kc.

(** The parameter-free twin of the container and of the key: its argument
    check is the capture telescope alone. *)
Let cmd' : mutual_inductive_body :=
  {| ind_finite := cmd.(ind_finite); ind_npars := 0; ind_npars_rec := 0; ind_params := [];
     ind_bodies := cmd.(ind_bodies); ind_universes := cmd.(ind_universes); ind_variance := cmd.(ind_variance) |}.
Let k' : mvp_key := (k.1, []).

Lemma copy_n4_twin_args : mvp_args_capb_mt ue D target md mt0 kc k' cmd' = true.
Proof.
  rw /mvp_args_capb_mt /mvp_args_r11_capb_mt /=. by rw (mvp_args_capb_n4_telescope _ _ _ _ _ _ _ _ hargs4).
Qed.

(** The inner arms ([copy_arg_tgt_g] at the twin). *)
Lemma copy_arg_tgt_mt_n4 (wfΣt : wf Σt.1) a p : copy_ptype_ok Σ0 kn target md (p.(decl_type)@[ui]) ->
  mvp_arg_capb_mt ue D target md mt0 kc ui a p = true ->
  closedn 0 (p.(decl_type)@[ui]) × Σt ;;; md.(ind_params) ,,, Γc |- a : p.(decl_type)@[ui].
Proof.
  exact (copy_arg_tgt_g Σ0 kn target md cps wfΣ0 hud fkn ftg onI hblk hpa hidx hcps0 ue hue k' cmd' kc mt0 hmt0
    copy_n4_twin_args wfΣt a p).
Qed.

(** Run 96 (D95-2): the lift-stripping arm over the whole classifier: the
    stripped term types at the innermost lift source by the inner arms
    (whose parameter type [tSort s0] is closed in universes, so fixed by
    the instance, swap-invariant and well formed by [copy_upc_typed]),
    then the lift chain by [copy_upc_typed]. *)
Lemma copy_arg_tgt_upg (wfΣt : wf Σt.1) a p : copy_ptype_ok Σ0 kn target md (p.(decl_type)@[ui]) ->
  mvp_upg_arg_mb ue D target md mt0 kc ui a p = true ->
  closedn 0 (p.(decl_type)@[ui]) × Σt ;;; md.(ind_params) ,,, Γc |- a : p.(decl_type)@[ui].
Proof.
  intros hp h. destruct (mvp_upg_arg_mb_inv _ _ _ _ _ _ _ _ _ h) as (s' & s0 & x & hT & hu & hc0 & hx).
  destruct (copy_upc_typed Σ0 kn target md cps ue hue (md.(ind_params) ,,, Γc) a s' s0 x hu (hp.2.1 _ hT)) as [hw0 hty].
  rw hT. split; [reflexivity|]. apply hty.
  have hp0 : copy_ptype_ok Σ0 kn target md ((vass p.(decl_name) p.(decl_sort) (tSort s0)).(decl_type)@[ui]).
  { cbn [decl_type vass]. rw (PCUICUnivSubst.closedu_subst_instance ui _ hc0).
    split; [reflexivity|split].
    - intros s e. injection e as <-. exact hw0.
    - intros na sA sS A b e. discriminate e. }
  destruct (copy_arg_tgt_mt_n4 wfΣt x _ hp0 hx) as [_ ht].
  cbn [decl_type vass] in ht. rw (PCUICUnivSubst.closedu_subst_instance ui _ hc0) in ht. exact ht.
Qed.

(** The analogue of [copy_arg_tgt_g] for the widened classifier. *)
Lemma copy_arg_tgt_n4_g (wfΣt : wf Σt.1) a p : copy_ptype_ok Σ0 kn target md (p.(decl_type)@[ui]) ->
  mvp_arg_capb_n4 ue D target md mt0 kc ui a p = true ->
  closedn 0 (p.(decl_type)@[ui]) × Σt ;;; md.(ind_params) ,,, Γc |- a : p.(decl_type)@[ui].
Proof.
  intros hp. rw /mvp_arg_capb_n4.
  destruct (mvp_arg_capb_mt ue D target md mt0 kc ui a p) eqn:h => /= h'.
  - exact (copy_arg_tgt_mt_n4 wfΣt a p hp h).
  - exact (copy_arg_tgt_upg wfΣt a p hp h').
Qed.

Lemma copy_dsubslet_n4 (wfΣt : wf Σt.1) : forall args (ps : context) prev safe (Δ : context),
  subslet Σt (md.(ind_params) ,,, Γc) prev Δ ->
  mvp_dargs_go_n4 ue D target md mt0 kc ui prev safe args ps = true ->
  subslet Σt (md.(ind_params) ,,, Γc) (List.rev args ++ prev) (List.rev (subst_instance ui ps) ++ Δ).
Proof.
  induction args as [|a args IH]; intros [|p ps] prev safe Δ hs h; cbn in h; try discriminate.
  - exact hs.
  - move/andP: h => [/andP [/andP [/andP [hass hT] _] ha] hrest].
    destruct (copy_dtype_ok Σ0 kn target md wfΣ0 fkn ftg ue hue _ _ hT) as [hcu hpt].
    have hpt' : copy_ptype_ok Σ0 kn target md ((mvp_inst_decl ui prev p).(decl_type)@[ui])
      by rw (PCUICUnivSubst.closedu_subst_instance ui _ hcu); exact hpt.
    destruct (copy_arg_tgt_n4_g wfΣt a _ hpt' ha) as [_ hta].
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

(** The analogue of [copy_subslet_tgt] for the widened argument check. *)
Lemma copy_subslet_tgt_n4 (wfΣt : wf Σt.1) : subslet Σt (md.(ind_params) ,,, Γc) (List.rev k.2) cmd.(ind_params)@[ui].
Proof.
  have hg := hargs4. rw /mvp_args_capb_n4 in hg.
  destruct (mvp_args_r11_capb_n4 ue D target md mt0 kc k cmd) eqn:h11.
  2:{ cbn [orb] in hg. destruct (andb_prop _ _ hg) as [hd _].
      have h := copy_dsubslet_n4 wfΣt _ _ [] [] [] (emptyslet _ _) hd.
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
  destruct (copy_arg_tgt_n4_g wfΣt a p (copy_ptype_ok_in Σ0 kn target md wfΣ0 fkn ftg k cmd hcm hcons p hin) ha) as [e ht].
  split; [|split].
  - destruct p as [na [bd|] ty s]; easy.
  - exact e.
  - exact ht.
Qed.

End SoundN4.
End WithOrc.
