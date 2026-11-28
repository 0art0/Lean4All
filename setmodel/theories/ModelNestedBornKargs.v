From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.SetModel Require Import SetTheory SetLogic.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import FreshNameInvariance.
From MetaRocq.PCUIC Require PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import NestedFixedPoint ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive ModelTelescope ModelRealizedEnvironment.
From MetaRocq.SetModel Require Import NestedMutualDeclarations ModelNestedGenv SupportedNestedSpec NestedMutualSyntax.
From MetaRocq.SetModel Require Import NestedMvpInfer NestedMvpIContainer NestedMvpCompile NestedMvpTarget NestedMvpNonUniform.
From MetaRocq.SetModel Require Import NestedMvpNpCapSyn NestedMvpNpCapSynIx NestedMvpShare NestedMvpShareIx NestedMvpBorn.
From MetaRocq.SetModel Require Import NestedMvpCompileIx NestedMvpIContainerIx NestedMvpOrigIxChecks NestedMvpBornTwinsIx NestedMvpBornNoInner.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelGenericBlockRealization ModelNestedFieldOkG ModelNestedNewInd ModelNestedIndexedRealization.
From MetaRocq.SetModel Require Import ModelNestedTau ModelNestedTauCopy ModelNestedTauGenv ModelNestedTauCorr NestedMvpXOracle ModelNestedTauNp.
From MetaRocq.SetModel Require Import ModelNestedBornBlock.
From MetaRocq.SetModel Require Import ModelNestedBornNp ModelNestedBornKbx ModelNestedBornKbxNp ModelNestedBornKbxTau ModelNestedKKBornFoldIx NestedMvpNormGenUpA NestedMvpBornBeta2 NestedMvpBornInstIx NestedMvpBornChecks NestedMvpBornIxK NestedMvpNormGen.
From MetaRocq.SetModel Require Import ModelNestedEnvCons NestedMvpNorm NestedMvpNormPass ModelNestedNormBlock NestedMvpNormPassOn NestedMvpZeta NestedMvpZetaTyping ModelNestedZetaBlock ModelNestedEnv.
From MetaRocq.SetModel Require Import ModelNestedBornOrc ModelNestedBornCaps ModelNestedBornArgs ModelNestedBetaInst ModelNestedBornCert.
From MetaRocq.SetModel Require Import NestedMvpArgSOpenZ14 NestedMvpArgSOpenD15 ModelNestedBornWf.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
From MetaRocq.PCUIC Require PCUICWeakeningEnvTyp.

(** * Run 144 (T4, first layer): the dependent-argument safety test of the
    gate (the widened arm of [mvp_dsafe_cvb]) is semantically sound: an
    argument accepted by it is universe closed and free of the target name
    ([tau_dsafe]), as required by [tau_dargs].  See design/R144-kargs.md. *)

(** Generic dependent-argument walk: an arm [arm] per argument, a
    safety test [sf] for the arguments later ones may depend on. *)
Fixpoint born_dgo (arm sf : Instance.t -> term -> context_decl -> bool) (ui : Instance.t)
  (prev : list term) (safe : list bool) (args : list term) (ps : context) : bool :=
  match args, ps with
  | [], [] => true
  | a :: args, p :: ps =>
    if is_assumption p then
    if mvp_ddeps_okb safe (subst_instance ui p.(decl_type)) then
    if arm ui a (mvp_inst_decl ui prev p) then
      born_dgo arm sf ui (a :: prev) (sf ui a (mvp_inst_decl ui prev p) :: safe) args ps
    else false else false else false
  | _, _ => false
  end.

Module ModelNestedBornKargs (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornWf.ModelNestedBornWf Z C.
Import FX.BX.BF.KE.KM.E. Import FX.BX.BF.KE.KM.E.TauCorr.

Section DSafe.
Context {orc : NestedMvpInfer.mvp_orc} {cf : checker_flags}.
#[local] Instance born_kargs_pst : PositivityStable := PCUICWeakeningEnvTyp.comparison_positivity_stable.

Lemma tau_dsafe_of_cvb
  (univs : ContextSet.t) (retro : Retroknowledge.t) (rest : global_declarations) (tg : kername)
  (md : mutual_inductive_body) (g0 : genv)
  {hup : NestedMvpInfer.mvp_up_sound univs.2}
  (wfr : wf (mk_global_env univs rest retro))
  (modeled0 : realized_env_model (mk_global_env univs rest retro) g0)
  (ftg : fresh_global tg rest)
  ue (hue : NestedMvpInfer.mvp_ue_ok ue (global_levels univs)) (k : NestedMvpCompile.mvp_key) a p :
  NestedMvpTarget.mvp_dsafe_argb ue rest k.1.2 a p = false ->
  mvp_dsafe_cvb ue rest k.1.2 a p = true ->
  closedu 0 a = true /\ tau_free tg 0 a = true.
Proof.
  intros h0 h.
  have hue' : NestedMvpInfer.mvp_ue_ok ue (global_ext_levels (mk_global_env univs rest retro, md.(ind_universes))).
  { destruct ue as [L|]; [|exact I]. intros l hl. apply LevelSet.union_spec. right. exact (hue l hl). }
  destruct (mvp_dsafe_cvb_typed (mk_global_env univs rest retro) md (hup := hup) wfr ue hue' k a p h0 h)
    as [hcu [_ [_ [s [_ ht]]]]].
  split; [exact hcu|].
  exact (FX.BX.BF.KE.KM.E.TauSource.tau_free_of_typing_mt univs retro rest tg g0 wfr modeled0 ftg _ _ _ ht).
Qed.

(** The widened dependent check [mvp_dargs_go_n15] is sound for
    [tau_dargs], given the soundness of its per-argument arm
    ([mvp_arg_capb_n14], the open step of design/R144-kargs.md) and of
    its safety test ([mvp_dsafe_cvb], see [tau_dsafe_of_cvb]). *)
Lemma tau_dargs_of_dgo
  (Σt : global_env) (φ : universes_decl) ue (tg : kername)
  (mt : mutual_inductive_body) (caps : list nested_binder) ui arm sf
  (harg : forall a p, p.(decl_body) = None -> arm ui a p = true ->
     TauSource.tau_arg_g Σt tg mt φ #|caps| (map nb_type caps) ue ui a p)
  (hsafe : forall a p, sf ui a p = true -> TauSource.tau_dsafe tg a) :
  forall args ps prev safe,
  (forall j, j < #|prev| -> nth j safe false = true -> TauSource.tau_dsafe tg (nth j prev (tRel 0))) -> #|safe| = #|prev| ->
  born_dgo arm sf ui prev safe args ps = true ->
  TauSource.tau_dargs Σt tg mt φ #|caps| (map nb_type caps) ue ui prev args ps.
Proof.
  induction args as [|a args IH]; intros [|p ps] prev safe hs hl h; cbn in h; try discriminate;
    [constructor|].
  destruct (is_assumption p) eqn:hass; [|discriminate].
  destruct (mvp_ddeps_okb safe (subst_instance ui p.(decl_type))) eqn:hdeps; [|discriminate].
  destruct (arm ui a _) eqn:ha; [|discriminate].
  have hpb : p.(decl_body) = None by move: hass; rewrite /is_assumption; destruct (decl_body p).
  constructor.
  - exact hpb.
  - apply harg; [|exact ha]. rewrite /mvp_inst_decl; cbn. destruct p as [na [b|] ty]; cbn in hpb |- *; congruence.
  - intros j hj hocc. apply hs; [exact hj|].
    move: hdeps. rewrite /mvp_ddeps_okb => /forallb_forall hd.
    have := hd j. rewrite in_seq hl. move=> /(_ (conj (Nat.le_0_l _) hj)). rewrite hocc orb_false_r. exact.
  - refine (IH ps (a :: prev) _ _ _ h); [|cbn; congruence].
    intros [|j] hj; cbn.
    + exact (hsafe _ _).
    + intros hs'. apply hs; [cbn in hj; lia|exact hs'].
Qed.

Lemma born_dgo_n15 {ft : NestedMvpCompile.mvp_ftab} {hxf : NestedMvpIContainer.mvp_hxf}
  ue (D : global_declarations) (kn tg : kername) (md mt : mutual_inductive_body) (caps : list nested_binder) ui :
  forall args ps prev safe,
  mvp_dargs_go_n15 ue D kn tg md mt caps ui prev safe args ps = true ->
  born_dgo (mvp_arg_capb_n14 ue D kn tg md mt caps) (mvp_dsafe_cvb ue D) ui prev safe args ps = true.
Proof.
  induction args as [|a args IH]; intros [|p ps] prev safe h; cbn in h |- *; try discriminate; [reflexivity|].
  destruct (is_assumption p); [|discriminate].
  destruct (mvp_dtype_cvb _ _ _); [|discriminate].
  destruct (mvp_ddeps_okb _ _); [|discriminate].
  destruct (mvp_arg_capb_n14 _ _ _ _ _ _ _ _ _ _); [|discriminate].
  exact (IH _ _ _ h).
Qed.

(** The widened dependent check [mvp_dargs_go_n15] is sound for
    [tau_dargs], given the soundness of its per-argument arm
    ([mvp_arg_capb_n14], the open step of design/R144-kargs.md) and of
    its safety test ([mvp_dsafe_cvb], see [tau_dsafe_of_cvb]). *)
Lemma tau_dargs_of_go_n15 {ft : NestedMvpCompile.mvp_ftab}
  {hxf : NestedMvpIContainer.mvp_hxf}
  (Σt : global_env) (φ : universes_decl) ue (D : global_declarations) (kn tg : kername)
  (md mt : mutual_inductive_body) (caps : list nested_binder) ui
  (harg : forall a p, mvp_arg_capb_n14 ue D kn tg md mt caps ui a p = true ->
     TauSource.tau_arg_g Σt tg mt φ #|caps| (map nb_type caps) ue ui a p)
  (hsafe : forall a p, mvp_dsafe_cvb ue D ui a p = true -> TauSource.tau_dsafe tg a) :
  forall args ps prev safe,
  (forall j, j < #|prev| -> nth j safe false = true -> TauSource.tau_dsafe tg (nth j prev (tRel 0))) -> #|safe| = #|prev| ->
  mvp_dargs_go_n15 ue D kn tg md mt caps ui prev safe args ps = true ->
  TauSource.tau_dargs Σt tg mt φ #|caps| (map nb_type caps) ue ui prev args ps.
Proof.
  intros args ps prev safe hs hl h.
  exact (tau_dargs_of_dgo Σt φ ue tg mt caps ui _ _ (fun a p _ => harg a p) hsafe args ps prev safe hs hl
    (born_dgo_n15 ue D kn tg md mt caps ui args ps prev safe h)).
Qed.

(** The whole widened safety test is sound. *)
Lemma tau_dsafe_of_dsafe_cvb
  (univs : ContextSet.t) (retro : Retroknowledge.t) (rest : global_declarations) (tg : kername)
  (md : mutual_inductive_body) (g0 : genv)
  {hup : NestedMvpInfer.mvp_up_sound univs.2}
  (wfr : wf (mk_global_env univs rest retro))
  (modeled0 : realized_env_model (mk_global_env univs rest retro) g0)
  (ftg : fresh_global tg rest)
  ue (hue : NestedMvpInfer.mvp_ue_ok ue (global_levels univs)) ui a p :
  mvp_dsafe_cvb ue rest ui a p = true -> TauSource.tau_dsafe tg a.
Proof.
  destruct (NestedMvpTarget.mvp_dsafe_argb ue rest ui a p) eqn:h0.
  - intros _. exact (TauSource.tau_dsafe_of_argb univs retro rest tg g0 (hup := hup) wfr modeled0 ftg
      md.(ind_universes) ue hue ui a p h0).
  - exact (tau_dsafe_of_cvb univs retro rest tg md g0 (hup := hup) wfr modeled0 ftg ue hue ((tg, ui), []) a p h0).
Qed.
End DSafe.

End ModelNestedBornKargs.
