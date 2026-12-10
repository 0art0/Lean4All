(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia MetaRocq.SetModel.Core.SetTheory.
Require MetaRocq.SetModel.Core.SetLogic MetaRocq.Utils.utils MetaRocq.Common.config MetaRocq.PCUIC.PCUICAst.
Require MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping.
Require MetaRocq.PCUIC.Conversion.PCUICUnivSubstitutionConv MetaRocq.PCUIC.Syntax.PCUICLiftSubst.
Require MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.PCUICInductiveRenaming.
Require MetaRocq.SetModel.Mutual.FreshNameInvariance MetaRocq.SetModel.Nested.NestedFixedPoint.
Require MetaRocq.SetModel.Core.ModelSets MetaRocq.SetModel.Core.ModelPCUICLemmas MetaRocq.SetModel.Core.ModelInterp.
Require MetaRocq.SetModel.Core.ModelSound MetaRocq.SetModel.Mutual.ModelGlobal MetaRocq.SetModel.Core.ModelInductive.
Require MetaRocq.SetModel.Core.ModelTelescope MetaRocq.SetModel.Nested.ModelRealizedEnvironment.
Require MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.ModelNestedGenv.
Require MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMutualSyntax.
Require MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer.
Require MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpTarget.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpNonUniform MetaRocq.SetModel.Nested.Pipeline.NestedMvpNpCapSyn.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpNpCapSynIx MetaRocq.SetModel.Nested.NestedMvpShare.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpCompileIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpIContainerIx.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpOrigIxChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornNoInner.
Require MetaRocq.SetModel.Nested.ModelNestedBlockRealization.
Require MetaRocq.SetModel.Nested.ModelGenericBlockRealization MetaRocq.SetModel.Nested.Pipeline.ModelNestedTauNewIndG.
Require MetaRocq.SetModel.Nested.ModelNestedNewInd MetaRocq.SetModel.Nested.ModelNestedIndexedRealization.
Require MetaRocq.SetModel.Nested.ModelNestedTau MetaRocq.SetModel.Nested.ModelNestedTauCopy.
Require MetaRocq.SetModel.Nested.ModelNestedTauGenv MetaRocq.SetModel.Nested.ModelNestedTauCorr.
Require MetaRocq.SetModel.Nested.NestedMvpXOracle MetaRocq.SetModel.Nested.Pipeline.ModelNestedTauNp.
Require MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornBlock MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornNp.
Require MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKbxNp MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKbxTau.
Require MetaRocq.SetModel.Nested.Pipeline.ModelNestedKKBornFoldIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBeta2.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxK.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpNormGen MetaRocq.SetModel.Nested.ModelNestedEnvCons.
Require MetaRocq.SetModel.Nested.NestedMvpNorm MetaRocq.SetModel.Nested.NestedMvpNormPass.
Require MetaRocq.SetModel.Nested.ModelNestedNormBlock MetaRocq.SetModel.Nested.NestedMvpNormPassOn.
Require MetaRocq.SetModel.Nested.NestedMvpZeta MetaRocq.SetModel.Nested.NestedMvpZetaTyping.
Require MetaRocq.SetModel.Nested.ModelNestedZetaBlock MetaRocq.SetModel.Nested.ModelNestedEnv.
Require MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornOrc.

Module ModelNestedBornCaps.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia.
Import MetaRocq.SetModel.Core.SetTheory MetaRocq.SetModel.Core.SetLogic.
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.Conversion.PCUICUnivSubstitutionConv MetaRocq.PCUIC.Syntax.PCUICLiftSubst.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.PCUICInductiveRenaming.
Import MetaRocq.SetModel.Mutual.FreshNameInvariance.
Import MetaRocq.SetModel.Nested.NestedFixedPoint MetaRocq.SetModel.Core.ModelSets MetaRocq.SetModel.Core.ModelPCUICLemmas MetaRocq.SetModel.Core.ModelInterp.
Import MetaRocq.SetModel.Core.ModelSound MetaRocq.SetModel.Mutual.ModelGlobal MetaRocq.SetModel.Core.ModelInductive MetaRocq.SetModel.Core.ModelTelescope MetaRocq.SetModel.Nested.ModelRealizedEnvironment.
Import MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.ModelNestedGenv MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMutualSyntax.
Import MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.Pipeline.NestedMvpNonUniform.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpNpCapSyn MetaRocq.SetModel.Nested.Pipeline.NestedMvpNpCapSynIx MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpCompileIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpIContainerIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpOrigIxChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornNoInner.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx.NestedMvpBornTwinsIx.
Import MetaRocq.SetModel.Nested.ModelNestedBlockRealization MetaRocq.SetModel.Nested.ModelGenericBlockRealization MetaRocq.SetModel.Nested.Pipeline.ModelNestedTauNewIndG MetaRocq.SetModel.Nested.ModelNestedNewInd MetaRocq.SetModel.Nested.ModelNestedIndexedRealization.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedTauNewIndG.ModelNestedFieldOkG.
Import MetaRocq.SetModel.Nested.ModelNestedTau MetaRocq.SetModel.Nested.ModelNestedTauCopy MetaRocq.SetModel.Nested.ModelNestedTauGenv MetaRocq.SetModel.Nested.ModelNestedTauCorr MetaRocq.SetModel.Nested.NestedMvpXOracle MetaRocq.SetModel.Nested.Pipeline.ModelNestedTauNp.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornBlock.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornNp MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKbxNp MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKbxTau MetaRocq.SetModel.Nested.Pipeline.ModelNestedKKBornFoldIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBeta2 MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornBlock MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxK MetaRocq.SetModel.Nested.Pipeline.NestedMvpNormGen.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKbxNp.ModelNestedBornKbx MetaRocq.SetModel.Nested.Pipeline.ModelNestedKKBornFoldIx.NestedMvpNormGenUpA MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornBlock.NestedMvpBornInstIx.
Import MetaRocq.SetModel.Nested.ModelNestedEnvCons MetaRocq.SetModel.Nested.NestedMvpNorm MetaRocq.SetModel.Nested.NestedMvpNormPass MetaRocq.SetModel.Nested.ModelNestedNormBlock MetaRocq.SetModel.Nested.NestedMvpNormPassOn MetaRocq.SetModel.Nested.NestedMvpZeta MetaRocq.SetModel.Nested.NestedMvpZetaTyping MetaRocq.SetModel.Nested.ModelNestedZetaBlock MetaRocq.SetModel.Nested.ModelNestedEnv.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornOrc.

(** * Run 143: the capture counts of the born target block

    [born_caps_fn] reads the capture count of a copy body off the key table
    (the born analogue of [mvp_caps_fn]); at that function the decidable
    check [born_kcapsb] of [ModelNestedBornOrc.v] holds for every table.

    Additive.  No axiom, no admitted statement. *)
Set Default Goal Selector "!".
Module ModelNestedBornCaps (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornOrc.ModelNestedBornOrc Z C.
Import FX FX.BX FX.BX.BF FX.BX.BF.KE FX.BX.BF.KE.KM FX.BX.BF.KE.KM.E.

Definition born_caps_fn {hxf : NestedMvpIContainer.mvp_hxf} (rest : global_declarations) (md : mutual_inductive_body)
  (gs : nat) (T : mvp_btab) (j : nat) : nat :=
  if j <? #|md.(ind_bodies)| then gs
  else mvp_caps_in (mvp_width rest) (fun k => #|mvp_bcaps T k|) (mvp_bkeys T) (j - #|md.(ind_bodies)|).

Lemma born_caps_fn_original {hxf : NestedMvpIContainer.mvp_hxf} rest md gs T j :
  j < #|md.(ind_bodies)| -> born_caps_fn rest md gs T j = gs.
Proof. intros h. by rw /born_caps_fn (proj2 (Nat.ltb_lt _ _) h). Qed.

Lemma born_caps_fn_copies {hxf : NestedMvpIContainer.mvp_hxf} rest md gs T :
  forallb (fun k => match mvp_container rest k with
    | Some cmd => forallb (fun j => born_caps_fn rest md gs T j =? #|mvp_bcaps T k|) (BornDen.mvp_bcopy_idx rest md T k cmd)
    | None => true end) (mvp_bkeys T) = true.
Proof.
  apply forallb_forall => k hk. destruct (mvp_container rest k) as [cmd|] eqn:hc; [|reflexivity].
  apply forallb_forall => j. rw /BornDen.mvp_bcopy_idx in_map_iff => -[b [<- /in_seq hb]].
  apply Nat.eqb_eq. rw /born_caps_fn.
  have -> : (#|md.(ind_bodies)| + (mvp_base_in rest (mvp_bkeys T) k + b) <? #|md.(ind_bodies)|) = false by apply Nat.ltb_ge; lia.
  replace (_ + _ - _) with (mvp_base_in rest (mvp_bkeys T) k + b) by lia.
  apply mvp_caps_in_base; [exact hk|]. rw mvp_width_container hc. lia.
Qed.

(** [born_kcapsb] ([hk_caps] of [born_kbx_tau_orc]) at [born_caps_fn]. *)
Lemma born_kcapsb_fn {hxf : NestedMvpIContainer.mvp_hxf} rest X gs T :
  born_kcapsb rest X (born_caps_fn rest (mvp_np_md X) gs T) T = true.
Proof. exact (born_caps_fn_copies rest (mvp_np_md X) gs T). Qed.
End ModelNestedBornCaps.
End ModelNestedBornCaps.

(* ---- run 212: host file ModelNestedBornKargs.v ---- *)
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
From MetaRocq.SetModel Require Import NestedMvpCompileIx NestedMvpIContainerIx NestedMvpOrigIxChecks NestedMvpShareIx NestedMvpBornNoInner.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx.NestedMvpBornTwinsIx.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelGenericBlockRealization ModelNestedTauNewIndG ModelNestedNewInd ModelNestedIndexedRealization.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedTauNewIndG.ModelNestedFieldOkG.
From MetaRocq.SetModel Require Import ModelNestedTau ModelNestedTauCopy ModelNestedTauGenv ModelNestedTauCorr NestedMvpXOracle ModelNestedTauNp.
From MetaRocq.SetModel Require Import ModelNestedBornBlock.
From MetaRocq.SetModel Require Import ModelNestedBornNp ModelNestedBornKbxNp ModelNestedBornKbxTau ModelNestedKKBornFoldIx NestedMvpBornBeta2 ModelNestedBornBlock NestedMvpBornChecks NestedMvpBornIxK NestedMvpNormGen.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKbxNp.ModelNestedBornKbx MetaRocq.SetModel.Nested.Pipeline.ModelNestedKKBornFoldIx.NestedMvpNormGenUpA MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornBlock.NestedMvpBornInstIx.
From MetaRocq.SetModel Require Import ModelNestedEnvCons NestedMvpNorm NestedMvpNormPass ModelNestedNormBlock NestedMvpNormPassOn NestedMvpZeta NestedMvpZetaTyping ModelNestedZetaBlock ModelNestedEnv.
From MetaRocq.SetModel Require Import ModelNestedBornOrc ModelNestedBetaInst.
Import ModelNestedBornKargs.ModelNestedBornCaps.
From MetaRocq.SetModel Require Import NestedMvpArgSOpenZ14 NestedMvpArgSOpenD15.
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
Include ModelNestedBornCaps.ModelNestedBornCaps Z C.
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
  have hpb : p.(decl_body) = None by move: hass; rw /is_assumption; destruct (decl_body p).
  constructor.
  - exact hpb.
  - apply harg; [|exact ha]. rw /mvp_inst_decl; cbn. destruct p as [na [b|] ty]; cbn in hpb |- *; congruence.
  - intros j hj hocc. apply hs; [exact hj|].
    move: hdeps. rw /mvp_ddeps_okb => /forallb_forall hd.
    have := hd j. rw in_seq hl. move=> /(_ (conj (Nat.le_0_l _) hj)). rw hocc orb_false_r. exact.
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
