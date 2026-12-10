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
From MetaRocq.SetModel Require Import NestedMvpNormPass.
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
From MetaRocq.SetModel Require Import ModelNestedBornOrc ModelNestedBornKargs ModelNestedBetaInst.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKargs.ModelNestedBornCaps.
From MetaRocq.SetModel Require Import NestedMvpArgSOpenZ14 NestedMvpArgSOpenD15.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
From MetaRocq.PCUIC Require PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import ModelRecursive.
From MetaRocq.SafeChecker Require Import PCUICStructuralGuardCorrect.
From MetaRocq.SetModel Require Import ModelNestedBornAr ModelNestedBornCorrR ModelNestedBornKargs NestedMvpBornBodiesIx NestedMvpSrcArity ModelNestedBornBlock.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesIx.NestedMvpBornArIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpSrcArity.NestedMvpCopyArity MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornBlock.NestedMvpBornInstIx.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornCorrR.ModelNestedBornPk.

(** * Run 145 (R144-kargs section 7, T1): the arities-typed argument arm
    [born_aopen_arg] as the extra key-argument predicate of [BornPk].

    [born_pk_ar] reads the typing at the monomorphic universe declaration
    (the born target is monomorphic), so that it does not depend on the
    [φ] of the key facts; [born_pk_ar_ok] is its membership property
    ([born_pk_ok]), by [born_aopen_cap_mem]. *)

Module ModelNestedBornPkAr (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornAr.ModelNestedBornAr Z C.
Import FX.BX.BF.KE.KM.E.
Import TauGenv.

Definition born_pk_ar {cf : checker_flags} univs retro rest tg mt m capTs (ui : Instance.t) (a : term) (p : context_decl) : Prop :=
  p.(decl_body) = None /\ born_aopen_arg univs retro rest tg mt m capTs Monomorphic_ctx ui a p.

Lemma born_pk_ar_nb {cf : checker_flags} univs retro rest tg mt m capTs :
  BornPk.born_pk_nb (born_pk_ar univs retro rest tg mt m capTs).
Proof. intros ui a p h. exact (proj1 h). Qed.

Lemma born_valid_mono {cf : checker_flags} (Σ : global_env) φ v :
  satisfies v (global_ext_constraints (Σ, φ)) -> satisfies v (global_ext_constraints (Σ, Monomorphic_ctx)).
Proof.
  intros h. apply satisfies_union in h as [_ h]. apply satisfies_union. split; [|exact h].
  intros c hc. cbn in hc. exfalso. now apply UnivConstraintSet.empty_spec in hc.
Qed.

Lemma born_pk_ar_ok {cf : checker_flags} univs retro rest g0 tg mt caps φ
  (wfr : wf (mk_global_env univs rest retro)) (ftg : fresh_global tg rest)
  (modeled0 : realized_env_model (mk_global_env univs rest retro) g0)
  (modeled : realized_env_model (mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro) (block_step g0 tg mt))
  (hud : on_udecl univs mt.(ind_universes))
  (hoi : on_inductive (lift_typing typing) (mk_global_env univs rest retro, mt.(ind_universes)) tg mt)
  (hsup : supported_decl tg (arities_decl mt))
  (hg : genv_ok g0) (shape : iblock_shape mt xpredT)
  (mono : mt.(ind_universes) = Monomorphic_ctx)
  (pclosed : tclosed (fun c => negb (c == tg)) 0 (ptel mt) = true)
  (nopi : tau_nopib tg mt xpredT = true)
  (hnp : forall j b, nth_error mt.(ind_bodies) j = Some b -> Sort.is_propositional b.(ind_sort) = false)
  v (valid : satisfies v (global_ext_constraints (mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro, φ)))
  Bs (Bsl : #|Bs| = mt.(ind_npars))
  (fit : pars_fit (block_step g0 tg mt) mt (subst_instance_valuation [] v) Bs)
  capTs (capfree : forallb (TauCorr.tau_free tg 0) capTs) :
  BornPk.born_pk_ok (block_step g0 tg mt) tg mt caps v [] Bs #|capTs| capTs
    (born_pk_ar univs retro rest tg mt #|capTs| capTs).
Proof.
  have instt : consistent_instance_ext (mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro, Monomorphic_ctx)
    mt.(ind_universes) [] by rw mono.
  intros cs csl csfit ui a p γ [_ h].
  exact (born_aopen_cap_mem univs retro rest g0 tg mt caps Monomorphic_ctx wfr ftg modeled0 modeled hud hoi hsup hg
    shape mono pclosed nopi hnp instt v (born_valid_mono _ φ v valid) #|capTs| capTs Bs cs eq_refl csl Bsl fit
    capfree csfit ui a p γ h).
Qed.

(** ** The decidable arm (R144-kargs section 6, step (b))

    Per argument: the n15 type check, the n14 open arm, and the side
    checks of [born_aopen_arg] at [Γ1 := nested_binders_context caps]. *)
Definition born_sideb (tg : kername) (mt : mutual_inductive_body) (caps : list nested_binder)
  (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  let Γ1 := nested_binders_context caps in
  closedu 0 (subst_instance ui p.(decl_type)) && TauCorr.tau_free tg 0 (subst_instance ui p.(decl_type)) &&
  forallb (fun d => is_assumption d && closedu 0 d.(decl_type)) (Γ1 ++ mt.(ind_params)) &&
  closedu 0 a && wfm2 (born_tgi tg) (fun c => negb (c == tg)) #|mt.(ind_params) ,,, Γ1| a &&
  wfm (fun c => negb (c == tg)) #|mt.(ind_params) ,,, Γ1| (subst_instance ui p.(decl_type)) &&
  tclosed (fun c => negb (c == tg)) 0 (List.rev (mt.(ind_params) ,,, Γ1)).

Definition born_armb {orc : NestedMvpInfer.mvp_orc} {hxf : NestedMvpIContainer.mvp_hxf} {ft : mvp_ftab} {cf : checker_flags}
  ue D kn tg md mt caps ui a (p : context_decl) : bool :=
  mvp_dtype_cvb ue D p.(decl_type) && mvp_arg_capb_n14 ue D kn tg md mt caps ui a p && born_sideb tg mt caps ui a p.

(** The key check of the arm: the capture telescope and the dependent walk. *)
Definition born_kargs_arb {orc : NestedMvpInfer.mvp_orc} {hxf : NestedMvpIContainer.mvp_hxf} {ft : mvp_ftab} {cf : checker_flags}
  ue D kn tg md mt caps (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  mvp_cap_tel_wb ue D mvp_wx caps &&
  born_dgo (born_armb ue D kn tg md mt caps) (mvp_dsafe_cvb ue D) k.1.2 [] [] k.2 (List.rev cmd.(ind_params)).

Lemma born_caps_ctx_length caps : #|nested_binders_context caps| = #|caps|.
Proof. by rw /nested_binders_context List.length_rev length_map. Qed.

Lemma born_caps_ctx_nth caps i d : nth_error (nested_binders_context caps) i = Some d ->
  nth_error (List.rev (map nb_type caps)) i = Some d.(decl_type).
Proof.
  rw /nested_binders_context -!map_rev nth_error_map nth_error_map.
  destruct (nth_error (List.rev caps) i) => //= [[<-]]. reflexivity.
Qed.

Lemma born_mt0_r_of_arities mt mt0 : arities_decl mt0 = arities_decl mt -> mvp_mt0_r mt mt0.
Proof.
  intros e i b h. have := f_equal (fun m => nth_error m.(ind_bodies) i) e. cbn.
  rw !nth_error_map h /=. destruct (nth_error mt.(ind_bodies) i) as [b'|] => //= e'.
  exists b'. split; [reflexivity|congruence].
Qed.

#[local] Existing Instance structural_guard_checker_correct.

(** The arm gives [born_pk_ar] at the born block [mt], by the open-argument
    typing of NestedMvpArgSOpenZ14 ([copy_arg_tgt_n14_g]) at the
    old-originals block [mvp_bix_mt_old], whose arities environment is the
    one of [mt] ([mvp_bshare_ix_arities_env]). *)
Lemma born_pk_ar_of_armb {orc : NestedMvpInfer.mvp_orc} {hxf : NestedMvpIContainer.mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2}
  {cf : checker_flags} {hpxs : NestedMvpIContainer.mvp_px_sound hxf}
  sb univs retro rest kn tg md {hup : NestedMvpInfer.mvp_up_sound univs.2}
  (wfΣ0 : wf (mk_global_env univs rest retro)) (hud : on_udecl univs md.(ind_universes))
  (fkn : fresh_global kn rest) (ftg : fresh_global tg rest)
  (onI : on_inductive (pc := mvp_triv_pc) (lift_typing typing) (mk_global_env univs rest retro, md.(ind_universes)) kn md)
  (hblk : NestedMvpTarget.mvp_block_okb md) (hpa : forallb is_assumption md.(ind_params))
  (hidx : NestedMvpCtorTyping.mvp_indexed_asmb orc hxf md)
  (hcps0 : md.(ind_bodies) = [] -> (mvp_bshare_bixk_n3_ix sb rest kn tg md).(bsh_cps) = [])
  (mono : md.(ind_universes) = Monomorphic_ctx)
  ue (hue : NestedMvpInfer.mvp_ue_ok ue (global_ext_levels (mk_global_env univs rest retro, md.(ind_universes))))
  caps (htel : mvp_cap_tel_wb ue rest mvp_wx caps = true)
  (wfΣt : wf (arities_env (mk_global_env univs rest retro, md.(ind_universes)) tg (mvp_bix_mt_old sb rest kn tg md)).1)
  (k : mvp_key) a p :
  let mt := (mvp_bshare_bixk_n3_ix sb rest kn tg md).(bsh_mt) in
  p.(decl_body) = None -> born_armb ue rest kn tg md mt caps k.1.2 a p = true ->
  born_pk_ar univs retro rest tg mt #|caps| (map nb_type caps) k.1.2 a p.
Proof.
  intros mt hb. rw /born_armb => /andP [/andP [hT ha] hs].
  set cmd' := {| ind_finite := Finite; ind_npars := 0; ind_npars_rec := 0; ind_params := []; ind_bodies := [];
    ind_universes := Monomorphic_ctx; ind_variance := None |}.
  have htw : mvp_args_capb_n14 ue rest kn tg md mt caps (k.1, []) cmd' = true.
  { rw /mvp_args_capb_n14 /mvp_args_r11_capb_n14 /=. by rw htel. }
  destruct (@copy_dtype_cv_ok _ _ _ _ _ PCUICWeakeningEnvTyp.comparison_positivity_stable structural_guard_checker_correct (mk_global_env univs rest retro) kn tg md _ wfΣ0 fkn ftg ue hue _ hT) as [hcu hpt].
  have hpt' : NestedMvpCtorTyping.copy_ptype_ok (mk_global_env univs rest retro) kn tg md (p.(decl_type)@[k.1.2])
    by rw (PCUICUnivSubst.closedu_subst_instance _ _ hcu).
  have hmr : mvp_mt0_r (mvp_bix_mt_old sb rest kn tg md) mt := born_mt0_r_of_arities _ _ (mvp_bshare_ix_arities sb rest kn tg md).
  destruct (@copy_arg_tgt_n14_g _ _ _ _ _ mvp_triv_pst structural_guard_checker_correct (mk_global_env univs rest retro) kn tg md _ _ _ (wf_production_transfer mvp_triv_accepts _ wfΣ0) hud fkn ftg onI
    hblk hpa hidx hcps0 ue hue (k.1, []) cmd' caps mt hmr htw (wf_production_transfer mvp_triv_accepts _ wfΣt) a p hpt' ha) as [_ hta].
  move: hs. rw /born_sideb => /andP [/andP [/andP [/andP [/andP [/andP [h1 h2] h3] h4] h5] h6] h7].
  split; [exact hb|]. exists (nested_binders_context caps).
  split; [|split; [exact h4|split; [exact h5|split; [exact h6|split; [exact h7|]]]]].
  - split; [exact h1|]. split; [exact h2|]. split; [exact (born_caps_ctx_length caps)|].
    split; [exact (born_caps_ctx_nth caps)|].
    apply Forall_forall => d hd. move/forallb_forall: h3 => /(_ d hd) /andP [ha' hc].
    split; [|exact hc]. move: ha'. rw /is_assumption. by destruct (decl_body d).
  - constructor. rw -(mvp_bshare_ix_arities_env sb rest kn tg md) mono in hta.
    rw (bix_mt_params sb rest kn tg md) (TauSource.tau_params_context_mt md hpa). exact hta.
Qed.

(** The generic walk [born_dgo] gives the predicate form [tau_dargsf] of
    any arm predicate. *)
Lemma born_dargsf_of_dgo (tg : kername) (Pa : Instance.t -> term -> context_decl -> Prop) ui arm sf
  (harg : forall a p, p.(decl_body) = None -> arm ui a p = true -> Pa ui a p)
  (hsafe : forall a p, sf ui a p = true -> TauSource.tau_dsafe tg a) :
  forall args ps prev safe,
  (forall j, j < #|prev| -> nth j safe false = true -> TauSource.tau_dsafe tg (nth j prev (tRel 0))) -> #|safe| = #|prev| ->
  born_dgo arm sf ui prev safe args ps = true -> TauSource.tau_dargsf tg Pa ui prev args ps.
Proof.
  induction args as [|a args IH]; intros [|p ps] prev safe hs hl h; cbn in h |- *; try discriminate; [exact I|].
  destruct (is_assumption p) eqn:hass; [|discriminate].
  destruct (mvp_ddeps_okb safe (subst_instance ui p.(decl_type))) eqn:hdeps; [|discriminate].
  destruct (arm ui a _) eqn:ha; [|discriminate].
  have hpb : p.(decl_body) = None by move: hass; rw /is_assumption; destruct (decl_body p).
  split; [exact hpb|]. split.
  { apply harg; [|exact ha]. rw /mvp_inst_decl; cbn. destruct p as [na [b|] ty]; cbn in hpb |- *; congruence. }
  split.
  - intros j hj hocc. apply hs; [exact hj|].
    move: hdeps. rw /mvp_ddeps_okb => /forallb_forall hd.
    have := hd j. rw in_seq hl. move=> /(_ (conj (Nat.le_0_l _) hj)). rw hocc orb_false_r. exact.
  - refine (IH ps (a :: prev) _ _ _ h); [|cbn; congruence].
    intros [|j] hj; cbn.
    + exact (hsafe _ _).
    + intros hs'. apply hs; [cbn in hj; lia|exact hs'].
Qed.

(** The key check [born_kargs_arb] gives the key facts [born_kargs] with
    the arm predicate [born_pk_ar]. *)
Lemma born_kargs_of_arb {orc : NestedMvpInfer.mvp_orc} {hxf : NestedMvpIContainer.mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2}
  {cf : checker_flags} {hpxs : NestedMvpIContainer.mvp_px_sound hxf}
  sb univs retro rest kn tg md {hup : NestedMvpInfer.mvp_up_sound univs.2}
  (wfΣ0 : wf (mk_global_env univs rest retro)) (hud : on_udecl univs md.(ind_universes))
  (fkn : fresh_global kn rest) (ftg : fresh_global tg rest)
  (onI : on_inductive (pc := mvp_triv_pc) (lift_typing typing) (mk_global_env univs rest retro, md.(ind_universes)) kn md)
  (hblk : NestedMvpTarget.mvp_block_okb md) (hpa : forallb is_assumption md.(ind_params))
  (hidx : NestedMvpCtorTyping.mvp_indexed_asmb orc hxf md)
  (hcps0 : md.(ind_bodies) = [] -> (mvp_bshare_bixk_n3_ix sb rest kn tg md).(bsh_cps) = [])
  (mono : md.(ind_universes) = Monomorphic_ctx)
  ue (hue : NestedMvpInfer.mvp_ue_ok ue (global_ext_levels (mk_global_env univs rest retro, md.(ind_universes))))
  (hue0 : NestedMvpInfer.mvp_ue_ok ue (global_levels univs))
  (wfΣt : wf (arities_env (mk_global_env univs rest retro, md.(ind_universes)) tg (mvp_bix_mt_old sb rest kn tg md)).1)
  g0 (modeled0 : realized_env_model (mk_global_env univs rest retro) g0)
  Σt φ caps (k : mvp_key) (cmd : mutual_inductive_body) :
  let mt := (mvp_bshare_bixk_n3_ix sb rest kn tg md).(bsh_mt) in
  born_kargs_arb ue rest kn tg md mt caps k cmd = true ->
  BornPk.born_kargs Σt tg mt φ #|caps| (map nb_type caps) ue
    (born_pk_ar univs retro rest tg mt #|caps| (map nb_type caps)) k.1.2 k.2 (List.rev cmd.(ind_params)).
Proof.
  intros mt. rw /born_kargs_arb => /andP [htel hgo]. right.
  refine (born_dargsf_of_dgo tg _ k.1.2 _ _ _ _ k.2 _ [] [] _ eq_refl hgo).
  - intros a p hb h. right.
    exact (born_pk_ar_of_armb sb univs retro rest kn tg md wfΣ0 hud fkn ftg onI hblk hpa hidx hcps0 mono ue hue caps htel wfΣt k a p hb h).
  - intros a p h. exact (tau_dsafe_of_dsafe_cvb univs retro rest tg md g0 wfΣ0 modeled0 ftg ue hue0 k.1.2 a p h).
  - intros j hj. cbn in hj. lia.
Qed.

End ModelNestedBornPkAr.
