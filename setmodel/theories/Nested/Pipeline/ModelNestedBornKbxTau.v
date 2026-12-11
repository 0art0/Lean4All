From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.SetModel Require Import SetTheory SetLogic.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICInductiveRenaming.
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
From MetaRocq.SetModel Require Import ModelNestedBornNp ModelNestedBornKbxNp ModelNestedKKBornFoldIx NestedMvpBornBeta2 ModelNestedBornBlock NestedMvpBornChecks NestedMvpBornIxK NestedMvpNormGen.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKbxNp.ModelNestedBornKbx MetaRocq.SetModel.Nested.Pipeline.ModelNestedKKBornFoldIx.NestedMvpNormGenUpA MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornBlock.NestedMvpBornInstIx.
From MetaRocq.SetModel Require Import ModelNestedEnvCons NestedMvpNorm NestedMvpNormPass ModelNestedNormBlock NestedMvpNormPassOn NestedMvpZeta NestedMvpZetaTyping ModelNestedZetaBlock ModelNestedEnv.

(** * Run 141: [kbx_tau]'s conclusion for a non-uniform source (L6c composed with L6b).

    [X] is the pre-environment pass (zeta, then normalisation) of the source [md'] itself;
    its non-uniform reading [mvp_np_md X] is the born-compiled block.  [born_np_HB] gives
    a model of [(kn, X) :: rest]; [born_kbx_insert] with [md2 := X] then inserts the
    target and climbs back to [md'] through L6b. *)

Set Default Goal Selector "!".

(** * Run 141: the kbx_tau field from the born route (L6 assembled)
    [born_np_kbx] instantiated at the gate's born layout
    ([mvp_kkbx_bshare], with [born_bix_*]/[bix_mt_*] for the layout
    facts) and at the two pre-environment passes (decidable [hX]/[hpre]:
    the commutation of [mvp_np_md] with zeta/norm, R141-L6c option (i)).
    The per-key facts that depend on the environment model are stated for
    every model of [rest] (run 142: and of its target extension). *)
Module ModelNestedBornKbxTau (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornKbxNp.ModelNestedBornKbxNp Z C.
Import FX FX.BX FX.BX.BF FX.BX.BF.KE FX.BX.BF.KE.KM FX.BX.BF.KE.KM.E FX.BX.BF.KE.KM.E.L FX.BX.BF.KE.KM.E.TauGenv FX.BX.BF.KE.KM.E.TauCorr FX.BX.BF.KE.KM.E.TauSource FX.BX.BF.KE.KM.E.BornTau FX.BX.BF.KE.KM.E.BornHcorr FX.BX.BF.KE.KM.E.BornNp.
Import FX.BX.BF.KE.KM.E.TauGenvNp FX.BX.BF.KE.KM.E.TauCorrNp FX.BX.BF.KE.KM.E.BornCorrR FX.BX.BF.KE.KM.E.BornBlock.
Set Default Goal Selector "!".

Section BornKbxTau.
Context {orc : NestedMvpInfer.mvp_orc} {hxf : NestedMvpIContainer.mvp_hxf} {cf : checker_flags}.
Context (sb : bool)
  (ftf : global_declarations -> kername -> kername -> mutual_inductive_body -> mvp_ftab)
  (ft2f : global_declarations -> kername -> kername -> mutual_inductive_body -> mvp_ftab2).
Context (univs : ContextSet.t) (retro : Retroknowledge.t)
  (rest : global_declarations) (kn : kername) (md' X : mutual_inductive_body) (caps : nat -> nat).
Context {hup : NestedMvpInfer.mvp_up_sound univs.2}.
Context {hpxs : NestedMvpIContainer.mvp_px_sound hxf}.
Let tg := mvp_target_name rest kn.
Let md := mvp_np_md X.
Let gsrc := mvp_np_gs X.
(** The two passes, decidable: the pre-environment pass on the
    non-uniform source gives [X], and the gate's pass (np first) gives its
    uniform reading ([R141-L6c.md], option (i)). *)
Context (hX : mvp_born_pre_env_upa rest kn md' = Some X)
  (hpre : mvp_kkbx_pre rest kn md' = Some md).
Let B := mvp_kkbx_bshare (orc := orc) sb ftf ft2f rest kn md.
Let mt := B.(bsh_mt).
Let ik := B.(bsh_sh).(msh_ik).
Let keys := B.(bsh_sh).(msh_keys).
Let tbl := B.(bsh_sh).(msh_tbl).
(** Run 147: the born table is a parameter; [born_kbx_tau] below is the
    gate-table instance [Tf := B.(bsh_T)]. *)
Context (Tf : mvp_btab).
Let Σt := mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro.
Let Σr := mk_global_env univs rest retro.
Let Σc := mk_global_env univs ((kn, InductiveDecl X) :: rest) retro.
Context (hok : mvp_np_okbw X = true).
Let wv v := subst_instance_valuation [] v.
Context (wfr : wf Σr)
  (fkn : fresh_global kn rest)
  (sht : iblock_shape mt xpredT)
  (mono : X.(ind_universes) = Monomorphic_ctx)
  (nopi : tau_nopib tg mt xpredT = true)
  (ci : forall j, j < #|X.(ind_bodies)| -> caps j = #|gsrc|)
  (fok : mvp_fields_okb_g (mvp_iocc_ix rest kn) kn tg md)
  (bnd : mvp_bounded_okb kn md) (idx : mvp_indices_okb kn tg md)
  (pnoc : forall d, In d md.(ind_params) -> no_ind_occ kn d.(decl_type) /\ no_ind_occ tg d.(decl_type))
  (gnoc : forall d, In d gsrc -> no_ind_occ kn d.(decl_type) /\ no_ind_occ tg d.(decl_type))
  (cls : closedu_mindb X) (clt : closedu_mindb mt) (nop : no_projsb X)
  (udecl : on_udecl univs X.(ind_universes))
  (hnov : X.(ind_variance) = None)
  (hsort : forall j bj, nth_error X.(ind_bodies) j = Some bj -> Sort.is_propositional bj.(ind_sort) = false)
  (src_asm : forall j bj k c, nth_error X.(ind_bodies) j = Some bj -> nth_error bj.(ind_ctors) k = Some c ->
     forallb is_assumption c.(cstr_args))
  (bnone : forall j bj, nth_error X.(ind_bodies) j = Some bj -> Forall (fun d => d.(decl_body) = None) bj.(ind_indices))
  (bnoc : forall j bj, nth_error X.(ind_bodies) j = Some bj ->
    forall d, In d bj.(ind_indices) -> no_ind_occ kn d.(decl_type) /\ no_ind_occ tg d.(decl_type))
  (hw0 : forall j b', nth_error md.(ind_bodies) j = Some b' ->
     Forall (fun c => Forall (fun d => wfmi (fun c => negb (kn == c)) d.(decl_type)) (List.rev c.(cstr_args)) /\
       forallb (wfmi (fun c => negb (kn == c))) c.(cstr_indices)) b'.(ind_ctors)).
Context (blk : tau_block_okb tg mt) (wd : bool)
  (hold : mvp_born_oldkeyb_ix rest kn tg md Tf) (hcok : mvp_caps_ok_ix rest kn tg md ik)
  (hccl : mvp_caps_closed_ix rest kn tg md ik) (hdeps : mvp_deps_gokb_ix rest kn tg md ik wd)
  (hd1 : mvp_innerd1_ix rest kn tg md ik).
Hypothesis hcu : forall k cmd, In k (mvp_bkeys Tf) -> mvp_container rest k = Some cmd -> closedu_instance 0 k.1.2.
Context (xokf : mvp_key -> list term -> term -> term -> term -> bool)
  (nokf : mvp_key -> list term -> term -> term -> bool)
  (rdf : mvp_key -> nat -> term -> term) (rdok : mvp_key -> list term -> nat -> term -> bool)
  (dk : mvp_key) (rk : BornDen.born_K Tf -> nat).
Hypothesis hnd : NoDup (mvp_bkeys Tf).
(** Run 166: the capture permutation proposed for the keys (see [BornNp]). *)
Context (kpm : mvp_key -> option (list nat)).
Hypothesis hkpm : forall k, In k keys -> BornPermDen.born_ppm Tf kpm k = None.
Hypothesis hokb : BornDen.born_keys_okb Σt tg mt rest md Tf xokf nokf rdf rdok dk kpm rk = true.
Hypothesis hrdok : forall k fd q tc, rdok k fd q tc = true -> BornDen.born_rdalt Σt tg mt Tf xokf nokf rdf k fd q tc = true.
Hypothesis hk_xok : forall g0, realized_env_model Σr g0 -> realized_env_model Σt (block_step g0 tg mt) -> let g' := tau_target_genv_at (block_step g0 tg mt) tg mt caps in forall φ v, satisfies v (global_ext_constraints (Σt, φ)) ->
  forall k D X γ x A,
  (mvp_is_app X = true -> forall i B, nth_error D i = Some B -> mvp_wfu 0 B = true ->
     γ i ∈ interp g' (subst_instance_valuation [] v) junk B) ->
  xokf k D X x A = true -> interp g' (subst_instance_valuation [] v) γ x ∈ interp g' (subst_instance_valuation [] v) γ A.
Hypothesis hk_nok : forall g0, realized_env_model Σr g0 -> realized_env_model Σt (block_step g0 tg mt) -> let gt := block_step g0 tg mt in let g' := tau_target_genv_at gt tg mt caps in forall φ v, satisfies v (global_ext_constraints (Σt, φ)) ->
  forall Bs, #|Bs| = #|md.(ind_params)| -> pars_fit gt mt (subst_instance_valuation [] v) Bs ->
  forall k D γ t t',
  (forall i B, nth_error D i = Some B -> mvp_wfc 0 B = true -> γ i ∈ interp g' (subst_instance_valuation [] v) junk B) ->
  (forall i, γ (#|D| + i) ≡ penv gt (subst_instance_valuation [] v) mt Bs i) ->
  nokf k D t t' = true -> interp g' (subst_instance_valuation [] v) γ t ≡ interp g' (subst_instance_valuation [] v) γ t'.
Hypothesis hk_decl : forall k cmd, In k (mvp_bkeys Tf) -> mvp_container rest k = Some cmd ->
  container_decl_z Σt k.1.1 cmd.
Hypothesis hk_inst : forall φ k cmd, In k (mvp_bkeys Tf) -> mvp_container rest k = Some cmd ->
  consistent_instance_ext (Σt, φ) cmd.(ind_universes) k.1.2.
Hypothesis hk_free : forall k cmd, In k (mvp_bkeys Tf) -> mvp_container rest k = Some cmd ->
  forallb (tau_free tg 0) (map nb_type (mvp_bcaps Tf k)) = true.
(** Run 145: extra per-key argument predicate [Pk] (see [BornPk]). *)
Context (Pk : universes_decl -> mvp_key -> Instance.t -> term -> context_decl -> Prop).
Hypothesis hk_pnb : forall φ k, BornPk.born_pk_nb (Pk φ k).
Hypothesis hk_pm : forall g0, realized_env_model Σr g0 -> realized_env_model Σt (block_step g0 tg mt) ->
  let gt := block_step g0 tg mt in forall φ v, satisfies v (global_ext_constraints (Σt, φ)) ->
  forall Bs, #|Bs| = #|md.(ind_params)| -> pars_fit gt mt (subst_instance_valuation [] v) Bs ->
  forall k cmd, In k (mvp_bkeys Tf) -> mvp_container rest k = Some cmd ->
  BornPk.born_pk_ok gt tg mt caps v [] Bs #|mvp_bcaps Tf k| (map nb_type (mvp_bcaps Tf k)) (Pk φ k).
Hypothesis hk_args : forall φ k cmd, In k (mvp_bkeys Tf) -> mvp_container rest k = Some cmd ->
  exists ue, mvp_ue_ok ue (global_ext_levels (Σt, φ)) /\
    BornPk.born_kargs Σt tg mt φ #|mvp_bcaps Tf k| (map nb_type (mvp_bcaps Tf k)) ue (Pk φ k) k.1.2 k.2 (List.rev cmd.(ind_params)).
Hypothesis hk_caps : forall k cmd b j, In k (mvp_bkeys Tf) -> mvp_container rest k = Some cmd ->
  nth_error (BornDen.mvp_bcopy_idx rest md Tf k cmd) b = Some j -> caps j = #|mvp_bcaps Tf k|.


Context (md1 : mutual_inductive_body)
  (hu : on_global_univs univs) (hrest : on_global_decls (lift_typing typing) univs retro rest)
  (hud : on_udecl univs md'.(ind_universes))
  (hon : on_inductive (lift_typing typing) (mk_global_env univs rest retro, md'.(ind_universes)) kn md')
  (hnc : mvp_nocase_block kn md') (hz : mvp_zeta_block kn md' = Some md1)
  (ne : md'.(ind_bodies) <> []) (mono' : md'.(ind_universes) = Monomorphic_ctx) (hnov' : md'.(ind_variance) = None)
  (cl1 : closedu_mindb md1)
  (clA : forall i b, nth_error md'.(ind_bodies) i = Some b ->
     ind_closed (declared_name (mk_global_env univs ((kn, InductiveDecl md') :: rest) retro)) md' b)
  (cl1' : forall i b, nth_error md1.(ind_bodies) i = Some b ->
     ind_closed (declared_name (mk_global_env univs ((kn, InductiveDecl md1) :: rest) retro)) md1 b)
  (clo : mvp_closedb (declared_name Σc) X).


Definition bkt_dummy : one_inductive_body :=
  {| ind_name := ""%bs; ind_indices := []; ind_sort := Sort.type0; ind_type := tSort Sort.type0;
     ind_type_sort := Sort.type0; ind_kelim := None; ind_ctors := []; ind_projs := []; ind_relevance := Relevant |}.

Lemma bkt_block : mvp_kkbx_block (orc := orc) sb ftf ft2f rest kn md' = mt.
Proof. rw /mvp_kkbx_block hpre. reflexivity. Qed.

Lemma bkt_hn : mvp_norm_block_g mvp_nfl_on (mvp_norm_lk rest kn md1)
  (mvp_ngen_table_env_upa (mvp_norm_lk rest kn md1) (nfl := mvp_nfl_on) kn (mvp_env_consts rest) md1) kn md1 = Some X.
Proof. move: hX. rw /mvp_born_pre_env_upa hz. exact id. Qed.

(** The kbx_tau conclusion of the certificate ([ModelNestedKKBornFoldIx]),
    for a non-uniform source, from the decidable checks, the standard
    well-formedness facts and the named per-key facts. *)
(** Run 236: with the joint component ([born_aliasg]). *)
Theorem born_kbx_tau_tg (g0 : genv) :
  let mtb := mvp_kkbx_block (orc := orc) sb ftf ft2f rest kn md' in
  realized_env_model (mk_global_env univs rest retro) g0 ->
  realized_env_model (mk_global_env univs ((tg, InductiveDecl mtb) :: rest) retro) (block_step g0 tg mtb) ->
  ∑ g', realized_env_model (mk_global_env univs ((kn, InductiveDecl md') :: (tg, InductiveDecl mtb) :: rest) retro) g' ×
    born_aliasg g0 g' kn tg mtb #|md'.(ind_bodies)| (mk_global_env univs rest retro).
Proof.
  cbv zeta. rw bkt_block. intros modeled0 modeled.
  pose btof := fun j => match nth_error md.(ind_bodies) j with
    | Some b => born_bv (hxf := hxf) tg rest kn md ik keys tbl j b | None => bkt_dummy end.
  have hbtof : forall j b, nth_error md.(ind_bodies) j = Some b -> btof j = born_bv (hxf := hxf) tg rest kn md ik keys tbl j b.
  { intros j b hb. rw /btof hb. reflexivity. }
  exact (@born_np_kbxg orc hxf cf univs retro rest kn X g0 caps hup hok mt
    (bix_mt_params (ft := ftf rest kn tg md) (ft2 := ft2f rest kn tg md) sb rest kn tg md)
    (bix_mt_npars (ft := ftf rest kn tg md) (ft2 := ft2f rest kn tg md) sb rest kn tg md)
    (bix_mt_univ (ft := ftf rest kn tg md) (ft2 := ft2f rest kn tg md) sb rest kn tg md)
    ik keys tbl Tf
    (born_bix_eik (ft := ftf rest kn tg md) (ft2 := ft2f rest kn tg md) sb rest kn md)
    (born_bix_ekeys (ft := ftf rest kn tg md) (ft2 := ft2f rest kn tg md) sb rest kn md)
    (born_bix_mt_orig (ft := ftf rest kn tg md) (ft2 := ft2f rest kn tg md) sb rest kn md)
    btof hbtof modeled wfr modeled0 fkn sht mono nopi ci fok bnd idx pnoc gnoc cls clt nop udecl hnov
    hsort src_asm bnone bnoc hw0 blk wd hold hcok hccl hdeps hd1 hcu xokf nokf rdf rdok dk rk hnd kpm hkpm hokb
    hrdok (hk_xok g0 modeled0 modeled) (hk_nok g0 modeled0 modeled) hk_decl hk_inst hk_free Pk hk_pnb (hk_pm g0 modeled0 modeled) hk_args hk_caps
    md' md1 _ hu hrest hud hon hnc hz bkt_hn ne mono' hnov' cl1 clA cl1' clo).
Qed.
Theorem born_kbx_tau_t (g0 : genv) :
  let mtb := mvp_kkbx_block (orc := orc) sb ftf ft2f rest kn md' in
  realized_env_model (mk_global_env univs rest retro) g0 ->
  realized_env_model (mk_global_env univs ((tg, InductiveDecl mtb) :: rest) retro) (block_step g0 tg mtb) ->
  ∑ g', realized_env_model (mk_global_env univs ((kn, InductiveDecl md') :: (tg, InductiveDecl mtb) :: rest) retro) g' ×
    born_alias g' kn tg mtb #|md'.(ind_bodies)|.
Proof.
  intros mtb modeled0 modeled.
  destruct (born_kbx_tau_tg g0 modeled0 modeled) as [gb [R a]]. exists gb. exact (R, a.1).
Qed.


End BornKbxTau.

(** The old statement: [born_kbx_tau_t] at the gate's born table. *)
Definition born_kbx_tau {orc : NestedMvpInfer.mvp_orc} {hxf : NestedMvpIContainer.mvp_hxf} {cf : checker_flags}
  sb ftf ft2f univs retro rest kn md' X caps {hup : NestedMvpInfer.mvp_up_sound univs.2} hX hpre :=
  @born_kbx_tau_t orc hxf cf sb ftf ft2f univs retro rest kn md' X caps hup hX hpre
    (mvp_kkbx_bshare (orc := orc) sb ftf ft2f rest kn (mvp_np_md X)).(bsh_T).
End ModelNestedBornKbxTau.
