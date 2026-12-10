(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia MetaRocq.Utils.utils.
Require MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment.
Require MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils.
Require MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMutualDeclarations.
Require MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMvpCompile.
Require MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpTarget.
Require MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornNu MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorN2.
Require MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBeta2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx.

Module NestedMvpBornInstIx.
(** * Run 137, L6 item 7 (syntactic half): the block equations of the
    emitted ix born block [bsh_mt (mvp_bshare_bixk_n3_ix ..)], restated on
    the born table (decision D123-4 = (b), design/R137-L6.md §2).
    - [bix_mt_params], [bix_mt_npars], [bix_mt_univ]: as for the old block;
    - [bix_mt_orig]: the original bodies are the ix originals
      [mvp_original_body_sh_ix] (ix keys, ix occurrences), not the flat
      [mvp_original_body];
    - [bix_mt_copy]: the copy of body [b0] of a born key [k] sits at
      [#|md| + mvp_base_in Σ (mvp_bkeys T) k + b0], is the born copy body
      [mvp_copy_body_bixk_n2] over the table captures [mvp_bcaps T k], and
      its indices are the table captures followed by the copy indices.
    These are the [mt_orig] / [mt_copy] premises of [NewIndG] read on the
    born table; the semantic half (keys, copies, [adm], [Kf] of
    [born_blocks_corr_r]) is item 7 proper (R137-L6.md §3). *)
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia.
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils.
Import MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornNu MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorN2 MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBeta2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx.

Set Default Goal Selector "!".
Import PCUICEnvironment.

Section BornInstIx.
Context {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Context (sb : bool) (Σ : global_declarations) (kn tg : kername) (md : mutual_inductive_body).

Let b := mvp_bshare_bixk_n3_ix sb Σ kn tg md.
Let sh := b.(bsh_sh).
Let T := b.(bsh_T).
Let mt := b.(bsh_mt).

Lemma bix_mt_params : mt.(ind_params) = nested_binders_context (mvp_params md).
Proof. reflexivity. Qed.

Lemma bix_mt_npars : mt.(ind_npars) = #|md.(ind_params)|.
Proof. by rw /mt /b /mvp_bshare_bixk_n3_ix /= /mvp_params List.length_rev length_map. Qed.

Lemma bix_mt_univ : mt.(ind_universes) = md.(ind_universes).
Proof. reflexivity. Qed.

Lemma bix_origs_length : #|sh.(msh_origs)| = #|md.(ind_bodies)|.
Proof. by rw /sh /b /mvp_bshare_bixk_n3_ix /= /mvp_originals_sh_ix length_map. Qed.

Lemma bix_mt_orig j bo : nth_error md.(ind_bodies) j = Some bo ->
  nth_error mt.(ind_bodies) j = Some (nested_declaration_body tg (mvp_instance md) #|sh.(msh_origs)|
    (mvp_params md) j (mvp_original_body_sh_ix Σ kn tg md sh.(msh_ik) sh.(msh_keys) sh.(msh_tbl) bo)).
Proof.
  intros hb. cbn [mt b mvp_bshare_bixk_n3_ix nested_declaration_block ind_bodies].
  rw nth_error_mapi nth_error_app_lt.
  { cbn. rw /mvp_originals_sh_ix length_map. now apply nth_error_Some_length in hb. }
  cbn. rw /mvp_originals_sh_ix nth_error_map hb. reflexivity.
Qed.

Lemma bix_mt_copy k cmd b0 bc : In k (mvp_bkeys T) -> mvp_container Σ k = Some cmd ->
  nth_error cmd.(ind_bodies) b0 = Some bc ->
  nth_error mt.(ind_bodies) (#|md.(ind_bodies)| + (mvp_base_in Σ (mvp_bkeys T) k + b0)) =
    Some (nested_declaration_body tg (mvp_instance md) #|sh.(msh_origs)| (mvp_params md)
      (#|md.(ind_bodies)| + (mvp_base_in Σ (mvp_bkeys T) k + b0))
      (mvp_copy_body_bixk_n2 sb Σ tg md sh.(msh_ik) sh.(msh_keys) T k.1.1 cmd k (mvp_bcaps T k) bc)).
Proof.
  intros hin hc hb. cbn [mt b mvp_bshare_bixk_n3_ix nested_declaration_block ind_bodies].
  rw nth_error_mapi nth_error_app_ge.
  { cbn. rw /mvp_originals_sh_ix length_map. lia. }
  cbn [bsh_sh msh_origs mvp_share_ix]. rw /mvp_originals_sh_ix length_map.
  replace (#|md.(ind_bodies)| + _ - #|md.(ind_bodies)|) with (mvp_base_in Σ (mvp_bkeys T) k + b0) by lia.
  rw (mvp_copies_T_bixk_n2_nth sb Σ tg md _ _ T k cmd b0 bc hin hc hb). reflexivity.
Qed.

(** The copy indices, as [mt_copy] reads them: table captures, then the
    copy indices of the container body. *)
Lemma bix_copy_indices k cmd bc :
  (mvp_copy_body_bixk_n2 sb Σ tg md sh.(msh_ik) sh.(msh_keys) T k.1.1 cmd k (mvp_bcaps T k) bc).(nbv_captures) = mvp_bcaps T k /\
  (mvp_copy_body_bixk_n2 sb Σ tg md sh.(msh_ik) sh.(msh_keys) T k.1.1 cmd k (mvp_bcaps T k) bc).(nbv_indices) = mvp_copy_indices k bc.
Proof. split; reflexivity. Qed.

End BornInstIx.
End NestedMvpBornInstIx.

(* ---- run 212: host file ModelNestedBornBlock.v ---- *)
(** * Run 140 (L6, T1): the born [hcorr], container case
    The born original constructors ([mvp_original_constructor_sh_ix],
    [NestedMvpShareIx.v]) read a key occurrence of a field as a reference
    to the copy of its key at [mvp_base_in keys k].  The copy of the key
    sits in the emitted block at [mvp_base_in (mvp_bkeys Tf) k]; under the
    born realization of that copy ([hreal], the shape of
    [BornDen.born_fam_realization_kb]) the field denotes its target:
    - [born_container_field_transfer_core]: the analogue of the flat
      [TauSourceG.tau_container_field_transfer_core], through the shared
      reading [TauSourceG.tau_occ_read].
    Nothing here is used by a gate.  No axiom, no admitted statement. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICInductiveRenaming PCUICClosed.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive ModelCase ModelRel.
From MetaRocq.SetModel Require Import NestedMutualDeclarations ModelNestedGenv ModelNestedContainerRealization.
From MetaRocq.SetModel Require Import ModelTelescope NestedMvpCompile NestedMvpTarget NestedMvpXOracle.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualSyntax NestedMvpInfer NestedMvpIContainer.
From MetaRocq.SetModel Require Import NestedMvpBornIx NestedMvpBornNu NestedMvpBornIxK NestedMvpBornBeta2.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelNestedIndexedRealization ModelGenericBlockRealization.
From MetaRocq.SetModel Require Import ModelNestedSourceTransfer ModelNestedNewInd ModelNestedTau ModelNestedTauCopy ModelNestedTauGenv ModelNestedTauCorr.
From MetaRocq.SetModel Require Import ModelNestedTauSource NestedMvpShare NestedMvpBorn NestedMvpBornDenIn.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornDenIn.NestedMvpBornDen.
From MetaRocq.SetModel Require Import ModelNestedTauNewIndG.
From MetaRocq.SetModel Require Import NestedMvpBornIx NestedMvpBornNu NestedMvpBornIxK NestedMvpBornBeta2 NestedMvpBornDenIn ModelNestedBornTau ModelNestedBornCorrR.
From MetaRocq.PCUIC Require Import PCUICInductiveRenamingFacts.
From MetaRocq.SetModel Require Import NestedMvpCompileIx NestedMvpIContainerIx NestedMvpShareIx NestedMvpOrigIxChecks ModelNestedBornDen.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpOrigIxChecks.NestedMvpOrigIxChecks2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx.NestedMvpBornTwinsIx.
From MetaRocq.SetModel Require Import NestedMvpBornNoInner ModelNestedTauNewIndG.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedTauNewIndG.ModelNestedFieldOkG.

Set Default Goal Selector "!".

From MetaRocq.SetModel Require Import ModelNestedBornHcorr NestedMvpBornChecks.
Import ModelNestedBornBlock.NestedMvpBornInstIx.

Module ModelNestedBornBlock (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornHcorr.ModelNestedBornHcorr Z C.
Import L.
Import Tau.
Import TauCopy.
Import TauGenv.
Import TauCorr.
Import TauSource.
Import BornTau.
Import BornCorrR.
Import BornHcorr.

(** Run 140: the born block model with the copy realization [hreal] of
    [born_newind_env_model_cons] discharged by the decidable per-key
    certificate [BornDen.born_keys_okb] ([born_fam_realization_kb]); the
    remaining hypotheses are the per-key facts of [BornDen] (oracle
    soundness [hk_xok]/[hk_nok], declarations, instances, key arguments,
    cap counts). *)
Module BornBlock.
Section BornBlock.
Context {orc : NestedMvpInfer.mvp_orc} {ft : NestedMvpCompile.mvp_ftab} {hxf : NestedMvpIContainer.mvp_hxf}.
Context {cf : checker_flags} (univs : ContextSet.t) (retro : Retroknowledge.t)
  (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) (g0 gt : genv) (caps : nat -> nat).
Context {hup : NestedMvpInfer.mvp_up_sound univs.2}.
Context {hpxs : NestedMvpIContainer.mvp_px_sound hxf}.
Let tg := mvp_target_name rest kn.
Context (mt : mutual_inductive_body)
  (mt_params : mt.(ind_params) = nested_binders_context (mvp_params md))
  (mt_npars : mt.(ind_npars) = #|md.(ind_params)|)
  (mt_univ : mt.(ind_universes) = md.(ind_universes)).
Context (ik keys : list mvp_key) (tbl : NestedMvpShare.mvp_ctab) (Tf : mvp_btab)
  (eik : ik = mvp_inner_keys_ix rest kn tg md) (ekeys : keys = mvp_keys_k_ix rest kn tg md ik)
  (born_mt_orig : forall j b, nth_error md.(ind_bodies) j = Some b ->
     nth_error mt.(ind_bodies) j = Some (born_bv tg rest kn md ik keys tbl j b)).
Let Σt := mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro.
Let Σr := mk_global_env univs rest retro.
Let Σc := mk_global_env univs ((kn, InductiveDecl md) :: rest) retro.
Let gs := nested_tau_step_at g0 gt kn tg mt caps #|md.(ind_bodies)|.
Context (modeled : realized_env_model Σt gt) (hg0 : genv_ok g0) (hgt : genv_ok gt)
  (tgof : genv_target_of tg g0 gt)
  (wfr : wf Σr) (modeled0 : realized_env_model Σr g0)
  (fkn : fresh_global kn rest)
  (sht : iblock_shape mt xpredT)
  (mono : md.(ind_universes) = Monomorphic_ctx)
  (nopi : tau_nopib tg mt xpredT = true)
  (caps0 : forall i, i < #|md.(ind_bodies)| -> caps i = 0)
  (src : mvp_source_okb md)
  (src_asm : forall b c, In b md.(ind_bodies) -> In c b.(ind_ctors) -> forallb is_assumption (List.rev c.(cstr_args)))
  (fok : mvp_fields_okb_g (mvp_iocc_ix rest kn) kn tg md)
  (bnd : mvp_bounded_okb kn md) (idx : mvp_indices_okb kn tg md)
  (pnoc : mvp_params_noocb kn tg md) (hpa : forallb is_assumption md.(ind_params))
  (hnp : md.(ind_npars) = #|md.(ind_params)|)
  (cls : closedu_mindb md) (clt : closedu_mindb mt) (nop : no_projsb md)
  (udecl : on_udecl univs md.(ind_universes))
  (hnov : md.(ind_variance) = None)
  (inoc : forallb (fun b => forallb (fun d => no_ind_occ kn d.(decl_type)) b.(ind_indices)) md.(ind_bodies)).
(** The born side checks. *)
Context (blk : tau_block_okb tg mt) (wd : bool)
  (hold : mvp_born_oldkeyb_ix rest kn tg md Tf) (hcok : mvp_caps_ok_ix rest kn tg md ik)
  (hccl : mvp_caps_closed_ix rest kn tg md ik) (hdeps : mvp_deps_gokb_ix rest kn tg md ik wd)
  (hd1 : mvp_innerd1_ix rest kn tg md ik).
Hypothesis hcu : forall k cmd, In k (mvp_bkeys Tf) -> mvp_container rest k = Some cmd -> closedu_instance 0 k.1.2.
(** The key oracles and the per-key facts. *)
Context (xokf : mvp_key -> list term -> term -> term -> term -> bool)
  (nokf : mvp_key -> list term -> term -> term -> bool)
  (rdf : mvp_key -> nat -> term -> term) (rdok : mvp_key -> list term -> nat -> term -> bool)
  (dk : mvp_key) (rk : BornDen.born_K Tf -> nat).
Hypothesis hnd : NoDup (mvp_bkeys Tf).
(** Run 166: the capture permutation proposed for the keys; identity on
    the keys of the top translation ([keys]). *)
Context (kpm : mvp_key -> option (list nat)).
Hypothesis hkpm : forall k, In k keys -> BornPermDen.born_ppm Tf kpm k = None.
Hypothesis hokb : BornDen.born_keys_okb Σt tg mt rest md Tf xokf nokf rdf rdok dk kpm rk = true.
Hypothesis hrdok : forall k fd q tc, rdok k fd q tc = true -> BornDen.born_rdalt Σt tg mt Tf xokf nokf rdf k fd q tc = true.
Let g' := tau_target_genv_at gt tg mt caps.
Hypothesis hk_xok : forall φ v, satisfies v (global_ext_constraints (Σt, φ)) ->
  forall k D X γ x A,
  (mvp_is_app X = true -> forall i B, nth_error D i = Some B -> mvp_wfu 0 B = true ->
     γ i ∈ interp g' (subst_instance_valuation [] v) junk B) ->
  xokf k D X x A = true -> interp g' (subst_instance_valuation [] v) γ x ∈ interp g' (subst_instance_valuation [] v) γ A.
Hypothesis hk_nok : forall φ v, satisfies v (global_ext_constraints (Σt, φ)) ->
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
Hypothesis hk_pm : forall φ v, satisfies v (global_ext_constraints (Σt, φ)) ->
  forall Bs, #|Bs| = #|md.(ind_params)| -> pars_fit gt mt (subst_instance_valuation [] v) Bs ->
  forall k cmd, In k (mvp_bkeys Tf) -> mvp_container rest k = Some cmd ->
  BornPk.born_pk_ok gt tg mt caps v [] Bs #|mvp_bcaps Tf k| (map nb_type (mvp_bcaps Tf k)) (Pk φ k).
Hypothesis hk_args : forall φ k cmd, In k (mvp_bkeys Tf) -> mvp_container rest k = Some cmd ->
  exists ue, mvp_ue_ok ue (global_ext_levels (Σt, φ)) /\
    BornPk.born_kargs Σt tg mt φ #|mvp_bcaps Tf k| (map nb_type (mvp_bcaps Tf k)) ue (Pk φ k) k.1.2 k.2 (List.rev cmd.(ind_params)).
Hypothesis hk_caps : forall k cmd b j, In k (mvp_bkeys Tf) -> mvp_container rest k = Some cmd ->
  nth_error (BornDen.mvp_bcopy_idx rest md Tf k cmd) b = Some j -> caps j = #|mvp_bcaps Tf k|.

(** The born realization of the copies from the key oracles (the [hreal]
    premise of [born_newind_env_model_cons] and of [born_hu]). *)
Lemma born_block_hreal : forall φ v, satisfies v (global_ext_constraints (Σt, φ)) ->
  forall Bs, #|Bs| = #|md.(ind_params)| -> pars_fit gt mt (subst_instance_valuation [] v) Bs ->
  forall k cmd b cs Is, In k (mvp_bkeys Tf) -> In k keys -> mvp_container rest k = Some cmd ->
  b < #|cmd.(ind_bodies)| -> #|cs| = #|mvp_bcaps Tf k| ->
  (forall p B, nth_error (map nb_type (mvp_bcaps Tf k)) p = Some B ->
     nth p cs ∅ ∈ interp gt (subst_instance_valuation [] v) junk B) ->
  tau_img gt tg mt xpredT caps [] v Bs (#|md.(ind_bodies)| + (mvp_base_in rest (mvp_bkeys Tf) k + b)) (cs ++ Is)
  ≡ iblock_original gt k.1.1 b k.1.2 v
      (map (interp (tau_target_genv_at gt tg mt caps) (subst_instance_valuation [] v)
         (tau_cap_env gt mt v [] #|mvp_bcaps Tf k| Bs cs)) k.2) Is.
Proof.
  have eu : ind_universes mt = Monomorphic_ctx by rw mt_univ mono.
  have dt : declared_minductive Σt tg mt.
  { rw /declared_minductive /lookup_env /=; now left. }
  have utl : #|@nil Level.t| = #|abstract_instance mt.(ind_universes)| by rw eu.
  intros φ v hv Bs hl fit.
  have instt : consistent_instance_ext (Σt, φ) mt.(ind_universes) [] by rw eu.
  have Bsl : #|Bs| = mt.(ind_npars) by rw mt_npars.
  have hkb := BornDen.born_fam_realization_kb (Σ0 := Σr) (hup := hup) Σt wfr eq_refl gt hgt tg mt caps nopi sht blk modeled dt φ instt
    v hv rest md Tf mt_npars hnd xokf nokf Bs Bsl fit (hk_xok φ v hv) (hk_nok φ v hv Bs hl fit) hk_decl hcu (hk_inst φ)
    hk_free (Pk φ) (hk_pnb φ) (hk_pm φ v hv Bs hl fit) (hk_args φ) hk_caps rdf rdok dk kpm rk utl hokb hrdok.
  intros k cmd b cs Is hin hkk hc hb hcs hfit.
  exact (born_hreal_of_kb gt tg mt caps v rest md Tf dk kpm Bs hkb k cmd b cs Is hin (hkpm k hkk) hc hb hcs hfit).
Qed.

Theorem born_block_env_model_cons (clo : mvp_closedb (declared_name Σc) md) :
  realized_env_model Σc gs.
Proof.
  exact (born_newind_env_model_cons univs retro rest kn md g0 gt caps mt mt_params mt_npars mt_univ
    ik keys tbl Tf eik ekeys born_mt_orig modeled hg0 hgt tgof wfr modeled0 fkn sht mono nopi caps0 src src_asm
    fok bnd idx pnoc hpa hnp cls clt nop udecl hnov inoc blk wd hold hcok hccl hdeps hd1 hcu hk_free born_block_hreal clo).
Qed.

End BornBlock.

(** The gate layout [mvp_bshare_bixk_n3_ix] supplies the original-body view
    [born_mt_orig] of [born_block_env_model_cons] (with [ik]/[keys]/[tbl] the
    share fields, [eik]/[ekeys] by conversion, and [mt_params]/[mt_npars]/
    [mt_univ] by [bix_mt_params]/[bix_mt_npars]/[bix_mt_univ]). *)
Section BornBix.
Context {orc : NestedMvpInfer.mvp_orc} {hxf : NestedMvpIContainer.mvp_hxf}
  {ft : NestedMvpCompile.mvp_ftab} {ft2 : mvp_ftab2}.
Context (sb : bool) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body).
Let tg := mvp_target_name rest kn.
Let B := mvp_bshare_bixk_n3_ix sb rest kn tg md.

Lemma born_bix_eik : B.(bsh_sh).(msh_ik) = mvp_inner_keys_ix rest kn tg md.
Proof. reflexivity. Qed.

Lemma born_bix_ekeys : B.(bsh_sh).(msh_keys) = mvp_keys_k_ix rest kn tg md B.(bsh_sh).(msh_ik).
Proof. reflexivity. Qed.

Lemma born_bix_mt_orig j b : nth_error md.(ind_bodies) j = Some b ->
  nth_error B.(bsh_mt).(ind_bodies) j =
    Some (born_bv tg rest kn md B.(bsh_sh).(msh_ik) B.(bsh_sh).(msh_keys) B.(bsh_sh).(msh_tbl) j b).
Proof.
  intros hb. rw /B (bix_mt_orig sb rest kn tg md j b hb) /born_bv.
  by rw (bix_origs_length sb rest kn tg md).
Qed.
End BornBix.
End BornBlock.
End ModelNestedBornBlock.
