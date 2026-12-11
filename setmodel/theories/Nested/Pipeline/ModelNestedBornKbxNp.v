(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia MetaRocq.Utils.utils.
Require MetaRocq.Common.config MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils.
Require MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICPositivityDefault.
Require MetaRocq.SafeChecker.GuardChecker.PCUICFixShape MetaRocq.SafeChecker.GuardChecker.PCUICStructuralGuard.
Require MetaRocq.SetModel.Core.SetTheory MetaRocq.SetModel.Core.SetLogic MetaRocq.SetModel.Core.ModelSets.
Require MetaRocq.SetModel.Core.ModelPCUICLemmas MetaRocq.SetModel.Core.ModelInterp MetaRocq.SetModel.Core.ModelSound.
Require MetaRocq.SetModel.Mutual.ModelGlobal MetaRocq.SetModel.Core.ModelInductive MetaRocq.SetModel.Mutual.Instance.SupportedDec.
Require MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMvpIContainer.
Require MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMutualDeclarations.
Require MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpTarget.
Require MetaRocq.SetModel.Nested.NestedSupportedTarget MetaRocq.SetModel.Nested.ModelNestedGenv.
Require MetaRocq.SetModel.Nested.ModelNestedEnvCons MetaRocq.SetModel.Nested.ModelGenericBlockRealization.
Require MetaRocq.SetModel.Nested.ModelNestedNewInd MetaRocq.SetModel.Nested.ModelTypedOccurrences.
Require MetaRocq.SetModel.ConsistencySpec MetaRocq.SetModel.Nested.NestedMvpNorm.
Require MetaRocq.SetModel.Nested.NestedMvpNormPass MetaRocq.SetModel.Nested.ModelNestedNormBlock.
Require MetaRocq.SetModel.Nested.NestedMvpNormPassOn MetaRocq.SetModel.Nested.NestedMvpZeta.
Require MetaRocq.SetModel.Nested.NestedMvpZetaTyping MetaRocq.SetModel.Nested.ModelNestedZetaBlock.
Require MetaRocq.SetModel.Nested.ModelNestedEnv MetaRocq.SafeChecker.GuardChecker.PCUICStructuralGuardCorrect.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpMutualizeKKModel MetaRocq.SetModel.Nested.Pipeline.ModelNestedKKBornFoldIx.

Module ModelNestedBornKbx.
(** * Run 140: [kbx_tau] from a born model of the emitted block (L6b + insertion of the target). *)
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia.
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping.
Import MetaRocq.PCUIC.PCUICPositivityDefault.
Import MetaRocq.SafeChecker.GuardChecker.PCUICFixShape MetaRocq.SafeChecker.GuardChecker.PCUICStructuralGuard.
Import MetaRocq.SetModel.Core.SetTheory MetaRocq.SetModel.Core.SetLogic MetaRocq.SetModel.Core.ModelSets MetaRocq.SetModel.Core.ModelPCUICLemmas MetaRocq.SetModel.Core.ModelInterp.
Import MetaRocq.SetModel.Core.ModelSound MetaRocq.SetModel.Mutual.ModelGlobal MetaRocq.SetModel.Core.ModelInductive MetaRocq.SetModel.Mutual.Instance.SupportedDec.
Import MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedSupportedTarget MetaRocq.SetModel.Nested.ModelNestedGenv MetaRocq.SetModel.Nested.ModelNestedEnvCons.
Import MetaRocq.SetModel.Nested.ModelGenericBlockRealization MetaRocq.SetModel.Nested.ModelNestedNewInd MetaRocq.SetModel.Nested.ModelTypedOccurrences MetaRocq.SetModel.ConsistencySpec.
Import MetaRocq.SetModel.Nested.NestedMvpNorm MetaRocq.SetModel.Nested.NestedMvpNormPass MetaRocq.SetModel.Nested.ModelNestedNormBlock MetaRocq.SetModel.Nested.NestedMvpNormPassOn.
Import MetaRocq.SetModel.Nested.NestedMvpZeta MetaRocq.SetModel.Nested.NestedMvpZetaTyping MetaRocq.SetModel.Nested.ModelNestedZetaBlock MetaRocq.SetModel.Nested.ModelNestedEnv.
Import MetaRocq.SafeChecker.GuardChecker.PCUICStructuralGuardCorrect.

Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpMutualizeKKModel MetaRocq.SetModel.Nested.Pipeline.ModelNestedKKBornFoldIx.

Set Default Goal Selector "!".

Module ModelNestedBornKbx (Import Z : IZFU) (Import C : ChoiceOp Z).
Module Import FX := ModelNestedKKBornFoldIx.ModelNestedKKBornFoldIx Z C.
Import FX.BX FX.BX.BF FX.BX.BF.KE FX.BX.BF.KE.KM FX.BX.BF.KE.KM.E FX.BX.BF.KE.KM.E.TauGenv FX.BX.BF.KE.KM.E.L.

(** [G] at [kn], [gT] elsewhere. *)
Definition genv_over (kn : kername) (G gT : genv) : genv :=
  mk_genv (fun c => if c == kn then G.(g_const) c else gT.(g_const) c)
    (fun ind => if ind.(inductive_mind) == kn then G.(g_ind) ind else gT.(g_ind) ind)
    (fun ind => if ind.(inductive_mind) == kn then G.(g_ctor) ind else gT.(g_ctor) ind)
    (fun ind => if ind.(inductive_mind) == kn then G.(g_branch) ind else gT.(g_branch) ind).

Lemma genv_over_ok kn G gT : genv_ok G -> genv_ok gT -> genv_ok (genv_over kn G gT).
Proof.
  intros [hc [hi [hk hb]]] [hc' [hi' [hk' hb']]].
  split; [|split; [|split]]; intros; cbn; destruct (_ == kn); auto.
Qed.

Lemma genv_over_off kn G gT : genv_agree (fun c => negb (kn == c)) (genv_over kn G gT) gT.
Proof.
  have e : forall c, negb (kn == c) -> (c == kn) = false.
  { intros c h. destruct (eqb_spec c kn) as [->|]; [by rw eqb_refl in h|reflexivity]. }
  split; [|split; [|split]]; intros; cbn; rw e //; reflexivity.
Qed.

Lemma genv_over_at kn G gT (P : kername -> bool) :
  genv_agree (fun c => P c && negb (kn == c)) gT G -> genv_agree P (genv_over kn G gT) G.
Proof.
  intros [hc [hi [hk hb]]].
  have e : forall c, (c == kn) = false -> negb (kn == c).
  { intros c h. destruct (eqb_spec kn c) as [->|]; [by rw eqb_refl in h|reflexivity]. }
  split; [|split; [|split]]; intros; cbn;
    (destruct (_ == kn) eqn:h; [reflexivity|]); [apply hc|apply hi|apply hk|apply hb]; rw H e //.
Qed.

(** L6b plus the insertion of the target: a model [g2] of the born block
    [md2] over [d'] (agreeing with [g] off [kn]) gives the [kbx_tau]
    conclusion for [md'] whenever [md2] is the pre-environment pass of
    [md'] itself (the non-uniform pass is the identity).  Run 169: the
    model is explicit ([g2] at [kn], the target step elsewhere). *)
Theorem born_kbx_insert {cf : checker_flags} univs retro d' kn (md' md1 md2 mt : mutual_inductive_body)
  (ncs : list (term × mvp_nc)) (g : genv) :
  let tg := mvp_target_name d' kn in
  on_global_univs univs -> on_global_decls (lift_typing typing) univs retro d' ->
  fresh_global kn d' ->
  on_udecl univs md'.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs d' retro, md'.(ind_universes)) kn md' ->
  mvp_nocase_block kn md' -> mvp_zeta_block kn md' = Some md1 ->
  mvp_norm_block_g mvp_nfl_on (mvp_norm_lk d' kn md1) ncs kn md1 = Some md2 ->
  md'.(ind_bodies) <> [] -> md'.(ind_universes) = Monomorphic_ctx -> md'.(ind_variance) = None ->
  closedu_mindb md1 -> closedu_mindb md2 ->
  (forall i b, nth_error md'.(ind_bodies) i = Some b ->
     ind_closed (declared_name (mk_global_env univs ((kn, InductiveDecl md') :: d') retro)) md' b) ->
  (forall i b, nth_error md1.(ind_bodies) i = Some b ->
     ind_closed (declared_name (mk_global_env univs ((kn, InductiveDecl md1) :: d') retro)) md1 b) ->
  realized_env_model (mk_global_env univs d' retro) g ->
  realized_env_model (mk_global_env univs ((tg, InductiveDecl mt) :: d') retro) (block_step g tg mt) ->
  forall g2 : genv, realized_env_model (mk_global_env univs ((kn, InductiveDecl md2) :: d') retro) g2 ->
  genv_agree (fun c => negb (kn == c)) g2 g ->
  realized_env_model
    (mk_global_env univs ((kn, InductiveDecl md') :: (tg, InductiveDecl mt) :: d') retro)
    (genv_over kn (zeta_genv g2 kn md') (block_step g tg mt)).
Proof.
  intros tg hu hrest fkn hud hon hnc hz hn ne mono hnov cl1 cl2 clA cl1' IH RT g2 R2 ag2.
  have RA := born_pass_model mvp_nfl_on univs retro d' kn md' md1 md2 ncs g g2 hu hrest fkn IH R2 ag2
               hud hon hnc hz hn ne mono hnov cl1 cl2 clA cl1'.
  set (G := zeta_genv g2 kn md') in RA.
  set (gT := block_step g tg mt) in RT.
  have tne : tg <> kn := mvp_target_name_neq d' kn.
  have ftg : fresh_global tg d' := mvp_target_name_fresh d' kn.
  (* [G] and [gT] agree on the names of [d'] other than [kn] *)
  assert (hGg : genv_agree (fun c => negb (kn == c)) G g).
  { destruct ag2 as [hc [hi [hk hb]]]. split; [|split; [|split]]; intros *; intros h; cbn; [now apply hc|now apply hi|now apply hk|].
    rw /branch_of. have -> : (inductive_mind ind == kn) = false.
    { destruct (eqb_spec (inductive_mind ind) kn) as [e|]; [by rw e eqb_refl in h|reflexivity]. }
    now apply hb. }
  pose proof (sndS (block_step_target_of g tg mt)) as hgT.
  assert (hag : genv_agree (declared_name (mk_global_env univs ((kn, InductiveDecl md') :: d') retro))
               (genv_over kn G gT) G).
  { apply genv_over_at. apply genv_agree_sym.
    apply (genv_agree_trans _ _ g).
    - exact (genv_agree_weaken _ _ _ _ (fun c h => proj2 (andP h)) hGg).
    - refine (genv_agree_weaken _ _ _ _ _ hgT). intros c h. move/andP: h => [hd hk].
      destruct (eqb_spec tg c) as [<-|]; [|reflexivity]. exfalso.
      destruct (kk_declared_name_cons_inv _ _ _ _ _ _ hd) as [e|h']; [by rw e eqb_refl in hk|].
      exact (declared_name_fresh univs retro tg d' tg ftg h' eq_refl). }
  have NI := new_ind_model_insert univs retro kn md' (tg, InductiveDecl mt) d' G (genv_over kn G gT) tne hag
               (new_ind_model_of_realized _ _ kn RA).
  refine (env_model_cons_ind univs retro kn md' ((tg, InductiveDecl mt) :: d') gT _ _ RT _ (genv_over_off kn G gT) NI).
  - constructor; [exact tne|exact fkn].
  - exact (genv_over_ok kn G gT (rm_ok _ _ RA) (rm_ok _ _ RT)).
Qed.

(** Run 169: the zeta and normalisation passes keep the number of bodies. *)
Lemma born_zn_length nfl lk ncs kn (md' md1 md2 : mutual_inductive_body) :
  mvp_zeta_block kn md' = Some md1 -> mvp_norm_block_g nfl lk ncs kn md1 = Some md2 ->
  #|md2.(ind_bodies)| = #|md'.(ind_bodies)|.
Proof.
  intros hz hn.
  have [_ [_ [_ [_ [_ [_ [_ [_ e1]]]]]]]] := mvp_zeta_block_inv kn md' md1 hz.
  have [_ [_ _ e2 _ _]] := mvp_norm_block_g_inv nfl lk ncs kn md1 md2 hn.
  rw -(Forall2_length (mvp_omapi_Forall2 _ _ _ _ e2)). exact (eq_sym (Forall2_length (mvp_omapi_Forall2 _ _ _ _ e1))).
Qed.

End ModelNestedBornKbx.
End ModelNestedBornKbx.

(* ---- run 212: host file ModelNestedBornKbxNp.v ---- *)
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
From MetaRocq.SetModel Require Import ModelNestedBornNp.
Import ModelNestedBornKbxNp.ModelNestedBornKbx.
From MetaRocq.SetModel Require Import ModelNestedEnvCons NestedMvpNorm NestedMvpNormPass ModelNestedNormBlock NestedMvpNormPassOn NestedMvpZeta NestedMvpZetaTyping ModelNestedZetaBlock ModelNestedEnv.

(** * Run 141: [kbx_tau]'s conclusion for a non-uniform source (L6c composed with L6b).

    [X] is the pre-environment pass (zeta, then normalisation) of the source [md'] itself;
    its non-uniform reading [mvp_np_md X] is the born-compiled block.  [born_np_HB] gives
    a model of [(kn, X) :: rest]; [born_kbx_insert] with [md2 := X] then inserts the
    target and climbs back to [md'] through L6b. *)

Set Default Goal Selector "!".

Module ModelNestedBornKbxNp (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornKbx.ModelNestedBornKbx Z C.
Import FX FX.BX FX.BX.BF FX.BX.BF.KE FX.BX.BF.KE.KM FX.BX.BF.KE.KM.E FX.BX.BF.KE.KM.E.L FX.BX.BF.KE.KM.E.TauGenv FX.BX.BF.KE.KM.E.TauCorr FX.BX.BF.KE.KM.E.TauSource FX.BX.BF.KE.KM.E.BornTau FX.BX.BF.KE.KM.E.BornHcorr FX.BX.BF.KE.KM.E.BornNp.
Import FX.BX.BF.KE.KM.E.TauGenvNp FX.BX.BF.KE.KM.E.TauCorrNp FX.BX.BF.KE.KM.E.BornCorrR FX.BX.BF.KE.KM.E.BornBlock.

(** Run 236: a monomorphic block's only consistent instance is empty. *)
Lemma born_np_mono_inst {cf : checker_flags} (Σ : global_env_ext) (ud : universes_decl) (u : Instance.t) :
  ud = Monomorphic_ctx -> consistent_instance_ext Σ ud u -> #|u| = 0.
Proof. intros ->. exact id. Qed.

Section BornKbxNp.
Context {orc : NestedMvpInfer.mvp_orc} {ft : NestedMvpCompile.mvp_ftab} {hxf : NestedMvpIContainer.mvp_hxf}.
Context {cf : checker_flags} (univs : ContextSet.t) (retro : Retroknowledge.t)
  (rest : global_declarations) (kn : kername) (X : mutual_inductive_body) (g0 : genv) (caps : nat -> nat).
Context {hup : NestedMvpInfer.mvp_up_sound univs.2}.
Context {hpxs : NestedMvpIContainer.mvp_px_sound hxf}.
Let tg := mvp_target_name rest kn.
Let md := mvp_np_md X.
Let gsrc := mvp_np_gs X.
Context (hok : mvp_np_okbw X = true).
Context (mt : mutual_inductive_body)
  (mt_params : mt.(ind_params) = nested_binders_context (mvp_params md))
  (mt_npars : mt.(ind_npars) = #|md.(ind_params)|)
  (mt_univ : mt.(ind_universes) = md.(ind_universes)).
Context (ik keys : list mvp_key) (tbl : NestedMvpShare.mvp_ctab) (Tf : mvp_btab)
  (eik : ik = mvp_inner_keys_ix rest kn tg md) (ekeys : keys = mvp_keys_k_ix rest kn tg md ik)
  (born_mt_orig : forall j b, nth_error md.(ind_bodies) j = Some b ->
     nth_error mt.(ind_bodies) j = Some (born_bv tg rest kn md ik keys tbl j b)).
Context (btof : nat -> one_inductive_body)
  (hbtof : forall j b, nth_error md.(ind_bodies) j = Some b -> btof j = born_bv tg rest kn md ik keys tbl j b).
Let gt := block_step g0 tg mt.
Let Σt := mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro.
Let Σr := mk_global_env univs rest retro.
Let Σc := mk_global_env univs ((kn, InductiveDecl X) :: rest) retro.
Let wv v := subst_instance_valuation [] v.
Context (modeled : realized_env_model Σt gt)
  (wfr : wf Σr) (modeled0 : realized_env_model Σr g0)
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


Context (md' md1 : mutual_inductive_body) (ncs : list (term * NestedMvpNorm.mvp_nc))
  (hu : on_global_univs univs) (hrest : on_global_decls (lift_typing typing) univs retro rest)
  (hud : on_udecl univs md'.(ind_universes))
  (hon : on_inductive (lift_typing typing) (mk_global_env univs rest retro, md'.(ind_universes)) kn md')
  (hnc : mvp_nocase_block kn md') (hz : mvp_zeta_block kn md' = Some md1)
  (hn : mvp_norm_block_g mvp_nfl_on (mvp_norm_lk rest kn md1) ncs kn md1 = Some X)
  (ne : md'.(ind_bodies) <> []) (mono' : md'.(ind_universes) = Monomorphic_ctx) (hnov' : md'.(ind_variance) = None)
  (cl1 : closedu_mindb md1)
  (clA : forall i b, nth_error md'.(ind_bodies) i = Some b ->
     ind_closed (declared_name (mk_global_env univs ((kn, InductiveDecl md') :: rest) retro)) md' b)
  (cl1' : forall i b, nth_error md1.(ind_bodies) i = Some b ->
     ind_closed (declared_name (mk_global_env univs ((kn, InductiveDecl md1) :: rest) retro)) md1 b)
  (clo : mvp_closedb (declared_name Σc) X).

(** Run 236: the born group of the step (joint recursor, fold component).
    The key data are those of [BornDen.born_fam_realization_kb]; the field
    holds of any genv that agrees with [gt] on the container names and
    gives the born name its [tau_ind] interpretation. *)
Let bK := BornDen.born_K Tf.
Let bkc (k : bK) := (BornDen.born_key_of Tf dk k).1.1.
Let buc (k : bK) := (BornDen.born_key_of Tf dk k).1.2.
Let bcapTs := BornDen.born_kcapTs Tf dk kpm.
Let bKf (v : valuation) (ut : Instance.t) (Bs : list ZFSet) :=
  born_fam_Kf gt tg mt caps v ut Bs bK (BornDen.born_kkey Tf dk kpm) bcapTs.
Let badm (v : valuation) (ut : Instance.t) := born_fam_adm gt v ut bK bcapTs.

Lemma born_np_kc_declared k : declared_name Σr (bkc k).
Proof.
  have hc := BornDen.born_kok_cont Σt tg mt rest md Tf mt_npars xokf nokf (repeat ∅ mt.(ind_npars))
    (repeat_length _ _) rdf rdok dk kpm rk hokb k.
  move: hc. rw /mvp_container /bkc.
  destruct (lookup_global rest (BornDen.born_key_of Tf dk k).1.1) as [[|c]|] eqn:hl; try discriminate.
  intros _. exact (declared_name_In Σr _ _ (lookup_global_Some_if_In _ _ _ hl)).
Qed.

Lemma born_np_kc_neq k : ((bkc k) == kn) = false.
Proof.
  have ne' := declared_name_fresh univs retro kn rest (bkc k) fkn (born_np_kc_declared k).
  case: (eqb_spec (bkc k) kn) => [e|//]. contradiction.
Qed.

Lemma born_np_group_field (g : genv) :
  (forall j u v a, j < #|md'.(ind_bodies)| -> g.(g_ind) (mkInd kn j) u v a = tau_ind gt tg mt caps j u v a) ->
  (forall k b u v a, g.(g_ind) (mkInd (bkc k) b) u v a = gt.(g_ind) (mkInd (bkc k) b) u v a) ->
  born_group_field Σt kn gt tg mt caps #|md'.(ind_bodies)| bK bkc buc (BornDen.born_kcopies rest md Tf dk) bKf badm g.
Proof.
  intros al ak. split.
  - intros j u v a hj. rw (al j u v a hj). exact (eqS_refl _).
  - intros φ ut v hci hv Bs Bsl fit k cs b j Is ad hc.
    have eu : ind_universes mt = Monomorphic_ctx :=
      eq_trans mt_univ (eq_trans (mvp_np_md_universes X) mono).
    have ut0 := born_np_mono_inst _ _ ut eu hci.
    destruct ut as [|? ?]; [|discriminate].
    have hgt : genv_ok gt := rm_ok _ _ modeled.
    have dt : declared_minductive Σt tg mt.
    { rw /declared_minductive /lookup_env /=; now left. }
    have utl : #|@nil Level.t| = #|abstract_instance mt.(ind_universes)| by rw eu.
    have instt : consistent_instance_ext (Σt, φ) mt.(ind_universes) [] by rw eu.
    have hl : #|Bs| = #|md.(ind_params)| by rw -mt_npars; exact Bsl.
    have hkb := BornDen.born_fam_realization_kb (Σ0 := Σr) (hup := hup) Σt wfr eq_refl gt hgt tg mt caps nopi sht blk modeled dt φ instt
      v hv rest md Tf mt_npars hnd xokf nokf Bs Bsl fit (hk_xok φ v hv) (hk_nok φ v hv Bs hl fit) hk_decl hcu (hk_inst φ)
      hk_free (Pk φ) (hk_pnb φ) (hk_pm φ v hv Bs hl fit) (hk_args φ) hk_caps rdf rdok dk kpm rk utl hokb hrdok
      k cs b j Is ad hc.
    rw /kcont /iblock_original (ak k b). exact hkb.
Qed.

Definition born_np_group (g : genv)
  (al : forall j u v a, j < #|md'.(ind_bodies)| -> g.(g_ind) (mkInd kn j) u v a = tau_ind gt tg mt caps j u v a)
  (ak : forall k b u v a, g.(g_ind) (mkInd (bkc k) b) u v a = gt.(g_ind) (mkInd (bkc k) b) u v a) :
  born_group (fun c => (kn == c) || declared_name Σr c) g.
Proof.
  pose Bs0 := repeat ∅ mt.(ind_npars).
  pose fk := BornDen.born_kok_facts Σt tg mt rest md Tf mt_npars xokf nokf Bs0 (repeat_length _ _) rdf rdok dk kpm rk hokb.
  refine {| bgr_Σ := Σt; bgr_kn := kn; bgr_gt := gt; bgr_tg := tg; bgr_mt := mt; bgr_caps := caps;
    bgr_nb := #|md'.(ind_bodies)|; bgr_K := bK; bgr_kc := bkc; bgr_cmd := BornDen.born_kcmd rest md Tf;
    bgr_selc := fun _ => xpredT; bgr_uc := buc; bgr_copies := BornDen.born_kcopies rest md Tf dk;
    bgr_m := fun k => #|bcapTs k|; bgr_Kf := bKf; bgr_adm := badm;
    bgr_field := born_np_group_field g al ak |}.
  - intros k. exact (let (a, _, _) := fk k in a).
  - intros k b j hb. rw /bcapTs BornDen.born_kcapTs_length.
    exact (hk_caps _ _ b j (BornDen.born_key_of_in Tf dk k)
      (BornDen.born_kok_cont Σt tg mt rest md Tf mt_npars xokf nokf Bs0 (repeat_length _ _) rdf rdok dk kpm rk hokb k) hb).
  - intros v ut k cs ad. exact (born_fam_adm_length gt v ut bK bcapTs k cs ad).
  - split; [rw eqb_refl; reflexivity|].
    intros k. apply/orP. right. exact (born_np_kc_declared k).
Defined.

Theorem born_np_kbxg :
  ∑ g' : genv, realized_env_model
    (mk_global_env univs ((kn, InductiveDecl md') :: (tg, InductiveDecl mt) :: rest) retro) g' ×
    born_aliasg g0 g' kn tg mt #|md'.(ind_bodies)| Σr.
Proof.
  have hg0 : genv_ok g0 := rm_ok _ _ modeled0.
  have hgt : genv_ok gt := rm_ok _ _ modeled.
  have tgof : genv_target_of tg g0 gt := block_step_target_of g0 tg mt.
  have HB := @born_np_HB orc hxf cf univs retro rest kn X g0 gt caps hup hok mt mt_params mt_npars mt_univ
    ik keys tbl Tf eik ekeys born_mt_orig btof hbtof modeled hg0 hgt tgof wfr modeled0 fkn sht mono nopi ci fok bnd idx
    pnoc gnoc cls clt nop udecl hnov hsort src_asm bnone bnoc hw0 blk wd hold hcok hccl hdeps hd1 hcu
    xokf nokf rdf rdok dk rk hnd kpm hkpm hokb hrdok hk_xok hk_nok hk_decl hk_inst hk_free Pk hk_pnb hk_pm hk_args hk_caps clo.
  destruct HB as [g2 [R2 [[ag2] al]]].
  pose gb := genv_over kn (zeta_genv g2 kn md') gt.
  have aleq : forall j u v a, j < #|md'.(ind_bodies)| -> gb.(g_ind) (mkInd kn j) u v a = tau_ind gt tg mt caps j u v a.
  { intros j u v a hj. cbn. rw eqb_refl. apply al. rw (born_zn_length _ _ _ _ _ _ _ hz hn). exact hj. }
  have akeq : forall k b u v a, gb.(g_ind) (mkInd (bkc k) b) u v a = gt.(g_ind) (mkInd (bkc k) b) u v a.
  { intros k b u v a. cbn. rw (born_np_kc_neq k). reflexivity. }
  exists gb. split.
  - exact (born_kbx_insert univs retro rest kn md' md1 X mt ncs g0 hu hrest fkn hud hon hnc hz hn ne mono' hnov'
      cl1 cls clA cl1' modeled0 modeled g2 R2 ag2).
  - split; [|split].
    + exists gt, caps. split; [constructor; exact (genv_over_off kn _ gt)|]. exact aleq.
    + constructor. intros ind u v a h.
      have e1 : (inductive_mind ind == kn) = false.
      { move/andP: h => [h1 _]. destruct (eqb_spec (inductive_mind ind) kn) as [e|]; [|reflexivity]. move: h1. rw e eqb_refl. discriminate. }
      have e2 : (inductive_mind ind == tg) = false.
      { move/andP: h => [_ h2]. destruct (eqb_spec (inductive_mind ind) tg) as [e|]; [|reflexivity]. move: h2. rw e eqb_refl. discriminate. }
      cbn. rw e1 /ind_of e2. exact (eqS_refl _).
    + exact (born_np_group gb aleq akeq).
Qed.

Theorem born_np_kbx :
  ∑ g' : genv, realized_env_model
    (mk_global_env univs ((kn, InductiveDecl md') :: (tg, InductiveDecl mt) :: rest) retro) g' ×
    born_alias g' kn tg mt #|md'.(ind_bodies)|.
Proof.
  destruct born_np_kbxg as [gb [R a]]. exists gb. exact (R, a.1).
Qed.

End BornKbxNp.
End ModelNestedBornKbxNp.
