(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require Equations.Prop.Equations Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia.
Require MetaRocq.SetModel.Core.SetTheory MetaRocq.SetModel.Core.SetLogic MetaRocq.Utils.utils MetaRocq.Common.config.
Require MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping.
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
Require MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornOrc MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKargs.
Require MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornCert MetaRocq.SetModel.Nested.Pipeline.ModelNestedBetaInst.

Module ModelNestedBornWf.
Import Equations.Prop.Equations.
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
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornOrc MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKargs MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornCert MetaRocq.SetModel.Nested.Pipeline.ModelNestedBetaInst.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKargs.ModelNestedBornCaps MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornCert.ModelNestedBornArgs.
Set Default Goal Selector "!".

(** * Run 144 (T3): the wf/shape premises of [born_kkbx_cert_wfs] from
    decidable checks.  [iblock_shape] of the born target, [hw0], the
    closedness facts [clA]/[cl1'], the level facts [hue]/[hL]/[hue2] and
    the pass equations [hX]/[hz] are all read off one boolean
    [born_wfb]; only [wf] of the step environment and the gate remain.
    New content only. *)

Definition born_shapeb (md : mutual_inductive_body) : bool :=
  (#|md.(ind_params)| =? md.(ind_npars)) && forallb is_assumption md.(ind_params) &&
  forallb (fun b => negb (Sort.is_propositional b.(ind_sort)) &&
    forallb (fun c => forallb is_assumption c.(cstr_args)) b.(ind_ctors)) md.(ind_bodies).

Definition born_ueb (ue : option LevelSet.t) (G : LevelSet.t) : bool :=
  match ue with None => true | Some L => LevelSet.subset L G end.

Module ModelNestedBornWf (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornCert.ModelNestedBornCert Z C.
Import FX FX.BX FX.BX.BF FX.BX.BF.KE FX.BX.BF.KE.KM FX.BX.BF.KE.KM.E FX.BX.BF.KE.KM.E.L FX.BX.BF.KE.KM.E.TauSource.
Import FX.BX.BF.KE.KM.E.TauCorrNp.

Definition born_closedb (P : kername -> bool) (md : mutual_inductive_body) : bool :=
  forallb (ind_closedb P md) md.(ind_bodies).

Definition born_hw0b (kn : kername) (md : mutual_inductive_body) : bool :=
  forallb (fun b => forallb (fun c =>
    forallb (fun d => wfmi (fun c => negb (kn == c)) d.(decl_type)) c.(cstr_args) &&
    forallb (wfmi (fun c => negb (kn == c))) c.(cstr_indices)) b.(ind_ctors)) md.(ind_bodies).


Lemma born_shapeb_spec md sel : born_shapeb md = true -> iblock_shape md sel.
Proof.
  rw /born_shapeb => /andP [/andP [/Nat.eqb_eq hc hp] /forallb_forall hb]. split; [exact hc| |].
  { exact (is_assumption_context _ hp). }
  intros b body hfound. move: (hb body (nth_error_In _ _ hfound)) => /andP [hs /forallb_forall hcs].
  split; [by destruct (Sort.is_propositional (ind_sort body))|].
  intros k cd hk _. move: (hcs cd (nth_error_In _ _ hk)) => /forallb_forall ha.
  apply Forall_forall => d /In_rev hd. rw List.rev_involutive in hd. move: (ha d hd). rw /is_assumption. by destruct (decl_body d).
Qed.

Lemma born_hw0b_spec kn md : born_hw0b kn md = true -> forall j b', nth_error md.(ind_bodies) j = Some b' ->
  Forall (fun c => Forall (fun d => wfmi (fun c => negb (kn == c)) d.(decl_type)) (List.rev c.(cstr_args)) /\
    forallb (wfmi (fun c => negb (kn == c))) c.(cstr_indices)) b'.(ind_ctors).
Proof.
  rw /born_hw0b => /forallb_forall h j b' hj. move: (h b' (nth_error_In _ _ hj)) => /forallb_forall hc.
  apply Forall_forall => c hin. move: (hc c hin) => /andP [/forallb_forall ha hi]. split; [|exact hi].
  apply Forall_forall => d /In_rev hd. rw List.rev_involutive in hd. exact (ha d hd).
Qed.

Lemma born_closedb_spec P md : born_closedb P md = true ->
  forall i b, nth_error md.(ind_bodies) i = Some b -> ind_closed P md b.
Proof.
  rw /born_closedb => /forallb_forall h i b hb. exact (ind_closedb_spec P md b (h b (nth_error_In _ _ hb))).
Qed.

Lemma born_ueb_spec ue G : born_ueb ue G = true -> mvp_ue_ok ue G.
Proof. destruct ue as [L|]; cbn; [exact (fun h => proj1 (LevelSet.subset_spec L G) h)|easy]. Qed.

Section BornWf.
Context {orc : NestedMvpInfer.mvp_orc} {hxf : NestedMvpIContainer.mvp_hxf} {cf : checker_flags}.
Context {hpxs : NestedMvpIContainer.mvp_px_sound hxf}.
Context (sb wd : bool)
  (ftf : global_declarations -> kername -> kername -> mutual_inductive_body -> mvp_ftab)
  (ft2f : global_declarations -> kername -> kername -> mutual_inductive_body -> mvp_ftab2)
  (Lff : global_declarations -> kername -> mutual_inductive_body -> mutual_inductive_body -> mvp_btab -> LevelSet.t).
Context (univs : ContextSet.t) (retro : Retroknowledge.t).
Context {hup : NestedMvpInfer.mvp_up_sound univs.2}.

(** The decidable certificate check: the pass equations by computation,
    then [born_cert_xbs] and the wf/shape/level facts, lazily. *)
Definition born_wfbt (tuf : born_tsel) (csel asel psel : bool) (rest : global_declarations) (kn : kername) (md' : mutual_inductive_body)
  (ue : option LevelSet.t) (L : LevelSet.t) (rdf : mvp_key -> nat -> term -> term) (dk : mvp_key)
  (rk : nat -> nat) : bool :=
  match mvp_born_pre_env_upa rest kn md', mvp_zeta_block kn md' with
  | Some X, Some md1 =>
    let md := mvp_np_md X in
    let B := mvp_kkbx_bshare (orc := orc) sb ftf ft2f rest kn md in
    if born_cert_xbt sb ftf ft2f univs retro tuf csel asel psel rest kn md' X md1 ue L rdf dk rk then
    if born_shapeb B.(bsh_mt) then if born_hw0b kn md then
    if born_closedb (declared_name (mk_global_env univs ((kn, InductiveDecl md') :: rest) retro)) md' then
    if born_closedb (declared_name (mk_global_env univs ((kn, InductiveDecl md1) :: rest) retro)) md1 then
    if born_ueb ue (global_levels univs) then if LevelSet.subset L (global_levels univs) then
      LevelSet.subset (Lff rest kn md' md B.(bsh_T)) (global_ext_levels (mk_global_env univs rest retro, md.(ind_universes)))
    else false else false else false else false else false else false else false
  | _, _ => false
  end.

(** The per-step certificate from the gate, [born_wfb] and [wf] of the
    step environment. *)
Definition born_kkbx_cert_bt {ft : mvp_ftab} (tuf : born_tsel) (csel asel psel : bool) (rest : global_declarations) (kn : kername)
  (md' : mutual_inductive_body) (ue : option LevelSet.t) (L : LevelSet.t) (rdf : mvp_key -> nat -> term -> term)
  (dk : mvp_key) (rk : nat -> nat)
  (hgate : mvp_kkbx_born_okb (orc := orc) (cf := cf) sb wd ftf ft2f Lff univs retro rest kn md' = true)
  (hb : born_wfbt tuf csel asel psel rest kn md' ue L rdf dk rk = true)
  (wk : wf (mk_global_env univs ((kn, InductiveDecl md') :: rest) retro)) :
  mvp_kkbx_cert (orc := orc) (ft := ft) (cf := cf) sb ftf ft2f Lff univs retro rest kn md'.
Proof.
  move: hb. rw /born_wfbt.
  destruct (mvp_born_pre_env_upa rest kn md') as [X|] eqn:hX; [|discriminate].
  destruct (mvp_zeta_block kn md') as [md1|] eqn:hz; [|discriminate]. cbv zeta.
  destruct (born_cert_xbt _ _ _ _ _ tuf csel asel psel rest kn md' X md1 ue L rdf dk rk) eqn:hxb; [|discriminate].
  destruct (born_shapeb _) eqn:hsh; [|discriminate].
  destruct (born_hw0b kn _) eqn:hw; [|discriminate].
  destruct (born_closedb _ md') eqn:hcA; [|discriminate].
  destruct (born_closedb _ md1) eqn:hc1; [|discriminate].
  destruct (born_ueb ue _) eqn:hue; [|discriminate].
  destruct (LevelSet.subset L _) eqn:hL; [|discriminate]. intros hue2.
  exact (born_kkbx_cert_wft (hup := hup) sb wd ftf ft2f Lff univs retro (ft := ft) tuf csel asel psel rest kn md' X md1 hX hz ue L rdf dk rk hgate hxb
    (proj1 (LevelSet.subset_spec _ _) hue2) wk (born_shapeb_spec _ xpredT hsh) (born_ueb_spec _ _ hue)
    (proj1 (LevelSet.subset_spec _ _) hL) (born_hw0b_spec _ _ hw) (born_closedb_spec _ _ hcA) (born_closedb_spec _ _ hc1)).
Defined.

(** Run 236: with the joint component ([born_aliasg]). *)
Definition born_kkbx_cert_btg {ft : mvp_ftab} (tuf : born_tsel) (csel asel psel : bool) (rest : global_declarations) (kn : kername)
  (md' : mutual_inductive_body) (ue : option LevelSet.t) (L : LevelSet.t) (rdf : mvp_key -> nat -> term -> term)
  (dk : mvp_key) (rk : nat -> nat)
  (hgate : mvp_kkbx_born_okb (orc := orc) (cf := cf) sb wd ftf ft2f Lff univs retro rest kn md' = true)
  (hb : born_wfbt tuf csel asel psel rest kn md' ue L rdf dk rk = true)
  (wk : wf (mk_global_env univs ((kn, InductiveDecl md') :: rest) retro)) :
  mvp_kkbx_certg (orc := orc) (ft := ft) (cf := cf) sb ftf ft2f Lff univs retro rest kn md'.
Proof.
  move: hb. rw /born_wfbt.
  destruct (mvp_born_pre_env_upa rest kn md') as [X|] eqn:hX; [|discriminate].
  destruct (mvp_zeta_block kn md') as [md1|] eqn:hz; [|discriminate]. cbv zeta.
  destruct (born_cert_xbt _ _ _ _ _ tuf csel asel psel rest kn md' X md1 ue L rdf dk rk) eqn:hxb; [|discriminate].
  destruct (born_shapeb _) eqn:hsh; [|discriminate].
  destruct (born_hw0b kn _) eqn:hw; [|discriminate].
  destruct (born_closedb _ md') eqn:hcA; [|discriminate].
  destruct (born_closedb _ md1) eqn:hc1; [|discriminate].
  destruct (born_ueb ue _) eqn:hue; [|discriminate].
  destruct (LevelSet.subset L _) eqn:hL; [|discriminate]. intros hue2.
  exact (born_kkbx_cert_wftg (hup := hup) sb wd ftf ft2f Lff univs retro (ft := ft) tuf csel asel psel rest kn md' X md1 hX hz ue L rdf dk rk hgate hxb
    (proj1 (LevelSet.subset_spec _ _) hue2) wk (born_shapeb_spec _ xpredT hsh) (born_ueb_spec _ _ hue)
    (proj1 (LevelSet.subset_spec _ _) hL) (born_hw0b_spec _ _ hw) (born_closedb_spec _ _ hcA) (born_closedb_spec _ _ hc1)).
Defined.

(** Run 147: the old names, at the gate's born table. *)
Definition born_wfb := born_wfbt None.
Definition born_kkbx_cert_b {ft : mvp_ftab} := @born_kkbx_cert_bt ft None.

End BornWf.
End ModelNestedBornWf.
End ModelNestedBornWf.

(* ---- run 212: host file ModelNestedBornEnv.v ---- *)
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
From MetaRocq.SetModel Require Import ModelNestedBornOrc ModelNestedBornKargs ModelNestedBornCert ModelNestedBetaInst.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKargs.ModelNestedBornCaps MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornCert.ModelNestedBornArgs.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard.
From MetaRocq.SetModel Require NestedMvpNorm.
From MetaRocq.SetModel Require Import ConsistencySpec.
From MetaRocq.SetModel Require Import NestedMvpBornRank NestedMvpMutualizeK NestedMvpMutualizeKK NestedMvpMutualizeKLast NestedMvpMutualizeKKEnv.
From MetaRocq.SetModel Require Import NestedMvpMutualizeKKeptP NestedMvpMutualizePos ModelNestedGenv ModelNestedKKBorn NestedMvpNpOnInd.
Import ModelNestedBornEnv.ModelNestedBornWf.
Set Default Goal Selector "!".

(** * Run 147 (L8): the born arm of the environment checker

    An environment [(kn, md) :: base] whose prefix [base] is accepted by
    the gate [mvp_env_okb_n] and whose newest block is a container that
    the born route accepts (the fold of [mvp_mutualize_kkbx] at
    [cs := [kn]], with no replaced block below it).  The born certificate
    is [born_wfbt] at a table function [tu] given as a parameter: the
    soundness holds for any table that passes the decidable checks.  The
    conclusion is a model of the born top [(kn, md) :: (tg, mt) :: base],
    an extension of the environment, which gives consistency by weakening.
    New content only. *)

Module ModelNestedBornEnv (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornWf.ModelNestedBornWf Z C.
Import FX FX.BX FX.BX.BF FX.BX.BF.KE FX.BX.BF.KE.KM FX.BX.BF.KE.KM.E FX.BX.BF.KE.KM.E.L.

(** Inserting a fresh declaration under the newest one is an extension. *)
Lemma born_top_extends univs retro base kn dc tg dt :
  kn <> tg ->
  extends (mk_global_env univs ((kn, dc) :: base) retro) (mk_global_env univs ((kn, dc) :: (tg, dt) :: base) retro).
Proof.
  intros ne. have [h1 _ h3] := extends_refl (mk_global_env univs ((kn, dc) :: base) retro).
  split; [exact h1| |exact h3].
  intros c. rw /lookup_envs /=.
  destruct (c == kn) eqn:hk; destruct (c == tg) eqn:ht.
  - exfalso. apply ne. apply eqb_eq in hk. apply eqb_eq in ht. subst. reflexivity.
  - by exists [].
  - by exists [dt].
  - by exists [].
Qed.

Section BornEnv.
Context {orc : mvp_orc} {hxf : mvp_hxf} {cf : checker_flags} {hpxs : mvp_px_sound hxf} {ft : mvp_ftab}.
Context (ncs : list (term × NestedMvpNorm.mvp_nc)) (sb wd : bool)
  (ftf : global_declarations -> kername -> kername -> mutual_inductive_body -> mvp_ftab)
  (ft2f : global_declarations -> kername -> kername -> mutual_inductive_body -> mvp_ftab2)
  (Lff : global_declarations -> kername -> mutual_inductive_body -> mutual_inductive_body -> mvp_btab -> LevelSet.t)
  (tu : global_declarations -> kername -> mutual_inductive_body -> mvp_btab).
Context (univs : ContextSet.t) (retro : Retroknowledge.t).
Context {hup : mvp_up_sound univs.2}.

(** The certificate arguments, read off the step (as in Probe146a).
    Run 187: generalised over the capture permutation selector [psel]
    ([born_kpms]). *)
Definition born_arm_certbp (psel : bool) (d' : global_declarations) (kn : kername) (md' : mutual_inductive_body) : bool :=
  match mvp_born_pre_env_upa d' kn md' with
  | Some X =>
    let md2 := mvp_np_md X in
    let tg := mvp_target_name d' kn in
    let B := mvp_kkbx_bshare (orc := orc) sb ftf ft2f d' kn md2 in
    let T := tu d' kn md2 in
    let Lv := Lff d' kn md' md2 B.(bsh_T) in
    let R := mvp_brank d' tg #|md2.(ind_bodies)| B.(bsh_mt) T in
    let rdf := fun k q tc => mvp_born_red_b2 (orc := orc) (ft := ftf d' kn tg md2) (ft2 := ft2f d' kn tg md2) d' tg sb k q tc in
    match mvp_bkeys T with
    | [] => false
    | dk :: _ =>
      born_wfbt sb ftf ft2f Lff univs retro (Some tu) true true psel d' kn md' (Some Lv) Lv rdf dk
        (fun n => mvp_brk R (nth n (mvp_bkeys T) dk))
    end
  | None => false
  end.

(** Run 187: the run 186 certificate, frozen (identity capture
    permutation), and the certificate with run 166's capture permutation
    [born_kperm] as a lazy new arm. *)
Definition born_arm_certb_r186 (d' : global_declarations) (kn : kername) (md' : mutual_inductive_body) : bool :=
  born_arm_certbp false d' kn md'.

Definition born_arm_certb (d' : global_declarations) (kn : kername) (md' : mutual_inductive_body) : bool :=
  if born_arm_certb_r186 d' kn md' then true else born_arm_certbp true d' kn md'.

Lemma born_arm_certb_ex d' kn md' :
  born_arm_certb d' kn md' = true -> sig (fun psel : bool => born_arm_certbp psel d' kn md' = true).
Proof.
  rw /born_arm_certb /born_arm_certb_r186.
  case h: (born_arm_certbp false d' kn md') => hb; [exists false; exact h|exists true; exact hb].
Qed.

(** Run 151: the born step on one block over a base (the gate half and
    the certificate), without a check of the base. *)
Definition born_step_b (base : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  if mvp_kkbx_born_okb (orc := orc) (cf := cf) sb wd ftf ft2f Lff univs retro base kn md then
    born_arm_certb base kn md
  else false.

(** The born arm, lazily. *)
Definition born_arm_b (decls : global_declarations) : bool :=
  match decls with
  | (kn, InductiveDecl md) :: base =>
    if mvp_env_okb_n ncs base then born_step_b base kn md else false
  | _ => false
  end.

#[local] Instance born_env_true_pst : @PositivityStable mvp_true_pc.
Proof. constructor; intros; exact tt. Qed.
#[local] Instance born_env_true_npos : MvpNpPos mvp_true_pc := fun _ _ _ _ => tt.

(** L8 (run 151: over any model [g] of the base): the born top of a
    block accepted by the born step is well formed (at [mvp_true_pc]) and
    has a model.  The top is the source block itself (no renaming: the
    base has no replaced block), so its well-formedness is that of the
    source ([mvp_kkbx_born_core] directly, without the kept check of the
    fold, which does not apply to a replaced block).  Run 169: the model
    carries the alias of the step ([born_alias]). *)
(** Run 236: with the joint component ([born_aliasg]). *)
Theorem born_step_modelg kn md base (g0 : genv) :
  let decls := (kn, InductiveDecl md) :: base in
  let tg := mvp_target_name base kn in
  let mt := mvp_kkbx_block (orc := orc) sb ftf ft2f base kn md in
  let top := (kn, InductiveDecl md) :: (tg, InductiveDecl mt) :: base in
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs decls retro) ->
  realized_env_model (mk_global_env univs base retro) g0 ->
  born_step_b base kn md = true ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs top retro) ×
  ∑ g : genv, realized_env_model (mk_global_env univs top retro) g × born_aliasg g0 g kn tg mt #|md.(ind_bodies)| (mk_global_env univs base retro).
Proof.
  intros decls tg mt top wfs Rb. rw /born_step_b.
  case hgate: (mvp_kkbx_born_okb (orc := orc) (cf := cf) sb wd ftf ft2f Lff univs retro base kn md); [|discriminate].
  move=> hc. destruct (born_arm_certb_ex base kn md hc) as [psel hp]. move: hp. rw /born_arm_certbp.
  case hX: (mvp_born_pre_env_upa base kn md) => [X|]; [|discriminate].
  cbv zeta. case: (mvp_bkeys _) => [|dk ks]; [discriminate|]. intros hb.
  have c := born_kkbx_cert_btg (hup := hup) (hpxs := hpxs) sb wd ftf ft2f Lff univs retro (ft := ft) (Some tu) true true psel
    base kn md _ _ _ _ _ hgate hb wfs.
  have wfb := mvp_kk_wf_tail univs retro _ _ wfs.
  have wT : wf (positivity_criterion := mvp_true_pc) (mk_global_env univs decls retro)
    := wf_production_transfer mvp_true_pc_accepts _ wfs.
  have [wft [g' Rg']] := mvp_kkbx_born_coreg (orc := orc) (ft := ft) (hxf := hxf) (cf := cf) sb wd ftf ft2f Lff
    (pcd := mvp_true_pc) (pstd := born_env_true_pst) (hnposd := born_env_true_npos) (hpxs := hpxs) (hup := hup)
    univs retro base kn md _ wfb wT Rb hgate c.
  have ne : kn <> tg by (intros e'; exact (mvp_target_name_neq base kn (eq_sym e'))).
  split.
  - exact (mvp_kkb_top_wf (pc := pcuic_positivity_criterion) (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable)
      univs retro base kn _ tg _ ne wfs wft).
  - exists g'. exact Rg'.
Qed.

Theorem born_step_model kn md base (g : genv) :
  let decls := (kn, InductiveDecl md) :: base in
  let tg := mvp_target_name base kn in
  let mt := mvp_kkbx_block (orc := orc) sb ftf ft2f base kn md in
  let top := (kn, InductiveDecl md) :: (tg, InductiveDecl mt) :: base in
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs decls retro) ->
  realized_env_model (mk_global_env univs base retro) g ->
  born_step_b base kn md = true ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs top retro) ×
  ∑ g : genv, realized_env_model (mk_global_env univs top retro) g × born_alias g kn tg mt #|md.(ind_bodies)|.
Proof.
  intros decls tg mt top wfs Rb hb.
  have [w [g' [R a]]] := born_step_modelg kn md base g wfs Rb hb.
  exact (w, existT _ g' (R, a.1)).
Qed.

(** L8: the born arm (the base accepted by [mvp_env_okb_n]). *)
Theorem born_arm_model kn md base :
  let decls := (kn, InductiveDecl md) :: base in
  let tg := mvp_target_name base kn in
  let mt := mvp_kkbx_block (orc := orc) sb ftf ft2f base kn md in
  let top := (kn, InductiveDecl md) :: (tg, InductiveDecl mt) :: base in
  retro = Retroknowledge.empty ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs decls retro) ->
  axiom_free (mk_global_env univs decls retro) ->
  born_arm_b decls = true ->
  wf (positivity_criterion := mvp_true_pc) (mk_global_env univs top retro) ×
  ∑ g : genv, realized_env_model (mk_global_env univs top retro) g.
Proof.
  intros decls tg mt top hretro wfs haf. rw /decls /born_arm_b.
  case hokb: (mvp_env_okb_n ncs base); [|discriminate]. intros hb.
  have wfb := mvp_kk_wf_tail univs retro _ _ wfs.
  have [hafb _] := mvp_kk_axf_tail univs retro _ _ haf.
  have Rb : realized_env_model (mk_global_env univs base retro) (genv_checked_n ncs base).
  { destruct wfb as [[hu] hd]. exact (nested_env_model_n ncs univs retro base (hup := hup) hretro hu hd hafb hokb). }
  have [w [g [R _]]] := born_step_model kn md base _ wfs Rb hb.
  exact (wf_production_transfer mvp_true_pc_accepts _ w, existT _ g R).
Qed.

(** Consistency, in the shape of [checked_consistency_gen_n]: typing in
    the source environment is weakened to the born top, whose model gives
    the contradiction (the proof of [realized_consistency], with the
    well-formedness witness taken from the source). *)
Theorem born_arm_consistency decls φ na s t :
  retro = Retroknowledge.empty ->
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker
    (mk_global_env univs decls retro, φ) ->
  axiom_free (mk_global_env univs decls retro) -> born_arm_b decls = true ->
  Sort.is_propositional s = true ->
  @typing cf structural_guard_checker (mk_global_env univs decls retro, φ) [] t
    (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False.
Proof.
  intros hr [wfs legal] haf hb propositional typed.
  destruct decls as [|[kn [cb|md]] base]; try discriminate.
  have [wfT [g Rg]] := born_arm_model kn md base hr wfs haf hb.
  have typed' := weakening_env_typing (positivity_criterion := mvp_true_pc) _ _ _ _ typed _ wfT
    (born_top_extends univs retro base kn _ _ _ (fun e => mvp_target_name_neq base kn (eq_sym e))).
  specialize (typed' PCUICStructuralGuardCorrect.structural_guard_checker_correct). cbn in typed'.
  destruct (realized_sound_in _ g φ _ Rg wfs eq_refl) as [sound conversion].
  destruct (sound [] _ _ typed') as [_ [semantic]].
  destruct legal as [[_ [_ [v valid]]]].
  have member := semantic v (fun _ => ∅) valid ttS. cbn in member. rw propositional in member.
  assert (empty_sort : ∅ ∈ interp_sort v s).
  { rw interp_sort_prop; [exact propositional|]. apply empty_in_power. }
  have contradiction := propPi_app _ _ _ ∅ member empty_sort. cbn in contradiction.
  destruct (ZFinempty _ contradiction).
Qed.

End BornEnv.
(** * Run 154: the certificate with its shared data computed once

    [born_arm_certb] recomputed the step tables: the closures [rdf] (of the
    arm) and [no] (of [born_cert_xbt]) evaluated [ftf]/[ft2f] at every
    call (16 and 17 calls on convSpec0), and the born data
    [mvp_kkbx_bshare] and the pass [mvp_born_pre_env_upa] were rebuilt by
    [born_wfbt], [born_cert_xbt] and [born_kargsb(_ar)].  The [_s]
    versions below take the tables, the born data and the pass as
    arguments; each is the old check at the old arguments
    ([born_*_s_eq]), so every theorem about [born_arm_certb] applies to
    [born_arm_certb_s] unchanged.  New content only. *)
Section BornShare.
Context {orc : mvp_orc} {hxf : mvp_hxf} {cf : checker_flags}.
Context (sb : bool)
  (ftf : global_declarations -> kername -> kername -> mutual_inductive_body -> mvp_ftab)
  (ft2f : global_declarations -> kername -> kername -> mutual_inductive_body -> mvp_ftab2)
  (Lff : global_declarations -> kername -> mutual_inductive_body -> mutual_inductive_body -> mvp_btab -> LevelSet.t)
  (tu : global_declarations -> kername -> mutual_inductive_body -> mvp_btab).
Context (univs : ContextSet.t) (retro : Retroknowledge.t).

Definition born_kargsb_s (rest : global_declarations) (tg : kername) (md mt : mutual_inductive_body)
  (L : LevelSet.t) (T : mvp_btab) : bool :=
  forallb (fun k => match mvp_container rest k with
    | Some cmd => forallb is_assumption cmd.(ind_params) &&
        (if mvp_args_capb_mt None rest tg md mt (mvp_bcaps T k) k cmd then true
         else mvp_args_capb_mt (Some L) rest tg md mt (mvp_bcaps T k) k cmd)
    | None => true end) (mvp_bkeys T).

Definition born_kargsb_ar_s (rest : global_declarations) (kn tg : kername) (md mt : mutual_inductive_body)
  (L : LevelSet.t) (T : mvp_btab) : bool :=
  born_kargsb_s rest tg md mt L T || forallb (fun k => match mvp_container rest k with
    | Some cmd => born_kargs_arb (Some L) rest kn tg md mt (mvp_bcaps T k) k cmd
    | None => true end) (mvp_bkeys T).

Definition born_cert_xbt_s (FT : mvp_ftab) (B : mvp_bshared) (T : mvp_btab) (csel asel psel : bool)
  (rest : global_declarations) (kn : kername) (md' X md1 : mutual_inductive_body)
  (ue : option LevelSet.t) (L : LevelSet.t) (rdf : mvp_key -> nat -> term -> term) (dk : mvp_key)
  (rk : nat -> nat) : bool :=
  let md := mvp_np_md X in
  let tg := mvp_target_name rest kn in
  let mt := B.(bsh_mt) in
  let xo := fun _ : mvp_key => born_xos csel ue rest in
  let no := fun _ : mvp_key => born_nosw FT rest tg md csel ue in
  let noocc := fun d : context_decl => no_ind_occ kn d.(decl_type) && no_ind_occ tg d.(decl_type) in
  (match mvp_kkbx_pre rest kn md' with Some md2 => md2 == md | None => false end) &&
  mvp_np_okbw X && closedu_mindb X && no_projsb X && mvp_monomorphicb X &&
  (match X.(ind_variance) with None => true | Some _ => false end) &&
  tau_nopib tg mt xpredT && mvp_fields_okb_g (mvp_iocc_ix rest kn) kn tg md &&
  forallb noocc (mvp_np_gs X) &&
  forallb (fun bj => negb (Sort.is_propositional bj.(ind_sort)) &&
    forallb (fun c => forallb is_assumption c.(cstr_args)) bj.(ind_ctors) &&
    forallb (fun d => negb (isSome d.(decl_body)) && noocc d) bj.(ind_indices)) X.(ind_bodies) &&
  mvp_innerd1_ix rest kn tg md (mvp_inner_keys_ix rest kn tg md) &&
  mvp_closedb (declared_name (mk_global_env univs ((kn, InductiveDecl X) :: rest) retro)) X &&
  mvp_nocase_block kn md' && negb (is_nil md'.(ind_bodies)) && mvp_monomorphicb md' &&
  (match md'.(ind_variance) with None => true | Some _ => false end) && closedu_mindb md1 &&
  (born_kfactsb univs rest kn T && mvp_born_oldkeyb_ix rest kn tg md T) &&
  BornDen.born_keys_okb (mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro) tg mt rest md T xo no rdf (BornDen.born_rdalt (mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro) tg mt T xo no rdf) dk (born_kpms psel rest md mt T B.(bsh_sh).(msh_keys)) (fun k => rk (proj1_sig k)) &&
  (if asel then tclosed (fun c => negb (c == tg)) 0 (ptel mt) && born_kargsb_ar_s rest kn tg md mt L T
   else born_kargsb_s rest tg md mt L T).

Lemma born_cert_xbt_s_eq csel asel psel rest kn md' X md1 ue L rdf dk rk :
  born_cert_xbt (orc := orc) (cf := cf) sb ftf ft2f univs retro (Some tu) csel asel psel rest kn md' X md1 ue L rdf dk rk =
  born_cert_xbt_s (ftf rest kn (mvp_target_name rest kn) (mvp_np_md X))
    (mvp_kkbx_bshare (orc := orc) sb ftf ft2f rest kn (mvp_np_md X)) (tu rest kn (mvp_np_md X))
    csel asel psel rest kn md' X md1 ue L rdf dk rk.
Proof. reflexivity. Qed.

Definition born_wfbt_s (FT : mvp_ftab) (B : mvp_bshared) (T : mvp_btab) (Lm : LevelSet.t) (csel asel psel : bool)
  (rest : global_declarations) (kn : kername) (md' X md1 : mutual_inductive_body)
  (ue : option LevelSet.t) (L : LevelSet.t) (rdf : mvp_key -> nat -> term -> term) (dk : mvp_key)
  (rk : nat -> nat) : bool :=
  let md := mvp_np_md X in
  if born_cert_xbt_s FT B T csel asel psel rest kn md' X md1 ue L rdf dk rk then
  if born_shapeb B.(bsh_mt) then if born_hw0b kn md then
  if born_closedb (declared_name (mk_global_env univs ((kn, InductiveDecl md') :: rest) retro)) md' then
  if born_closedb (declared_name (mk_global_env univs ((kn, InductiveDecl md1) :: rest) retro)) md1 then
  if born_ueb ue (global_levels univs) then if LevelSet.subset L (global_levels univs) then
    LevelSet.subset Lm (global_ext_levels (mk_global_env univs rest retro, md.(ind_universes)))
  else false else false else false else false else false else false else false.

Lemma born_wfbt_s_eq csel asel psel rest kn md' ue L rdf dk rk :
  born_wfbt (orc := orc) (cf := cf) sb ftf ft2f Lff univs retro (Some tu) csel asel psel rest kn md' ue L rdf dk rk =
  match mvp_born_pre_env_upa rest kn md', mvp_zeta_block kn md' with
  | Some X, Some md1 =>
    let md := mvp_np_md X in
    let B := mvp_kkbx_bshare (orc := orc) sb ftf ft2f rest kn md in
    born_wfbt_s (ftf rest kn (mvp_target_name rest kn) md) B (tu rest kn md) (Lff rest kn md' md B.(bsh_T))
      csel asel psel rest kn md' X md1 ue L rdf dk rk
  | _, _ => false
  end.
Proof. reflexivity. Qed.

(** The arm: the pass, the tables [FT]/[FT2], the born data and the
    born table are computed once. *)
Definition born_arm_certb_sp (psel : bool) (d' : global_declarations) (kn : kername) (md' : mutual_inductive_body) : bool :=
  match mvp_born_pre_env_upa d' kn md' with
  | Some X =>
    match mvp_zeta_block kn md' with
    | Some md1 =>
      let md2 := mvp_np_md X in
      let tg := mvp_target_name d' kn in
      let FT := ftf d' kn tg md2 in
      let FT2 := ft2f d' kn tg md2 in
      let B := mvp_bshare_bixk_n3_ix (orc := orc) (ft := FT) (ft2 := FT2) sb d' kn tg md2 in
      let T := tu d' kn md2 in
      let Lv := Lff d' kn md' md2 B.(bsh_T) in
      let R := mvp_brank d' tg #|md2.(ind_bodies)| B.(bsh_mt) T in
      let rdf := fun k q tc => mvp_born_red_b2 (orc := orc) (ft := FT) (ft2 := FT2) d' tg sb k q tc in
      match mvp_bkeys T with
      | [] => false
      | dk :: _ =>
        born_wfbt_s FT B T Lv true true psel d' kn md' X md1 (Some Lv) Lv rdf dk
          (fun n => mvp_brk R (nth n (mvp_bkeys T) dk))
      end
    | None => false
    end
  | None => false
  end.

(** Run 187: the frozen run 186 arm and the lazy capture permutation arm. *)
Definition born_arm_certb_s (d' : global_declarations) (kn : kername) (md' : mutual_inductive_body) : bool :=
  if born_arm_certb_sp false d' kn md' then true else born_arm_certb_sp true d' kn md'.

Lemma born_arm_certbp_s_eq psel d' kn md' :
  born_arm_certbp (orc := orc) (cf := cf) sb ftf ft2f Lff tu univs retro psel d' kn md' = born_arm_certb_sp psel d' kn md'.
Proof.
  rw /born_arm_certbp /born_arm_certb_sp.
  destruct (mvp_born_pre_env_upa d' kn md') as [X|] eqn:hX; [|reflexivity].
  cbv zeta. destruct (mvp_bkeys _) as [|dk ks]; [by destruct (mvp_zeta_block kn md')|].
  rw born_wfbt_s_eq hX. destruct (mvp_zeta_block kn md'); reflexivity.
Qed.

Lemma born_arm_certb_s_eq d' kn md' :
  born_arm_certb (orc := orc) (cf := cf) sb ftf ft2f Lff tu univs retro d' kn md' = born_arm_certb_s d' kn md'.
Proof. rw /born_arm_certb /born_arm_certb_r186 /born_arm_certb_s !born_arm_certbp_s_eq. reflexivity. Qed.
End BornShare.

End ModelNestedBornEnv.
