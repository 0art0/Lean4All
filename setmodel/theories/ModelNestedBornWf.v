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
  rewrite /born_shapeb => /andP [/andP [/Nat.eqb_eq hc hp] /forallb_forall hb]. split; [exact hc| |].
  { exact (is_assumption_context _ hp). }
  intros b body hfound. move: (hb body (nth_error_In _ _ hfound)) => /andP [hs /forallb_forall hcs].
  split; [by destruct (Sort.is_propositional (ind_sort body))|].
  intros k cd hk _. move: (hcs cd (nth_error_In _ _ hk)) => /forallb_forall ha.
  apply Forall_forall => d /In_rev hd. rewrite List.rev_involutive in hd. move: (ha d hd). rewrite /is_assumption. by destruct (decl_body d).
Qed.

Lemma born_hw0b_spec kn md : born_hw0b kn md = true -> forall j b', nth_error md.(ind_bodies) j = Some b' ->
  Forall (fun c => Forall (fun d => wfmi (fun c => negb (kn == c)) d.(decl_type)) (List.rev c.(cstr_args)) /\
    forallb (wfmi (fun c => negb (kn == c))) c.(cstr_indices)) b'.(ind_ctors).
Proof.
  rewrite /born_hw0b => /forallb_forall h j b' hj. move: (h b' (nth_error_In _ _ hj)) => /forallb_forall hc.
  apply Forall_forall => c hin. move: (hc c hin) => /andP [/forallb_forall ha hi]. split; [|exact hi].
  apply Forall_forall => d /In_rev hd. rewrite List.rev_involutive in hd. exact (ha d hd).
Qed.

Lemma born_closedb_spec P md : born_closedb P md = true ->
  forall i b, nth_error md.(ind_bodies) i = Some b -> ind_closed P md b.
Proof.
  rewrite /born_closedb => /forallb_forall h i b hb. exact (ind_closedb_spec P md b (h b (nth_error_In _ _ hb))).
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
Definition born_wfbt (tuf : born_tsel) (csel asel : bool) (rest : global_declarations) (kn : kername) (md' : mutual_inductive_body)
  (ue : option LevelSet.t) (L : LevelSet.t) (rdf : mvp_key -> nat -> term -> term) (dk : mvp_key)
  (rk : nat -> nat) : bool :=
  match mvp_born_pre_env_upa rest kn md', mvp_zeta_block kn md' with
  | Some X, Some md1 =>
    let md := mvp_np_md X in
    let B := mvp_kkbx_bshare (orc := orc) sb ftf ft2f rest kn md in
    if born_cert_xbt sb ftf ft2f univs retro tuf csel asel rest kn md' X md1 ue L rdf dk rk then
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
Definition born_kkbx_cert_bt {ft : mvp_ftab} (tuf : born_tsel) (csel asel : bool) (rest : global_declarations) (kn : kername)
  (md' : mutual_inductive_body) (ue : option LevelSet.t) (L : LevelSet.t) (rdf : mvp_key -> nat -> term -> term)
  (dk : mvp_key) (rk : nat -> nat)
  (hgate : mvp_kkbx_born_okb (orc := orc) (cf := cf) sb wd ftf ft2f Lff univs retro rest kn md' = true)
  (hb : born_wfbt tuf csel asel rest kn md' ue L rdf dk rk = true)
  (wk : wf (mk_global_env univs ((kn, InductiveDecl md') :: rest) retro)) :
  mvp_kkbx_cert (orc := orc) (ft := ft) (cf := cf) sb ftf ft2f Lff univs retro rest kn md'.
Proof.
  move: hb. rewrite /born_wfbt.
  destruct (mvp_born_pre_env_upa rest kn md') as [X|] eqn:hX; [|discriminate].
  destruct (mvp_zeta_block kn md') as [md1|] eqn:hz; [|discriminate]. cbv zeta.
  destruct (born_cert_xbt _ _ _ _ _ tuf csel asel rest kn md' X md1 ue L rdf dk rk) eqn:hxb; [|discriminate].
  destruct (born_shapeb _) eqn:hsh; [|discriminate].
  destruct (born_hw0b kn _) eqn:hw; [|discriminate].
  destruct (born_closedb _ md') eqn:hcA; [|discriminate].
  destruct (born_closedb _ md1) eqn:hc1; [|discriminate].
  destruct (born_ueb ue _) eqn:hue; [|discriminate].
  destruct (LevelSet.subset L _) eqn:hL; [|discriminate]. intros hue2.
  exact (born_kkbx_cert_wft (hup := hup) sb wd ftf ft2f Lff univs retro (ft := ft) tuf csel asel rest kn md' X md1 hX hz ue L rdf dk rk hgate hxb
    (proj1 (LevelSet.subset_spec _ _) hue2) wk (born_shapeb_spec _ xpredT hsh) (born_ueb_spec _ _ hue)
    (proj1 (LevelSet.subset_spec _ _) hL) (born_hw0b_spec _ _ hw) (born_closedb_spec _ _ hcA) (born_closedb_spec _ _ hc1)).
Defined.

(** Run 147: the old names, at the gate's born table. *)
Definition born_wfb := born_wfbt None.
Definition born_kkbx_cert_b {ft : mvp_ftab} := @born_kkbx_cert_bt ft None.

End BornWf.
End ModelNestedBornWf.
