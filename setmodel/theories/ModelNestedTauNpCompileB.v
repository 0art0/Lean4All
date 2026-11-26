(* Distributed under the terms of the MIT license. *)
(** Run 135 (A4/A5): the no-occurrence side conditions of
    [np_env_model_cons_compile] ([pnoc], [gnoc], [bnone], [bnoc]) from one
    decidable check [mvp_np_noocb] on the source block.  Additive. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICInductiveRenaming PCUICInduction.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpNonUniform.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive ModelTelescope ModelFixOk ModelRealizedEnvironment.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelNestedIndexedRealization ModelNestedNewInd.
From MetaRocq.SetModel Require Import NestedMutualDeclarations NestedMvpIContainer NestedMvpCompile NestedMvpTarget ModelNestedTau ModelNestedTauCopy ModelNestedTauGenv.
From MetaRocq.SetModel Require Import ModelNestedTauNpCompile NestedMvpInfer.

Definition mvp_np_noocb (kn tg : kername) (md : mutual_inductive_body) : bool :=
  forallb (fun d => no_ind_occ kn d.(decl_type) && no_ind_occ tg d.(decl_type)) md.(ind_params) &&
  forallb (fun b => forallb (fun d => is_assumption d && no_ind_occ kn d.(decl_type) && no_ind_occ tg d.(decl_type))
    b.(ind_indices)) md.(ind_bodies).

Section NpNoocc.
Context (kn tg : kername) (md : mutual_inductive_body) (hok : mvp_np_okb md = true) (h : mvp_np_noocb kn tg md = true).

Lemma np_noocb_params d : In d md.(ind_params) -> no_ind_occ kn d.(decl_type) /\ no_ind_occ tg d.(decl_type).
Proof.
  intros hd. move: h => /andP [/forallb_forall /(_ d hd) /andP [h1 h2] _]. now split.
Qed.

Lemma np_noocb_md0 d : In d (mvp_np_md md).(ind_params) -> no_ind_occ kn d.(decl_type) /\ no_ind_occ tg d.(decl_type).
Proof.
  rewrite /mvp_np_md hok /= /mvp_np_params. intros hd. apply np_noocb_params.
  rewrite -(firstn_skipn (mvp_np_k md) md.(ind_params)). apply in_or_app. now right.
Qed.

Lemma np_noocb_gs d : In d (mvp_np_gs md) -> no_ind_occ kn d.(decl_type) /\ no_ind_occ tg d.(decl_type).
Proof.
  rewrite /mvp_np_gs. intros hd. apply np_noocb_params.
  rewrite -(firstn_skipn (mvp_np_k md) md.(ind_params)). apply in_or_app. now left.
Qed.

Lemma np_noocb_body j bj : nth_error md.(ind_bodies) j = Some bj ->
  forall d, In d bj.(ind_indices) -> is_assumption d /\ no_ind_occ kn d.(decl_type) /\ no_ind_occ tg d.(decl_type).
Proof.
  intros hj d hd. move: h => /andP [_ /forallb_forall hb].
  move: (hb bj (nth_error_In _ _ hj)) => /forallb_forall /(_ d hd) /andP [/andP [h1 h2] h3]. now repeat split.
Qed.

Lemma np_noocb_bnone j bj : nth_error md.(ind_bodies) j = Some bj -> Forall (fun d => d.(decl_body) = None) bj.(ind_indices).
Proof.
  intros hj. apply Forall_forall. intros [na [b|] ty] hd; [|reflexivity].
  destruct (np_noocb_body j bj hj _ hd) as [ha _]. discriminate.
Qed.

Lemma np_noocb_bnoc j bj : nth_error md.(ind_bodies) j = Some bj ->
  forall d, In d bj.(ind_indices) -> no_ind_occ kn d.(decl_type) /\ no_ind_occ tg d.(decl_type).
Proof. intros hj d hd. exact (proj2 (np_noocb_body j bj hj d hd)). Qed.

End NpNoocc.

Module ModelNestedTauNpCompileB (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedTauNpCompile.ModelNestedTauNpCompile Z C.
Import TauNpCompile.

Module TauNpCompileB.
Definition np_env_model_cons_compile_b {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf} {cf : checker_flags}
  univs retro rest kn tg md g0 gt caps {hup : mvp_up_sound univs.2} {hpxs : mvp_px_sound hxf}
  btof hbtof0 hok (hnoc : mvp_np_noocb kn tg md = true) modeled hg0 hgt wfr modeled0 fkn ftg sht nopi tgof mono cls clt nop hnov udecl
  ci hsort sshape clo fok :=
  @np_env_model_cons_compile orc ft hxf cf univs retro rest kn tg md g0 gt caps hup hpxs btof hbtof0 hok
    modeled hg0 hgt wfr modeled0 fkn ftg sht nopi tgof mono cls clt nop hnov udecl ci hsort sshape clo fok
    (np_noocb_md0 kn tg md hok hnoc) (np_noocb_gs kn tg md hnoc) (np_noocb_bnone kn tg md hnoc) (np_noocb_bnoc kn tg md hnoc).
End TauNpCompileB.
End ModelNestedTauNpCompileB.
