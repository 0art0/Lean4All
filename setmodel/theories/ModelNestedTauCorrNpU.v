(* Distributed under the terms of the MIT license. *)
(** Run 135 (A4/A5): the constructor correspondence premise [corr] of the np
    block record ([ModelNestedTauNpSyn]) from the uniform correspondence of
    [md' = mvp_np_md md] read with the uniform step genv (the conclusion of
    [TauSourceG.tau_sctors_corr] at [mvp_np_md md]), plus the decidable
    side condition [wfmi] on the field types and indices of [mvp_np_md md]
    (no constructor, match or projection of [kn]). *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICInductiveRenaming PCUICInduction.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpNonUniform.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive ModelTelescope ModelFixOk ModelRealizedEnvironment.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelNestedIndexedRealization ModelNestedNewInd.
From MetaRocq.SetModel Require Import NestedMutualDeclarations NestedMvpNonUniform NestedMvpIContainer NestedMvpCompile NestedMvpTarget NestedMvpNpCapSyn ModelGenericBlockRealization.
From MetaRocq.SetModel Require Import ModelNestedTau ModelNestedTauCopy ModelNestedTauGenv ModelNestedTauIdxNp.

Module ModelNestedTauCorrNpU (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedTauIdxNp.ModelNestedTauIdxNp Z C.
Import L. Import Tau. Import TauCopy. Import TauGenv. Import TauGenvNp. Import TauSourceNp. Import TauCorrNp.
Set Default Goal Selector "!".

Module TauCorrNpU.

Lemma np_k_gs (md : mutual_inductive_body) : mvp_np_okb md = true -> #|mvp_np_gs md| = mvp_np_k md.
Proof.
  rewrite /mvp_np_okb /mvp_np_gs /mvp_np_k => /andP [/andP [_ /Nat.eqb_eq hn] _].
  rewrite length_firstn. lia.
Qed.

Lemma np_md_params (md : mutual_inductive_body) : mvp_np_okb md = true ->
  (mvp_np_md md).(ind_params) = skipn (mvp_np_k md) md.(ind_params).
Proof. rewrite /mvp_np_md => ->. reflexivity. Qed.

Lemma np_md_bodies_length (md : mutual_inductive_body) : #|(mvp_np_md md).(ind_bodies)| = #|md.(ind_bodies)|.
Proof. rewrite /mvp_np_md. destruct mvp_np_okb; [cbn; by rewrite length_map|reflexivity]. Qed.

Lemma np_md_ptel_asm (md : mutual_inductive_body) : mvp_np_okb md = true -> forallb is_assumption (ptel (mvp_np_md md)).
Proof.
  intros hok. rewrite /ptel forallb_rev (np_md_params md hok).
  move: hok; rewrite /mvp_np_okb => /andP [_ ha].
  apply forallb_forall. intros x hx. apply (proj1 (forallb_forall _ _) ha x).
  rewrite -(firstn_skipn (mvp_np_k md) md.(ind_params)). apply in_or_app. right. exact hx.
Qed.

Section CorrNpU.
Context {cf : checker_flags} (univs : ContextSet.t) (retro : Retroknowledge.t)
  (rest : global_declarations) (kn tg : kername) (md mt : mutual_inductive_body) (g0 gt : genv)
  (caps : nat -> nat) (gsrc : context) (btof : nat -> one_inductive_body).
Let Σt := mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro.
Let gn := nested_tau_step_at_np g0 gt kn tg mt md caps.
Let gu := nested_tau_step_at g0 gt kn tg mt caps #|md.(ind_bodies)|.
Let md0 := mvp_np_md md.
Let wv v := subst_instance_valuation [] v.
Context (Cap : context)
  (hok : mvp_np_okb md = true) (hgsrc : gsrc = mvp_np_gs md)
  (hA0 : mt.(ind_npars) = #|md0.(ind_params)|)
  (cn : Forall (fun d => d.(decl_body) = None) Cap) (cl : #|Cap| = #|gsrc|)
  (cfix : forall q d, nth_error Cap q = Some d ->
    classify_ifield tg xpredT (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q + 0) d.(decl_type) = ik_fixed)
  (hCt : forall j bj, nth_error md.(ind_bodies) j = Some bj ->
    Forall (fun t => firstn #|gsrc| (List.rev t.(cstr_args)) = Cap /\ #|gsrc| <= #|t.(cstr_indices)|) (btof j).(ind_ctors))
  (hw0 : forall j b', nth_error md0.(ind_bodies) j = Some b' ->
     Forall (fun c => Forall (fun d => wfmi (fun c => negb (kn == c)) d.(decl_type)) (List.rev c.(cstr_args)) /\
       forallb (wfmi (fun c => negb (kn == c))) c.(cstr_indices)) b'.(ind_ctors))
  (hu : forall φ v, satisfies v (global_ext_constraints (Σt, φ)) ->
     forall j b', nth_error md0.(ind_bodies) j = Some b' ->
     forall Bs, #|Bs| = #|md0.(ind_params)| -> pars_fit gt mt (wv v) Bs ->
     sctors_corr gt tg mt xpredT v [] caps Bs gu md0 [] Bs kn b'.(ind_ctors) (btof j).(ind_ctors)).

Lemma np_k_gsrc : mvp_np_k md = #|gsrc|.
Proof. rewrite hgsrc. exact (eq_sym (np_k_gs md hok)). Qed.

Theorem np_corr_of_uniform : forall φ v, satisfies v (global_ext_constraints (Σt, φ)) ->
    forall j bj, nth_error md.(ind_bodies) j = Some bj ->
    forall As0 Gs, #|As0| = mt.(ind_npars) -> #|Gs| = #|gsrc| ->
    pars_fit gt mt (wv v) As0 -> tsat gt (wv v) Cap (penv gt (wv v) mt As0) Gs ->
    sctors_corr_np gt tg mt xpredT v [] caps As0 gn md [] #|gsrc| As0 Gs kn Cap bj.(ind_ctors) (btof j).(ind_ctors).
Proof.
  intros φ v hv j bj hj As0 Gs hl hG fit gsat.
  rewrite -np_k_gsrc.
  refine (sctors_corr_np_of_uniform g0 gt kn tg mt xpredT v [] caps [] md As0 Gs Cap j bj _
    hok hj _ _ cn _ cfix gsat _ (np_md_ptel_asm md hok) (hw0 j) _).
  - rewrite -hA0. exact hl.
  - rewrite np_k_gsrc. exact hG.
  - rewrite np_k_gsrc. exact cl.
  - rewrite np_k_gsrc. exact (hCt j bj hj).
  - intros b' hb'. exact (hu φ v hv j b' hb' As0 (eq_trans hl hA0) fit).
Qed.

End CorrNpU.
End TauCorrNpU.
End ModelNestedTauCorrNpU.
