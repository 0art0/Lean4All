(* Distributed under the terms of the MIT license. *)
(** Run 135 (A4/A5): the uniform constructor correspondence premise [hu] of
    [np_env_model_cons_syn] from [TauSourceG.tau_sctors_corr] applied to the
    reduced block [md0 = mvp_np_md md] (whose bodies are the
    [mvp_np_body gsrc bj]); the generic block [mt] has the np-compiled
    original bodies at the source positions.  Additive. *)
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
From MetaRocq.SetModel Require Import ModelNestedTauNpSyn NestedMvpInfer.

Module ModelNestedTauHuNp (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedTauNpSyn.ModelNestedTauNpSyn Z C.
Import L. Import Tau. Import TauCopy. Import TauGenv. Import TauCorr. Import TauSource. Import TauSourceG. Import TauCorrNpU.
Set Default Goal Selector "!".

Module TauHuNp.

Lemma np_md0_nth (md : mutual_inductive_body) j b' : mvp_np_okb md = true ->
  nth_error (mvp_np_md md).(ind_bodies) j = Some b' ->
  exists bj, nth_error md.(ind_bodies) j = Some bj /\ b' = mvp_np_body (mvp_np_gs md) bj.
Proof.
  intros hok. rewrite /mvp_np_md hok /= nth_error_map.
  destruct nth_error as [bj|]; cbn; [|discriminate]. intros [= <-]. now exists bj.
Qed.

Section HuNp.
Context {orc : mvp_orc} {hxf : mvp_hxf} {cf : checker_flags} (univs : ContextSet.t) (retro : Retroknowledge.t)
  (rest : global_declarations) (kn tg : kername) (md mt : mutual_inductive_body) (g0 gt : genv)
  (hgt : genv_ok gt) (caps : nat -> nat) (btof : nat -> one_inductive_body).
Context {hup : mvp_up_sound univs.2} {hpxs : mvp_px_sound hxf}.
Let md0 := mvp_np_md md.
Let Σt := mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro.
Let Σr := mk_global_env univs rest retro.
Let wv v := subst_instance_valuation [] v.
Let g' := tau_target_genv_at gt tg mt caps.
Context (hok : mvp_np_okb md = true)
  (hbt : forall j bj, nth_error md.(ind_bodies) j = Some bj -> nth_error mt.(ind_bodies) j = Some (btof j))
  (hbtof : forall j bj, nth_error md.(ind_bodies) j = Some bj ->
     btof j = nested_declaration_body tg (mvp_instance md0) #|mvp_originals rest kn tg md0| (mvp_params md0) j
       (mvp_original_body rest kn tg md0 (mvp_np_body (mvp_np_gs md) bj)))
  (mt_params : mt.(ind_params) = nested_binders_context (mvp_params md0))
  (mt_npars : mt.(ind_npars) = #|md0.(ind_params)|)
  (mt_univ : mt.(ind_universes) = md0.(ind_universes))
  (mt_copy : forall k cmd b bc, In k (mvp_keys rest kn tg md0) -> mvp_container rest k = Some cmd ->
     nth_error cmd.(ind_bodies) b = Some bc -> bc.(ind_indices) = [] ->
     ∑ B, nth_error mt.(ind_bodies) (#|md0.(ind_bodies)| + (mvp_base rest kn tg md0 k + b)) = Some B ×
       List.rev B.(ind_indices) = map nested_binder_decl (mvp_key_caps rest kn tg md0 k))
  (tgof : genv_target_of tg g0 gt) (modeled : realized_env_model Σt gt)
  (wfr : wf Σr) (modeled0 : realized_env_model Σr g0) (ftg : fresh_global tg rest)
  (sht : iblock_shape mt xpredT) (mono : md0.(ind_universes) = Monomorphic_ctx)
  (nopi : tau_nopib tg mt xpredT = true)
  (orig_okb : forall i b', i < #|md0.(ind_bodies)| -> nth_error mt.(ind_bodies) i = Some b' ->
     forallb (fun cd => tau_fields_okb tg mt 0 [] (List.rev cd.(cstr_args)) cd.(cstr_indices)) b'.(ind_ctors) = true)
  (kx_cu : forall k cmd, In k (mvp_keys rest kn tg md0) -> mvp_container rest k = Some cmd ->
     closedu_instance 0 k.1.2 = true)
  (kx_args : forall k cmd, In k (mvp_keys rest kn tg md0) -> mvp_container rest k = Some cmd ->
     sigT (fun ue : option LevelSet.t => mvp_ue_ok ue (global_levels univs) /\
       mvp_args_capb_mt ue rest tg md0 mt (mvp_key_caps rest kn tg md0 k) k cmd = true))
  (kx_ccl : mvp_caps_closedb rest kn tg md0 = true)
  (kx_real : forall φ v, satisfies v (global_ext_constraints (Σt, φ)) -> forall k cmd b J Bs cs Is, In k (mvp_keys rest kn tg md0) -> mvp_container rest k = Some cmd ->
     mvp_icontainer cmd = true -> #|k.2| = ind_npars cmd ->
     nth_error (mvp_copy_indices rest kn tg md0 k cmd) b = Some J -> #|Bs| = #|md0.(ind_params)| -> pars_fit gt mt (wv v) Bs ->
     #|cs| = #|mvp_key_caps rest kn tg md0 k| ->
     (forall p B, nth_error (map nb_type (mvp_key_caps rest kn tg md0 k)) p = Some B -> nth p cs ∅ ∈ interp gt (wv v) junk B) ->
     tau_img gt tg mt xpredT caps [] v Bs J (cs ++ Is) ≡
     iblock_original gt k.1.1 b k.1.2 v (map (interp g' (wv v) (tau_cap_env gt mt v [] #|mvp_key_caps rest kn tg md0 k| Bs cs)) k.2) Is)
  (deps : mvp_deps_capb rest kn tg md0) (fok0 : mvp_fields_okb rest kn tg md0) (bnd : mvp_bounded_okb kn md0)
  (capsok : mvp_caps_okb rest kn tg md0) (idx : mvp_indices_okb kn tg md0)
  (hpa0 : forallb is_assumption md0.(ind_params)) (hnp0 : md0.(ind_npars) = #|md0.(ind_params)|).

Lemma np_mt_orig j b : nth_error md0.(ind_bodies) j = Some b ->
  nth_error mt.(ind_bodies) j = Some (nested_declaration_body tg (mvp_instance md0) #|mvp_originals rest kn tg md0|
    (mvp_params md0) j (mvp_original_body rest kn tg md0 b)).
Proof.
  intros hb. destruct (np_md0_nth md j b hok hb) as [bj [hj ->]].
  rewrite (hbt j bj hj) (hbtof j bj hj). reflexivity.
Qed.

Theorem np_hu : forall φ v, satisfies v (global_ext_constraints (Σt, φ)) ->
     forall j b', nth_error md0.(ind_bodies) j = Some b' ->
     forall Bs, #|Bs| = #|md0.(ind_params)| -> pars_fit gt mt (wv v) Bs ->
     sctors_corr gt tg mt xpredT v [] caps Bs (nested_tau_step_at g0 gt kn tg mt caps #|md.(ind_bodies)|)
       md0 [] Bs kn b'.(ind_ctors) (btof j).(ind_ctors).
Proof.
  intros φ v hv j b' hb' Bs hl fit.
  destruct (np_md0_nth md j b' hok hb') as [bj [hj eb]].
  rewrite (hbtof j bj hj) -eb -(np_md_bodies_length md).
  exact (@tau_sctors_corr orc hxf cf univs retro rest kn tg md0 g0 gt hgt caps hup hpxs mt mt_params mt_npars mt_univ
    np_mt_orig mt_copy tgof modeled wfr modeled0 ftg sht mono φ v nopi orig_okb kx_cu kx_args kx_ccl
    (kx_real φ v hv) deps fok0 bnd capsok idx hpa0 hnp0 j b' hb' Bs hl fit).
Qed.

End HuNp.
End TauHuNp.
End ModelNestedTauHuNp.
