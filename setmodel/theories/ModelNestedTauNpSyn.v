(* Distributed under the terms of the MIT license. *)
(** Run 135 (A4/A5): the np block record and environment step
    [np_env_model_cons] with its syntactic premises discharged from the shape
    of the np-compiled original bodies (captured context, constructor shapes,
    sorts, relevance, parameter and index transfers).  What remains open is
    the model of the target, the uniform constructor correspondence of
    [mvp_np_md md] ([hu], [ModelNestedTauCorrNpU]), the decidable side
    condition [hw0] and the
    generic block facts (the recursive-argument facts come from the field
    check [mvp_fields_okb], [ModelNestedTauRecArgNp]). *)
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
From MetaRocq.SetModel Require Import ModelNestedTau ModelNestedTauCopy ModelNestedTauGenv ModelNestedTauCorrNpU NestedMvpNpCtorShape ModelNestedTauRecArgNp.

Module ModelNestedTauNpSyn (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedTauCorrNpU.ModelNestedTauCorrNpU Z C.
Import L. Import Tau. Import TauCopy. Import TauGenv. Import TauGenvNp. Import TauParNp. Import TauIdxNp.
Import TauCapNp. Import TauCapNpC. Import TauNiBlockNp. Import TauSourceNp. Import TauCorrNp. Import TauCorrNpU.
Set Default Goal Selector "!".

Module TauNpSyn.

Lemma forall_asm_none (T : context) : forallb is_assumption T -> Forall (fun d => d.(decl_body) = None) T.
Proof.
  intros h. apply Forall_forall. intros [na [b|] ty] hd; [|reflexivity].
  move: h => /forallb_forall /(_ _ hd). discriminate.
Qed.

Lemma reln_len_asm l p (Γ : context) : forallb is_assumption Γ -> #|reln l p Γ| = #|l| + #|Γ|.
Proof.
  induction Γ as [|[na [b|] ty] Γ IH] in l, p |- *; cbn; try discriminate; intros h; [lia|].
  rewrite IH; cbn; [exact h|lia].
Qed.

Section NpSyn.
Context {hxf : mvp_hxf} {ft : mvp_ftab} {cf : checker_flags} (univs : ContextSet.t) (retro : Retroknowledge.t)
  (rest : global_declarations) (kn tg : kername) (md md' mt mdr : mutual_inductive_body) (g0 gt : genv)
  (caps : nat -> nat) (gsrc : context) (btof : nat -> one_inductive_body)
  (Σx : global_declarations) (u : Instance.t) (o : nat) (params : list nested_binder).
Let Σt := mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro.
Let Σr := mk_global_env univs rest retro.
Let Σc := mk_global_env univs ((kn, InductiveDecl md) :: rest) retro.
Let gn := nested_tau_step_at_np g0 gt kn tg mt md caps.
Let wv v := subst_instance_valuation [] v.
Let F := nested_map_names (mvp_rename kn tg).
Let Cap := np_map_types F (List.rev gsrc).
Context (modeled : realized_env_model Σt gt) (hg0 : genv_ok g0) (hgt : genv_ok gt)
  (wfr : wf Σr) (modeled0 : realized_env_model Σr g0) (fkn : fresh_global kn rest)
  (sht : iblock_shape mt xpredT) (declared_t : declared_minductive Σt tg mt)
  (nopi : tau_nopib tg mt xpredT = true) (tgof : genv_target_of tg g0 gt)
  (mono : md.(ind_universes) = Monomorphic_ctx) (mt_mono : mt.(ind_universes) = Monomorphic_ctx)
  (cls : closedu_mindb md) (clt : closedu_mindb mt) (nop : no_projsb md)
  (hnov : md.(ind_variance) = None) (udecl : on_udecl univs md.(ind_universes))
  (hparams : md.(ind_params) = gsrc ++ md'.(ind_params))
  (hpn : Forall (fun d => d.(decl_body) = None) (List.rev md'.(ind_params)))
  (hptel : mt.(ind_params) = md'.(ind_params))
  (hnpt : #|md'.(ind_params)| = mt.(ind_npars))
  (hnp : md.(ind_npars) = mt.(ind_npars) + #|gsrc|)
  (hmtp : context_assumptions mt.(ind_params) = mt.(ind_npars))
  (hbt : forall j bj, nth_error md.(ind_bodies) j = Some bj -> nth_error mt.(ind_bodies) j = Some (btof j))
  (hbtof : forall j bj, nth_error md.(ind_bodies) j = Some bj ->
     btof j = nested_declaration_body tg u o params j (mvp_original_body Σx kn tg mdr (mvp_np_body gsrc bj)))
  (hp : #|params| = mvp_npars mdr)
  (ci : forall j, j < #|md.(ind_bodies)| -> caps j = #|gsrc|)
  (hsort : forall j bj, nth_error md.(ind_bodies) j = Some bj -> Sort.is_propositional bj.(ind_sort) = false)
  (sshape : forall j bj k c, nth_error md.(ind_bodies) j = Some bj -> nth_error bj.(ind_ctors) k = Some c ->
    Forall (fun d => d.(decl_body) = None) (List.rev c.(cstr_args)) /\
    context_assumptions c.(cstr_args) = #|c.(cstr_args)|)
  (hpa : forallb is_assumption (ptel md))
  (clo : mvp_closedb (declared_name Σc) md)
  (fok : mvp_fields_okb rest kn tg md)
  (pnoc : forall d, In d md'.(ind_params) -> no_ind_occ kn d.(decl_type) /\ no_ind_occ tg d.(decl_type))
  (hgs : forallb is_assumption gsrc)
  (gnoc : forall d, In d gsrc -> no_ind_occ kn d.(decl_type) /\ no_ind_occ tg d.(decl_type))
  (bnone : forall j bj, nth_error md.(ind_bodies) j = Some bj -> Forall (fun d => d.(decl_body) = None) bj.(ind_indices))
  (bnoc : forall j bj, nth_error md.(ind_bodies) j = Some bj ->
    forall d, In d bj.(ind_indices) -> no_ind_occ kn d.(decl_type) /\ no_ind_occ tg d.(decl_type))
  (hok : mvp_np_okb md = true) (hgsrc : gsrc = mvp_np_gs md)
  (hw0 : forall j b', nth_error (mvp_np_md md).(ind_bodies) j = Some b' ->
     Forall (fun c => Forall (fun d => wfmi (fun c => negb (kn == c)) d.(decl_type)) (List.rev c.(cstr_args)) /\
       forallb (wfmi (fun c => negb (kn == c))) c.(cstr_indices)) b'.(ind_ctors))
  (hu : forall φ v, satisfies v (global_ext_constraints (Σt, φ)) ->
     forall j b', nth_error (mvp_np_md md).(ind_bodies) j = Some b' ->
     forall Bs, #|Bs| = #|(mvp_np_md md).(ind_params)| -> pars_fit gt mt (wv v) Bs ->
     sctors_corr gt tg mt xpredT v [] caps Bs (nested_tau_step_at g0 gt kn tg mt caps #|md.(ind_bodies)|)
       (mvp_np_md md) [] Bs kn b'.(ind_ctors) (btof j).(ind_ctors)).

Lemma syn_pa' : Forall (fun d => d.(decl_body) = None) md'.(ind_params).
Proof. have h := Forall_rev hpn. rewrite List.rev_involutive in h. exact h. Qed.

Lemma syn_ga : Forall (fun d => d.(decl_body) = None) gsrc.
Proof. exact (forall_asm_none gsrc hgs). Qed.

Lemma syn_gnoc_kn : forall d, In d gsrc -> no_ind_occ kn d.(decl_type).
Proof. intros d hd. exact (proj1 (gnoc d hd)). Qed.

Lemma syn_hcap : mvp_np_cap kn tg mdr gsrc tg u o = Cap.
Proof. exact (np_cap_ren kn tg mdr gsrc u o gnoc). Qed.

Lemma syn_hct j bj : nth_error md.(ind_bodies) j = Some bj ->
  forall k t, nth_error (btof j).(ind_ctors) k = Some t ->
  exists c, t = mvp_np_tctor Σx kn tg mdr gsrc tg u o params j (btof j).(ind_sort) c /\
    #|gsrc| <= mvp_first_occ Σx kn (List.rev (c.(cstr_args) ++ gsrc)).
Proof.
  intros hj. rewrite (hbtof j bj hj).
  exact (@mvp_np_body_ctors hxf Σx kn tg mdr gsrc tg u o params j bj syn_gnoc_kn).
Qed.

Lemma syn_bt_sort j bj : nth_error md.(ind_bodies) j = Some bj -> (btof j).(ind_sort) = bj.(ind_sort).
Proof. intros hj. rewrite (hbtof j bj hj). reflexivity. Qed.

Lemma syn_hrel j bj : nth_error md.(ind_bodies) j = Some bj -> (btof j).(ind_relevance) = bj.(ind_relevance).
Proof. intros hj. rewrite (hbtof j bj hj). reflexivity. Qed.

Lemma syn_bt_inf j bj : nth_error md.(ind_bodies) j = Some bj -> ind_informative (btof j).
Proof. intros hj. rewrite (hbtof j bj hj). right. cbn. discriminate. Qed.

Lemma syn_bt_ctors j bj : nth_error md.(ind_bodies) j = Some bj -> #|(btof j).(ind_ctors)| = #|bj.(ind_ctors)|.
Proof.
  intros hj. rewrite (hbtof j bj hj). cbn [nested_declaration_body ind_ctors mvp_original_body nbv_constructors mvp_np_body].
  rewrite !length_map. reflexivity.
Qed.

Lemma syn_cap_none : Forall (fun d => d.(decl_body) = None) Cap.
Proof. rewrite -syn_hcap. exact (np_cap_none kn tg mdr gsrc u o). Qed.

Lemma syn_cap_length : #|Cap| = #|gsrc|.
Proof. rewrite -syn_hcap. exact (np_cap_length kn tg mdr gsrc u o). Qed.

Lemma syn_Cap_fixed : forall q d, nth_error Cap q = Some d ->
  classify_ifield tg xpredT (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q + 0) d.(decl_type) = ik_fixed.
Proof.
  rewrite -syn_hcap. apply (np_Cap_fixed kn tg mdr gsrc u o).
  intros d hd. destruct (gnoc d hd) as [h1 h2]. exact (no_ind_occ_mvp_rename_target kn tg _ h1 h2).
Qed.

Lemma syn_cap_shape j bj : nth_error md.(ind_bodies) j = Some bj ->
  forall k t, nth_error (btof j).(ind_ctors) k = Some t -> firstn #|gsrc| (List.rev t.(cstr_args)) = Cap.
Proof.
  intros hj k t ht. rewrite -syn_hcap.
  exact (@np_cap_shape hxf Σx kn tg mdr gsrc u o params j (btof j).(ind_sort) (btof j) (syn_hct j bj hj) k t ht).
Qed.

Lemma syn_bt_le j bj : nth_error md.(ind_bodies) j = Some bj ->
  forall k t, nth_error (btof j).(ind_ctors) k = Some t -> #|gsrc| <= #|t.(cstr_args)|.
Proof.
  intros hj k t ht.
  exact (@np_bt_le hxf Σx kn tg mdr gsrc u o params j (btof j).(ind_sort) hp (btof j) (syn_hct j bj hj) k t ht).
Qed.

Lemma syn_bt_shape j bj : nth_error md.(ind_bodies) j = Some bj ->
  forall k t, nth_error (btof j).(ind_ctors) k = Some t -> #|Cap| <= #|t.(cstr_args)| ->
  context_assumptions t.(cstr_args) = #|t.(cstr_args)|.
Proof.
  intros hj k t ht. rewrite -syn_hcap.
  exact (@np_bt_shape hxf Σx kn tg mdr gsrc u o params j (btof j).(ind_sort) (btof j) (syn_hct j bj hj) k t ht).
Qed.

Lemma syn_capix_val v j bj : nth_error md.(ind_bodies) j = Some bj ->
  forall Bs k t, nth_error (btof j).(ind_ctors) k = Some t -> forall gv rv, #|gv| = #|gsrc| ->
  map (interp gt (wv v) (tenv gt (wv v) (skipn #|gsrc| (List.rev t.(cstr_args))) (tenv gt (wv v) Cap (penv gt (wv v) mt Bs) gv) rv))
    (firstn #|gsrc| t.(cstr_indices)) ≡ gv.
Proof.
  intros hj Bs k t ht gv rv hl. rewrite -syn_hcap.
  exact (@np_capix_val hxf Σx kn tg mdr gsrc hgs u o params j (btof j).(ind_sort) hp (btof j) (syn_hct j bj hj)
           gt (wv v) (penv gt (wv v) mt Bs) k t ht gv rv hl).
Qed.

Lemma syn_hA0 : mt.(ind_npars) = #|(mvp_np_md md).(ind_params)|.
Proof.
  rewrite (np_md_params md hok) length_skipn.
  have hk := np_k_gsrc md gsrc hok hgsrc. rewrite hk hparams length_app. lia.
Qed.

Lemma syn_idx_len j bj : nth_error md.(ind_bodies) j = Some bj ->
  forall k t, nth_error (btof j).(ind_ctors) k = Some t -> #|gsrc| <= #|t.(cstr_indices)|.
Proof.
  intros hj k t ht. destruct (syn_hct j bj hj k t ht) as [c [-> hocc]].
  have h := @mvp_np_capix hxf Σx kn tg mdr gsrc hgs tg u o params j (btof j).(ind_sort) hp c hocc.
  have hl := f_equal (@List.length _) h. rewrite length_firstn /to_extended_list_k reln_len_asm in hl.
  - rewrite forallb_rev. rewrite /mvp_np_cap /mvp_lead_fields forallb_map. apply forallb_forall. intros; reflexivity.
  - rewrite /= List.length_rev mvp_np_cap_length in hl. rewrite -{1}hl. apply Nat.le_min_r.
Qed.

Lemma syn_hCt j bj : nth_error md.(ind_bodies) j = Some bj ->
  Forall (fun t => firstn #|gsrc| (List.rev t.(cstr_args)) = Cap /\ #|gsrc| <= #|t.(cstr_indices)|) (btof j).(ind_ctors).
Proof.
  intros hj. apply Forall_forall. intros t ht. destruct (In_nth_error _ _ ht) as [k hk].
  split; [exact (syn_cap_shape j bj hj k t hk)|exact (syn_idx_len j bj hj k t hk)].
Qed.

Definition syn_corr := np_corr_of_uniform univs retro rest kn tg md mt g0 gt caps gsrc btof Cap hok hgsrc syn_hA0
  syn_cap_none syn_cap_length syn_Cap_fixed syn_hCt hw0 hu.

Theorem np_env_model_cons_syn : realized_env_model Σc gn.
Proof.
  refine (@np_env_model_cons cf univs retro rest kn tg md md' mt g0 gt caps #|gsrc| gsrc btof
    modeled hg0 hgt wfr modeled0 fkn sht declared_t nopi mono mt_mono cls clt nop hnov udecl
    hparams hpn hnpt eq_refl hnp hmtp hbt ci hsort syn_bt_sort syn_bt_inf syn_bt_ctors sshape hpa clo
    (np_hrecarg rest kn tg md fok) (np_hrec_lt rest kn tg md fok) syn_hrel Cap syn_cap_none syn_cap_length syn_Cap_fixed syn_cap_shape syn_bt_le syn_bt_shape
    syn_capix_val _ _ syn_corr _ _ _).
  - intros φ v _ As0 hl h.
    exact (np_fit_tr kn tg md md' mt g0 gt caps tgof hptel syn_pa' pnoc (wv v) As0 hl h).
  - intros φ v _ As0 Gs _ _ h.
    exact (np_gs_tr kn tg md md' mt g0 gt caps gsrc Cap tgof hptel syn_pa' pnoc syn_ga gnoc eq_refl (wv v) As0 Gs h).
  - intros φ v _ As0 hl h.
    exact (np_fit_bwd kn tg md md' mt g0 gt caps tgof hptel hnpt syn_pa' pnoc (wv v) As0 hl h).
  - intros φ v _ As0 Gs _ _ h.
    exact (np_gs_bwd kn tg md md' mt g0 gt caps gsrc Cap tgof hptel syn_pa' pnoc syn_ga gnoc eq_refl (wv v) As0 Gs h).
  - intros φ v _ j bj hj As0 Gs Is hl hG _ _ h.
    rewrite (hbtof j bj hj) np_body_indices in h.
    exact (np_idx_tr kn tg md md' mt g0 gt caps gsrc Cap tgof hptel hnpt syn_pa' pnoc syn_ga eq_refl hparams
             (wv v) bj.(ind_indices) As0 Gs Is (bnone j bj hj) (bnoc j bj hj) hl hG h).
Qed.

End NpSyn.
End TauNpSyn.
End ModelNestedTauNpSyn.
