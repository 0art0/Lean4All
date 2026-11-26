(* Distributed under the terms of the MIT license. *)
(** Run 135 (A4/A5): the np environment step [np_env_model_cons_syn] on the
    compiled block of the reduced source, [mt := mvp_compile rest kn tg md0]
    with [md0 := mvp_np_md md]: the block equations, the parameter split and
    the per-key facts ([TauSourceG.tau_compile_*]) are discharged; what
    remains are the compile-level checks, the side conditions and the model
    of the target.  Additive. *)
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
From MetaRocq.SetModel Require Import ModelNestedTauHuNp NestedMvpInfer.

Module ModelNestedTauNpCompile (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedTauHuNp.ModelNestedTauHuNp Z C.
Import L. Import Tau. Import TauCopy. Import TauGenv. Import TauCorr. Import TauSource. Import TauSourceG.
Import TauGenvNp. Import TauCorrNp. Import TauCorrNpU. Import TauNpSyn. Import TauHuNp.
Set Default Goal Selector "!".

Module TauNpCompile.

Lemma np_okb_parts md : mvp_np_okb md = true ->
  0 < mvp_np_k md /\ md.(ind_npars) = #|md.(ind_params)| /\ forallb is_assumption md.(ind_params).
Proof.
  rewrite /mvp_np_okb => /andP [/andP [/Nat.ltb_lt h1 /Nat.eqb_eq h2] h3]. now repeat split.
Qed.

Lemma np_md0_raw md : mvp_np_okb md = true -> mvp_np_md md = mvp_np_md_raw md.
Proof. rewrite /mvp_np_md => ->. reflexivity. Qed.

Lemma np_md0_univ md : (mvp_np_md md).(ind_universes) = md.(ind_universes).
Proof. rewrite /mvp_np_md. destruct mvp_np_okb; reflexivity. Qed.

Lemma np_params_split md : mvp_np_okb md = true -> md.(ind_params) = mvp_np_gs md ++ (mvp_np_md md).(ind_params).
Proof. intros h. rewrite np_md0_raw //=. rewrite /mvp_np_gs /mvp_np_params. now rewrite firstn_skipn. Qed.

Lemma forallb_app_inv {A} (p : A -> bool) l1 l2 : forallb p (l1 ++ l2) = true -> forallb p l1 = true /\ forallb p l2 = true.
Proof. rewrite forallb_app => /andP [h1 h2]. now split. Qed.

Lemma np_gs_asm md : mvp_np_okb md = true -> forallb is_assumption (mvp_np_gs md).
Proof. intros h. have [_ [_ ha]] := np_okb_parts md h. rewrite (np_params_split md h) in ha. exact (proj1 (forallb_app_inv _ _ _ ha)). Qed.

Lemma np_md0_asm md : mvp_np_okb md = true -> forallb is_assumption (mvp_np_md md).(ind_params).
Proof. intros h. have [_ [_ ha]] := np_okb_parts md h. rewrite (np_params_split md h) in ha. exact (proj2 (forallb_app_inv _ _ _ ha)). Qed.

Lemma np_md0_npars md : mvp_np_okb md = true -> (mvp_np_md md).(ind_npars) = #|(mvp_np_md md).(ind_params)|.
Proof.
  intros h. have [hk [hn _]] := np_okb_parts md h. rewrite np_md0_raw //= /mvp_np_params length_skipn.
  move: hk. rewrite /mvp_np_k. lia.
Qed.

Lemma np_npars_split md : mvp_np_okb md = true -> md.(ind_npars) = #|(mvp_np_md md).(ind_params)| + #|mvp_np_gs md|.
Proof. intros h. have [_ [hn _]] := np_okb_parts md h. rewrite hn {1}(np_params_split md h) length_app. lia. Qed.

Lemma np_binders_context (Γ : context) : forallb is_assumption Γ ->
  nested_binders_context (List.rev (map mvp_param_binder Γ)) = Γ.
Proof.
  rewrite /nested_binders_context map_rev List.rev_involutive map_map.
  induction Γ as [|[na [b|] T] Δ IH]; cbn; [reflexivity|discriminate|].
  intros h. now rewrite IH.
Qed.

Lemma np_ca_asm (Γ : context) : forallb is_assumption Γ -> context_assumptions Γ = #|Γ|.
Proof. induction Γ as [|[na [b|] T] Δ IH]; cbn; [reflexivity|discriminate|]. intros h. now rewrite IH. Qed.

Lemma np_forall_none_rev (Γ : context) : forallb is_assumption Γ -> Forall (fun d => d.(decl_body) = None) (List.rev Γ).
Proof. intros h. apply forall_asm_none. now rewrite forallb_rev. Qed.

Section NpCompile.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf} {cf : checker_flags} (univs : ContextSet.t) (retro : Retroknowledge.t)
  (rest : global_declarations) (kn tg : kername) (md : mutual_inductive_body) (g0 gt : genv) (caps : nat -> nat).
Context {hup : mvp_up_sound univs.2} {hpxs : mvp_px_sound hxf}.
Let md0 := mvp_np_md md.
Let gs := mvp_np_gs md.
Let mt := mvp_compile rest kn tg md0.
Let o := #|mvp_originals rest kn tg md0|.
Let u := mvp_instance md0.
Let params := mvp_params md0.
Let Σt := mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro.
Let Σr := mk_global_env univs rest retro.
Let Σc := mk_global_env univs ((kn, InductiveDecl md) :: rest) retro.
Let gn := nested_tau_step_at_np g0 gt kn tg mt md caps.
Context (btof : nat -> one_inductive_body)
  (hbtof0 : forall j b, nth_error md0.(ind_bodies) j = Some b ->
     btof j = nested_declaration_body tg u o params j (mvp_original_body rest kn tg md0 b)).
Context (hok : mvp_np_okb md = true)
  (modeled : realized_env_model Σt gt) (hg0 : genv_ok g0) (hgt : genv_ok gt)
  (wfr : wf Σr) (modeled0 : realized_env_model Σr g0) (fkn : fresh_global kn rest) (ftg : fresh_global tg rest)
  (sht : iblock_shape mt xpredT) (nopi : tau_nopib tg mt xpredT = true) (tgof : genv_target_of tg g0 gt)
  (mono : md.(ind_universes) = Monomorphic_ctx)
  (cls : closedu_mindb md) (clt : closedu_mindb mt) (nop : no_projsb md)
  (hnov : md.(ind_variance) = None) (udecl : on_udecl univs md.(ind_universes))
  (ci : forall j, j < #|md.(ind_bodies)| -> caps j = #|gs|)
  (hsort : forall j bj, nth_error md.(ind_bodies) j = Some bj -> Sort.is_propositional bj.(ind_sort) = false)
  (sshape : forall j bj k c, nth_error md.(ind_bodies) j = Some bj -> nth_error bj.(ind_ctors) k = Some c ->
    Forall (fun d => d.(decl_body) = None) (List.rev c.(cstr_args)) /\
    context_assumptions c.(cstr_args) = #|c.(cstr_args)|)
  (clo : mvp_closedb (declared_name Σc) md)
  (fok : mvp_fields_okb rest kn tg md)
  (pnoc : forall d, In d md0.(ind_params) -> no_ind_occ kn d.(decl_type) /\ no_ind_occ tg d.(decl_type))
  (gnoc : forall d, In d gs -> no_ind_occ kn d.(decl_type) /\ no_ind_occ tg d.(decl_type))
  (bnone : forall j bj, nth_error md.(ind_bodies) j = Some bj -> Forall (fun d => d.(decl_body) = None) bj.(ind_indices))
  (bnoc : forall j bj, nth_error md.(ind_bodies) j = Some bj ->
    forall d, In d bj.(ind_indices) -> no_ind_occ kn d.(decl_type) /\ no_ind_occ tg d.(decl_type))
  (hw0 : forall j b', nth_error md0.(ind_bodies) j = Some b' ->
     Forall (fun c => Forall (fun d => wfmi (fun c => negb (kn == c)) d.(decl_type)) (List.rev c.(cstr_args)) /\
       forallb (wfmi (fun c => negb (kn == c))) c.(cstr_indices)) b'.(ind_ctors))
  (copy : mvp_copy_capb rest kn tg md0 = true)
  (keys_consistent : forall k cmd, In k (mvp_keys rest kn tg md0) -> mvp_container rest k = Some cmd ->
     consistent_instance_ext (mk_global_env univs rest retro, md0.(ind_universes)) cmd.(ind_universes) k.1.2)
  (keys_levels : forall k cmd, In k (mvp_keys rest kn tg md0) -> mvp_container rest k = Some cmd ->
     LevelSet.Subset (mvp_levels md0 cmd) (global_levels univs))
  (blk : tau_block_okb tg mt = true)
  (certs : forall k cmd, In k (mvp_keys rest kn tg md0) -> mvp_container rest k = Some cmd ->
    tau_icopies_certb tg mt k.1.1 cmd xpredT k.1.2 (mvp_copy_indices rest kn tg md0 k cmd)
      #|mvp_key_caps rest kn tg md0 k| k.2 (map nb_type (mvp_key_caps rest kn tg md0 k)) (mvp_beta_xokw (mvp_key_ue rest kn k cmd tg md0) rest) (mvp_nokdb rest tg md0) = true)
  (caps_copies : forall k cmd b j, In k (mvp_keys rest kn tg md0) -> mvp_container rest k = Some cmd ->
    nth_error (mvp_copy_indices rest kn tg md0 k cmd) b = Some j -> caps j = #|mvp_key_caps rest kn tg md0 k|)
  (deps : mvp_deps_capb rest kn tg md0) (fok0 : mvp_fields_okb rest kn tg md0) (bnd : mvp_bounded_okb kn md0)
  (capsok : mvp_caps_okb rest kn tg md0) (idx : mvp_indices_okb kn tg md0).

Lemma nc_hpa0 : forallb is_assumption md0.(ind_params).
Proof. exact (np_md0_asm md hok). Qed.

Lemma nc_mt_params : mt.(ind_params) = nested_binders_context (mvp_params md0).
Proof. reflexivity. Qed.

Lemma nc_hptel : mt.(ind_params) = md0.(ind_params).
Proof. rewrite nc_mt_params /mvp_params. exact (np_binders_context _ nc_hpa0). Qed.

Lemma nc_mt_npars : mt.(ind_npars) = #|md0.(ind_params)|.
Proof. cbn. by rewrite /mvp_params List.length_rev length_map. Qed.

Lemma nc_mt_univ : mt.(ind_universes) = md0.(ind_universes).
Proof. reflexivity. Qed.

Lemma nc_mono0 : md0.(ind_universes) = Monomorphic_ctx.
Proof. rewrite /md0 np_md0_univ. exact mono. Qed.

Lemma nc_mt_mono : mt.(ind_universes) = Monomorphic_ctx.
Proof. rewrite nc_mt_univ. exact nc_mono0. Qed.

Lemma nc_md0_nth j bj : nth_error md.(ind_bodies) j = Some bj -> nth_error md0.(ind_bodies) j = Some (mvp_np_body gs bj).
Proof. intros hj. rewrite /md0 np_md0_raw //= nth_error_map hj. reflexivity. Qed.

Lemma nc_hbtof j bj : nth_error md.(ind_bodies) j = Some bj ->
  btof j = nested_declaration_body tg u o params j (mvp_original_body rest kn tg md0 (mvp_np_body gs bj)).
Proof. intros hj. exact (hbtof0 j _ (nc_md0_nth j bj hj)). Qed.

Lemma nc_hbt j bj : nth_error md.(ind_bodies) j = Some bj -> nth_error mt.(ind_bodies) j = Some (btof j).
Proof.
  intros hj. rewrite (nc_hbtof j bj hj).
  exact (mvp_compile_original_body (ft:=ft) (hxf:=hxf) rest kn tg md0 j _ (nc_md0_nth j bj hj)).
Qed.

Lemma nc_declared_t : declared_minductive Σt tg mt.
Proof. rewrite /declared_minductive /lookup_env /=. now left. Qed.

Lemma nc_hp : #|params| = mvp_npars md0.
Proof. by rewrite /params /mvp_params /mvp_npars List.length_rev length_map. Qed.

Lemma nc_hmtp : context_assumptions mt.(ind_params) = mt.(ind_npars).
Proof. rewrite nc_hptel nc_mt_npars. exact (np_ca_asm _ nc_hpa0). Qed.

Lemma nc_hnp : md.(ind_npars) = mt.(ind_npars) + #|gs|.
Proof. rewrite nc_mt_npars. exact (np_npars_split md hok). Qed.

Lemma nc_hpa : forallb is_assumption (ptel md).
Proof. rewrite /ptel forallb_rev. exact (proj2 (proj2 (np_okb_parts md hok))). Qed.

Definition nc_hu := @np_hu orc hxf cf univs retro rest kn tg md mt g0 gt hgt caps btof hup hpxs hok nc_hbt nc_hbtof
  nc_mt_params nc_mt_npars nc_mt_univ
  (fun k cmd b bc => tau_compile_mt_copy (ft:=ft) (hxf:=hxf) rest kn tg md0 k cmd b bc)
  tgof modeled wfr modeled0 ftg sht nc_mono0 nopi
  (tau_compile_orig_okb (ft:=ft) (hxf:=hxf) rest kn tg md0 blk)
  (tau_compile_kx_cu (ft:=ft) (hxf:=hxf) rest kn tg md0 copy)
  (tau_compile_kx_args (ft:=ft) (hxf:=hxf) univs rest kn tg md0 copy keys_levels)
  (tau_compile_kx_ccl (ft:=ft) (hxf:=hxf) rest kn tg md0 copy)
  (fun φ v hv => @tau_compile_kx_real orc ft hxf cf univs retro rest kn tg md0 g0 hg0 gt hgt caps hup hpxs
     tgof modeled wfr modeled0 ftg sht nc_mono0 copy keys_consistent keys_levels φ v hv blk certs caps_copies)
  deps fok0 bnd capsok idx nc_hpa0 (np_md0_npars md hok).

Theorem np_env_model_cons_compile : realized_env_model Σc gn.
Proof.
  exact (@np_env_model_cons_syn hxf cf univs retro rest kn tg md md0 mt md0 g0 gt caps gs btof rest u o params
    modeled hg0 hgt wfr modeled0 fkn sht nc_declared_t nopi tgof mono nc_mt_mono cls clt nop hnov udecl
    (np_params_split md hok) (np_forall_none_rev _ nc_hpa0) nc_hptel (eq_sym nc_mt_npars) nc_hnp nc_hmtp nc_hbt nc_hbtof
    nc_hp ci hsort sshape nc_hpa clo fok pnoc (np_gs_asm md hok) gnoc bnone bnoc hok eq_refl hw0 nc_hu).
Qed.

End NpCompile.
End TauNpCompile.
End ModelNestedTauNpCompile.
