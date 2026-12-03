(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import List ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations
 NestedSupportedTarget NestedMvpCompile ModelNestedBlockRealization NestedMvpInfer NestedMvpILead NestedMvpConv NestedMvpCvLead NestedMvpInferX.
From MetaRocq.SetModel Require Import NestedMvpTarget NestedMvpShare NestedMvpShareChecks NestedMvpOxMono.

(** ** Run 44 (item 1): the capture checks are monotone in the thirteenth
    switch [mvp_tx] (read only by [mvp_arg_capb], last arm
    [mvp_clamn_arg_ib]).  The same chain as Section [PxMono]; with
    [ue = None] the widened telescope check is the plain one
    ([mvp_clamn_ib_none]), which the first arm already contains, so the
    checks at [ue = None] are equal at both values. *)
Section TxNone.
Context {orc : mvp_orc}.

Lemma mvp_clamn_ib_none D target md caps a : forall Δ T,
  mvp_clamn_ib None D target md caps Δ a T = mvp_clamn_mb None D target md caps Δ a T.
Proof.
  induction a; intros Δ T; try reflexivity.
  destruct T; try reflexivity.
  cbn [mvp_clamn_ib mvp_clamn_mb].
  rw IHa3 /mvp_dom_wb /mvp_dom_okb /mvp_dom_ib /mvp_tele_wb /mvp_tele_ib.
  case: (sA0 == sA); [|reflexivity]. case: (sB0 == sB); [|reflexivity]. case: (T1 == a1); [|reflexivity].
  case: (binder_relevance na0 == binder_relevance na); [|reflexivity].
  case: (relevance_of_sort sA == binder_relevance na); [|by rw ?andb_false_r].
  case: (~~ Sort.is_propositional sB); [|by rw ?andb_false_r].
  case: (mvp_tele_eqb a2 T2); [|by rw ?andb_false_r].
  case: (closedu 0 a1); [|reflexivity]. case: (mvp_ufreeb None a1); [|reflexivity].
  case: (closedn 0 a1); [|reflexivity].
  case: (mvp_check (lookup_global D) mvp_mono_inst [] a1 (tSort sA)); [|reflexivity].
  case: (mvp_tele_okb None D a2 sB); [|reflexivity]. case: (mvp_tele_okb None D T2 sB); reflexivity.
Qed.
End TxNone.

Section TxMono.
Context {orc : mvp_orc} {ft : mvp_ftab} (h : mvp_hxf).
Abbreviation h0 := (mvp_tx_set false h).
Abbreviation h1 := (mvp_tx_set true h).

Lemma mvp_s2_arg_mb_tx ue D target md caps ui a p :
  mvp_s2_arg_mb (hxf := h1) ue D target md caps ui a p = mvp_s2_arg_mb (hxf := h0) ue D target md caps ui a p.
Proof.
  rw /mvp_s2_arg_mb. change (@mvp_ssw h1) with (@mvp_ssw h0). change (@mvp_ox h1) with (@mvp_ox h0). reflexivity.
Qed.

Lemma mvp_arg_r14_capb_tx ue D target md kn caps ui a p :
  mvp_arg_r14_capb (hxf := h1) ue D target md kn caps ui a p = mvp_arg_r14_capb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_arg_r14_capb /mvp_arg_r10_capb /mvp_arg_s5_capb /mvp_copyref_arg_mb /mvp_lamcopyref_arg_mb
    /mvp_ccopyref_arg_mb /mvp_lamccopyref_arg_mb.
  rw (mvp_compile_kx h1 h0 D kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.

Lemma mvp_beta_alt_tx ue Σ target md kn caps k cmd :
  mvp_beta_alt (hxf := h1) ue Σ target md kn caps k cmd = mvp_beta_alt (hxf := h0) ue Σ target md kn caps k cmd.
Proof.
  rw /mvp_beta_alt /mvp_beta_alt_r26 /mvp_beta_alt_r10 /mvp_beta_copyb /mvp_beta_ccopyb /mvp_beta_lccopyb /mvp_beta_lcupb
    /mvp_beta_redcb /mvp_beta_redccb /mvp_beta_redlcb /mvp_beta_redlc_indb.
  rw (mvp_compile_kx h1 h0 Σ kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.

Lemma mvp_copies_recb_tx Σ kn target md :
  mvp_copies_recb (hxf := h1) Σ kn target md = mvp_copies_recb (hxf := h0) Σ kn target md.
Proof.
  rw /mvp_copies_recb (mvp_originals_kx h1 h0 Σ kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) (mvp_copies_kx h1 h0 Σ kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  reflexivity.
Qed.

Lemma mvp_upcopy_arg_mb_tx ue D target md kn caps ui a p :
  mvp_upcopy_arg_mb (hxf := h1) ue D target md kn caps ui a p = mvp_upcopy_arg_mb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_upcopy_arg_mb /mvp_ccopyref_arg_mb.
  rw (mvp_compile_kx h1 h0 D kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.

(** Run 49: outside this lemma the class is kept opaque for the tactic
    engine, so that a failed conversion between the two flag records (as in
    [try exact id]) does not unfold it down to the compiled target. *)
#[local] Transparent mvp_lamupc_arg_mb.
Lemma mvp_lamupc_arg_mb_tx ue D target md kn caps ui a p :
  mvp_lamupc_arg_mb (hxf := h1) ue D target md kn caps ui a p = mvp_lamupc_arg_mb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_lamupc_arg_mb /mvp_lamccopyref_arg_mb.
  rw (mvp_compile_kx h1 h0 D kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.
#[local] Opaque mvp_lamupc_arg_mb.
Lemma mvp_lamupx_arg_mb_tx ue D target md kn caps ui a p :
  mvp_lamupx_arg_mb (hxf := h1) ue D target md kn caps ui a p = mvp_lamupx_arg_mb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_lamupx_arg_mb.
  rw (mvp_compile_kx h1 h0 D kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.


Lemma mvp_arg_capb_tx ue D target md kn caps ui a p :
  mvp_arg_capb (hxf := h0) ue D target md kn caps ui a p = true -> mvp_arg_capb (hxf := h1) ue D target md kn caps ui a p = true.
Proof.
  rw /mvp_arg_capb.
  rw mvp_arg_r14_capb_tx.
  destruct (mvp_arg_r14_capb (hxf := h0) ue D target md kn caps ui a p); [reflexivity|].
  change (mvp_hole_x_mb (hxf := h1) D target md caps ui a p) with (mvp_hole_x_mb (hxf := h0) D target md caps ui a p).
  destruct (mvp_hole_x_mb (hxf := h0) D target md caps ui a p); [reflexivity|].
  rw (mvp_s2_arg_mb_tx _ _ _ _ _ _ _ _).
  destruct (mvp_s2_arg_mb (hxf := h0) ue D target md caps ui a p); [reflexivity|].
  change (@mvp_lx h1) with (@mvp_lx h0). rw mvp_upcopy_arg_mb_tx.
  destruct (if @mvp_lx h0 then mvp_upcopy_arg_mb (hxf := h0) ue D target md kn caps ui a p else false);
    [reflexivity|].
  change (@mvp_ox h1) with (@mvp_ox h0). change (@mvp_px h1) with (@mvp_px h0).
  destruct (if @mvp_ox h0 then mvp_open_arg_wb ue D md (@mvp_px h0) caps ui a p else false); [reflexivity|].
  change (@mvp_tx h0) with false. change (@mvp_tx h1) with true. cbv iota.
  change (@mvp_gx h1) with (@mvp_gx h0). rw mvp_lamupc_arg_mb_tx.
  change (@mvp_ax h1) with (@mvp_ax h0). rw mvp_lamupx_arg_mb_tx.
  intros hg. rw hg. exact (mvp_if_tt _).
Qed.

(** With [ue = None] the telescope arm is contained in the first one. *)
Lemma mvp_arg_r14_capb_of_clamn ue D target md kn caps ui a p :
  mvp_clamn_arg_mb ue D target md caps ui a p = true ->
  mvp_arg_r14_capb (hxf := h0) ue D target md kn caps ui a p = true.
Proof.
  intros e. rw /mvp_arg_r14_capb /mvp_arg_r10_capb /mvp_arg_s5_capb /mvp_arg_r9_capb e.
  rw ?orb_true_r. reflexivity.
Qed.

Lemma mvp_arg_capb_tx_none D target md kn caps ui a p :
  mvp_arg_capb (hxf := h1) None D target md kn caps ui a p = mvp_arg_capb (hxf := h0) None D target md kn caps ui a p.
Proof.
  rw /mvp_arg_capb.
  rw mvp_arg_r14_capb_tx.
  destruct (mvp_arg_r14_capb (hxf := h0) None D target md kn caps ui a p) eqn:e14; [reflexivity|].
  change (mvp_hole_x_mb (hxf := h1) D target md caps ui a p) with (mvp_hole_x_mb (hxf := h0) D target md caps ui a p).
  destruct (mvp_hole_x_mb (hxf := h0) D target md caps ui a p); [reflexivity|].
  rw (mvp_s2_arg_mb_tx _ _ _ _ _ _ _ _).
  destruct (mvp_s2_arg_mb (hxf := h0) None D target md caps ui a p); [reflexivity|].
  change (@mvp_lx h1) with (@mvp_lx h0). rw mvp_upcopy_arg_mb_tx.
  destruct (if @mvp_lx h0 then mvp_upcopy_arg_mb (hxf := h0) None D target md kn caps ui a p else false);
    [reflexivity|].
  change (@mvp_ox h1) with (@mvp_ox h0). change (@mvp_px h1) with (@mvp_px h0).
  destruct (if @mvp_ox h0 then mvp_open_arg_wb None D md (@mvp_px h0) caps ui a p else false); [reflexivity|].
  change (@mvp_tx h0) with false. change (@mvp_tx h1) with true. cbv iota.
  mvp_none_false (mvp_lamupc_arg_mb_none (hxf := h1) None D target md kn caps ui a p eq_refl).
  mvp_none_false (mvp_lamupc_arg_mb_none (hxf := h0) None D target md kn caps ui a p eq_refl).
  mvp_none_false (mvp_lamupx_arg_mb_none (hxf := h1) None D target md kn caps ui a p eq_refl).
  mvp_none_false (mvp_lamupx_arg_mb_none (hxf := h0) None D target md kn caps ui a p eq_refl).
  rw !mvp_if_ff.
  rw (mvp_clamn_arg_db_none None D target md _ _ caps ui a p eq_refl).
  rw /mvp_clamn_arg_ib mvp_clamn_ib_none.
  destruct (mvp_clamn_mb None D target md caps [] a (subst_instance ui (decl_type p))) eqn:ec; [|reflexivity].
  rw (mvp_arg_r14_capb_of_clamn None D target md kn caps ui a p ec) in e14. discriminate e14.
Qed.

Lemma mvp_args_r11_capb_tx ue D target md kn caps k cmd :
  mvp_args_r11_capb (hxf := h0) ue D target md kn caps k cmd = true -> mvp_args_r11_capb (hxf := h1) ue D target md kn caps k cmd = true.
Proof.
  rw /mvp_args_r11_capb. change (@mvp_wx h1) with (@mvp_wx h0). try change (mvp_cap_tel_wb (hxf := h1)) with (mvp_cap_tel_wb (hxf := h0)). move=> /andP [ha ->].
  rw (forallb2_mono_px _ _ (mvp_arg_capb_tx ue D target md kn caps k.1.2) _ _ ha). reflexivity.
Qed.

Lemma mvp_args_r11_capb_tx_none D target md kn caps k cmd :
  mvp_args_r11_capb (hxf := h1) None D target md kn caps k cmd = mvp_args_r11_capb (hxf := h0) None D target md kn caps k cmd.
Proof.
  rw /mvp_args_r11_capb. change (@mvp_wx h1) with (@mvp_wx h0). try change (mvp_cap_tel_wb (hxf := h1)) with (mvp_cap_tel_wb (hxf := h0)).
  have e := forallb2_ext_px (mvp_arg_capb (hxf := h1) None D target md kn caps k.1.2)
    (mvp_arg_capb (hxf := h0) None D target md kn caps k.1.2) (mvp_arg_capb_tx_none D target md kn caps k.1.2)
    k.2 (List.rev cmd.(ind_params)).
  exact (f_equal2 andb e eq_refl).
Qed.

Lemma mvp_dargs_go_tx ue D target md kn caps ui : forall args prev safe ps,
  mvp_dargs_go (hxf := h0) ue D target md kn caps ui prev safe args ps = true ->
  mvp_dargs_go (hxf := h1) ue D target md kn caps ui prev safe args ps = true.
Proof.
  induction args as [|a args IH]; intros prev safe [|p ps]; cbn [mvp_dargs_go]; [exact id|exact id|exact id|].
  change (@mvp_nx h1) with (@mvp_nx h0).
  move=> /andP [/andP [/andP [-> ->] ha] hr]. rw (mvp_arg_capb_tx _ _ _ _ _ _ _ _ _ ha).
  rw (IH _ _ _ hr). reflexivity.
Qed.

Lemma mvp_dargs_go_tx_none D target md kn caps ui : forall args prev safe ps,
  mvp_dargs_go (hxf := h1) None D target md kn caps ui prev safe args ps =
  mvp_dargs_go (hxf := h0) None D target md kn caps ui prev safe args ps.
Proof.
  induction args as [|a args IH]; intros prev safe [|p ps]; cbn [mvp_dargs_go]; [reflexivity|reflexivity|reflexivity|].
  change (@mvp_nx h1) with (@mvp_nx h0). rw mvp_arg_capb_tx_none.
  rw IH. reflexivity.
Qed.

Lemma mvp_args_capb_tx ue D target md kn caps k cmd :
  mvp_args_capb (hxf := h0) ue D target md kn caps k cmd = true -> mvp_args_capb (hxf := h1) ue D target md kn caps k cmd = true.
Proof.
  rw /mvp_args_capb /mvp_dargs_capb. move=> /orP [hr|/andP [hd hw]].
  - rw (mvp_args_r11_capb_tx _ _ _ _ _ _ _ _ hr). reflexivity.
  - rw (mvp_dargs_go_tx _ _ _ _ _ _ _ _ _ _ _ hd). change (@mvp_wx h1) with (@mvp_wx h0). try change (mvp_cap_tel_wb (hxf := h1)) with (mvp_cap_tel_wb (hxf := h0)). rw hw. apply orb_true_r.
Qed.

Lemma mvp_args_capb_tx_none D target md kn caps k cmd :
  mvp_args_capb (hxf := h1) None D target md kn caps k cmd = mvp_args_capb (hxf := h0) None D target md kn caps k cmd.
Proof.
  rw /mvp_args_capb /mvp_dargs_capb mvp_args_r11_capb_tx_none mvp_dargs_go_tx_none. reflexivity.
Qed.

Lemma mvp_container_capb_atl_tx ue Σ kn k cmd target md :
  mvp_container_capb_atl (hxf := h0) ue Σ kn k cmd target md = true ->
  mvp_container_capb_atl (hxf := h1) ue Σ kn k cmd target md = true.
Proof.
  rw /mvp_container_capb_atl. cbv zeta.
  rw (mvp_key_caps_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  rw mvp_beta_alt_tx. change (@mvp_wx h1) with (@mvp_wx h0). try change (mvp_cap_tel_wb (hxf := h1)) with (mvp_cap_tel_wb (hxf := h0)).
  destruct (closedu_instance 0 k.1.2); [|discriminate].
  destruct (mvp_args_capb (hxf := h0) ue Σ target md kn _ k cmd) eqn:ha; [|discriminate].
  rw (mvp_args_capb_tx _ _ _ _ _ _ _ _ ha). exact id.
Qed.

Lemma mvp_container_capb_atl_tx_none Σ kn k cmd target md :
  mvp_container_capb_atl (hxf := h1) None Σ kn k cmd target md = mvp_container_capb_atl (hxf := h0) None Σ kn k cmd target md.
Proof.
  rw /mvp_container_capb_atl. cbv zeta.
  rw (mvp_key_caps_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  rw mvp_beta_alt_tx. change (@mvp_wx h1) with (@mvp_wx h0). try change (mvp_cap_tel_wb (hxf := h1)) with (mvp_cap_tel_wb (hxf := h0)).
  rw mvp_args_capb_tx_none. reflexivity.
Qed.

Lemma mvp_container_capb_tx Σ kn k cmd target md :
  mvp_container_capb (hxf := h0) Σ kn k cmd target md = true -> mvp_container_capb (hxf := h1) Σ kn k cmd target md = true.
Proof.
  rw /mvp_container_capb mvp_container_capb_atl_tx_none.
  destruct (mvp_container_capb_atl (hxf := h0) None Σ kn k cmd target md); [reflexivity|].
  exact (mvp_container_capb_atl_tx _ _ _ _ _ _ _).
Qed.

Lemma mvp_key_ue_tx Σ kn k cmd target md :
  mvp_key_ue (hxf := h1) Σ kn k cmd target md = mvp_key_ue (hxf := h0) Σ kn k cmd target md.
Proof. rw /mvp_key_ue mvp_container_capb_atl_tx_none. reflexivity. Qed.

Lemma mvp_copy_capb_tx Σ kn target md :
  mvp_copy_capb (hxf := h0) Σ kn target md = true -> mvp_copy_capb (hxf := h1) Σ kn target md = true.
Proof.
  rw /mvp_copy_capb.
  rw (mvp_keys_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  rw mvp_copies_recb_tx.
  rw (mvp_caps_closedb_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  move=> /andP [/andP [hk ->] ->]. rw andb_true_r andb_true_r.
  apply forallb_forall. intros k hin. move: (proj1 (forallb_forall _ _) hk k hin).
  destruct (mvp_container Σ k) as [cmd|]; [|exact id]. exact (mvp_container_capb_tx _ _ _ _ _ _).
Qed.

Lemma mvp_s2_keys_okb_tx Σ kn target md :
  mvp_s2_keys_okb (hxf := h1) Σ kn target md = mvp_s2_keys_okb (hxf := h0) Σ kn target md.
Proof. by rw (mvp_s2_keys_okb_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Lemma mvp_tbl_fok_tx Σ target md kn :
  mvp_tbl_fok (hxf := h1) Σ target md kn = mvp_tbl_fok (hxf := h0) Σ target md kn.
Proof. rw /mvp_tbl_fok (mvp_key_caps_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) (mvp_keys_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity. Qed.
End TxMono.
