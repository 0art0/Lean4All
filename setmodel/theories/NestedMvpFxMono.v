(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import List ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations
 NestedSupportedTarget NestedMvpCompile ModelNestedBlockRealization NestedMvpInfer NestedMvpILead NestedMvpConv NestedMvpCvLead NestedMvpInferX.
From MetaRocq.SetModel Require Import NestedMvpTarget NestedMvpShare NestedMvpShareChecks NestedMvpOxMono.

(** ** Run 58: the capture checks are monotone in the twenty-first switch
    [mvp_fx].  Its only reader is the late-field test [mvp_copy_late_lt] of
    the third β arm [mvp_beta_key_okb_wyl] (a lazy widening: the run 18
    test, then the leading-context test [mvp_copy_late_field1b]); the
    compiler and every other check do not read it. *)
Section FxMono.
Context {orc : mvp_orc} {ft : mvp_ftab} (h : mvp_hxf).
Abbreviation h0 := (mvp_fx_set false h).
Abbreviation h1 := (mvp_fx_set true h).

Lemma mvp_s2_arg_mb_fx ue D target md caps ui a p :
  mvp_s2_arg_mb (hxf := h1) ue D target md caps ui a p = mvp_s2_arg_mb (hxf := h0) ue D target md caps ui a p.
Proof.
  rw /mvp_s2_arg_mb. change (@mvp_ssw h1) with (@mvp_ssw h0). change (@mvp_ox h1) with (@mvp_ox h0). reflexivity.
Qed.

Lemma mvp_arg_r14_capb_fx ue D target md kn caps ui a p :
  mvp_arg_r14_capb (hxf := h1) ue D target md kn caps ui a p = mvp_arg_r14_capb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_arg_r14_capb /mvp_arg_r10_capb /mvp_arg_s5_capb /mvp_copyref_arg_mb /mvp_lamcopyref_arg_mb
    /mvp_ccopyref_arg_mb /mvp_lamccopyref_arg_mb.
  rw (mvp_compile_kx h1 h0 D kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.

Lemma mvp_beta_alt_fx ue Σ target md kn caps k cmd :
  mvp_beta_alt (hxf := h1) ue Σ target md kn caps k cmd = mvp_beta_alt (hxf := h0) ue Σ target md kn caps k cmd.
Proof.
  rw /mvp_beta_alt /mvp_beta_alt_r26 /mvp_beta_alt_r10 /mvp_beta_copyb /mvp_beta_ccopyb /mvp_beta_lccopyb /mvp_beta_lcupb
    /mvp_beta_redcb /mvp_beta_redccb /mvp_beta_redlcb /mvp_beta_redlc_indb.
  rw (mvp_compile_kx h1 h0 Σ kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.

Lemma mvp_copies_recb_fx Σ kn target md :
  mvp_copies_recb (hxf := h1) Σ kn target md = mvp_copies_recb (hxf := h0) Σ kn target md.
Proof.
  rw /mvp_copies_recb (mvp_originals_kx h1 h0 Σ kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) (mvp_copies_kx h1 h0 Σ kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  reflexivity.
Qed.

Lemma mvp_upcopy_arg_mb_fx ue D target md kn caps ui a p :
  mvp_upcopy_arg_mb (hxf := h1) ue D target md kn caps ui a p = mvp_upcopy_arg_mb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_upcopy_arg_mb /mvp_ccopyref_arg_mb.
  rw (mvp_compile_kx h1 h0 D kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.

#[local] Transparent mvp_lamupc_arg_mb.
Lemma mvp_lamupc_arg_mb_fx ue D target md kn caps ui a p :
  mvp_lamupc_arg_mb (hxf := h1) ue D target md kn caps ui a p = mvp_lamupc_arg_mb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_lamupc_arg_mb /mvp_lamccopyref_arg_mb.
  rw (mvp_compile_kx h1 h0 D kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.
#[local] Opaque mvp_lamupc_arg_mb.

Lemma mvp_lamupx_arg_mb_fx ue D target md kn caps ui a p :
  mvp_lamupx_arg_mb (hxf := h1) ue D target md kn caps ui a p = mvp_lamupx_arg_mb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_lamupx_arg_mb.
  rw (mvp_compile_kx h1 h0 D kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.

Lemma mvp_arg_capb_fx ue D target md kn caps ui a p :
  mvp_arg_capb (hxf := h1) ue D target md kn caps ui a p = mvp_arg_capb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw !mvp_arg_capb_orb.
  rw mvp_arg_r14_capb_fx.
  change (mvp_hole_x_mb (hxf := h1) D target md caps ui a p) with (mvp_hole_x_mb (hxf := h0) D target md caps ui a p).
  rw (mvp_s2_arg_mb_fx _ _ _ _ _ _ _ _).
  change (@mvp_lx h1) with (@mvp_lx h0). rw mvp_upcopy_arg_mb_fx.
  change (@mvp_ox h1) with (@mvp_ox h0). change (@mvp_px h1) with (@mvp_px h0).
  change (@mvp_tx h1) with (@mvp_tx h0). change (@mvp_dx h1) with (@mvp_dx h0).
  change (@mvp_gx h1) with (@mvp_gx h0). rw mvp_lamupc_arg_mb_fx mvp_lamupx_arg_mb_fx.
  change (@mvp_ax h1) with (@mvp_ax h0). reflexivity.
Qed.

Lemma mvp_args_r11_capb_fx ue D target md kn caps k cmd :
  mvp_args_r11_capb (hxf := h0) ue D target md kn caps k cmd = true -> mvp_args_r11_capb (hxf := h1) ue D target md kn caps k cmd = true.
Proof.
  rw /mvp_args_r11_capb. change (@mvp_wx h1) with (@mvp_wx h0). try change (mvp_cap_tel_wb (hxf := h1)) with (mvp_cap_tel_wb (hxf := h0)). move=> /andP [ha ->].
  rw (forallb2_mono_ox _ _ (fun a p e => eq_trans (mvp_arg_capb_fx ue D target md kn caps k.1.2 a p) e) _ _ ha). reflexivity.
Qed.

Lemma mvp_dargs_go_fx ue D target md kn caps ui : forall args prev safe ps,
  mvp_dargs_go (hxf := h0) ue D target md kn caps ui prev safe args ps = true ->
  mvp_dargs_go (hxf := h1) ue D target md kn caps ui prev safe args ps = true.
Proof.
  induction args as [|a args IH]; intros prev safe [|p ps]; cbn [mvp_dargs_go]; [exact id|exact id|exact id|].
  change (@mvp_nx h1) with (@mvp_nx h0). rw mvp_arg_capb_fx.
  move=> /andP [h1' hr]. rw h1' (IH _ _ _ hr). reflexivity.
Qed.

Lemma mvp_args_capb_fx ue D target md kn caps k cmd :
  mvp_args_capb (hxf := h0) ue D target md kn caps k cmd = true -> mvp_args_capb (hxf := h1) ue D target md kn caps k cmd = true.
Proof.
  rw /mvp_args_capb /mvp_dargs_capb. move=> /orP [hr|/andP [hd hw]].
  - rw (mvp_args_r11_capb_fx _ _ _ _ _ _ _ _ hr). reflexivity.
  - rw (mvp_dargs_go_fx _ _ _ _ _ _ _ _ _ _ _ hd). change (@mvp_wx h1) with (@mvp_wx h0). try change (mvp_cap_tel_wb (hxf := h1)) with (mvp_cap_tel_wb (hxf := h0)). rw hw. apply orb_true_r.
Qed.

(** The β side: [mvp_fx] is read only by the late-field test. *)
Lemma mvp_copy_late_lt_fx ue Σ target cmd k A q d :
  mvp_copy_late_lt (hxf := h0) ue Σ target cmd k A q d -> mvp_copy_late_lt (hxf := h1) ue Σ target cmd k A q d.
Proof.
  rw {1}/mvp_copy_late_lt. change (@mvp_fx h0) with false. cbv iota.
  exact (mvp_copy_late_lt_of (hxf := h1) ue Σ target cmd k A q d).
Qed.

Lemma mvp_beta_key_okb_wyl_fx ue Σ target md yx alt fd m cd k cmd :
  mvp_beta_key_okb_wyl (hxf := h0) ue Σ target md yx alt fd m cd k cmd ->
  mvp_beta_key_okb_wyl (hxf := h1) ue Σ target md yx alt fd m cd k cmd.
Proof.
  rw /mvp_beta_key_okb_wyl. move=> /andP [ha hi]. apply/andP; split; [|exact hi].
  apply/(mvp_ctors_allb_spec cmd _) => bc c hb hc.
  have hA := proj1 (mvp_ctors_allb_spec cmd _) ha bc c hb hc. cbv beta in hA |- *.
  exact (mvp_beta_fieldsb_wl_mono ue Σ target md _ _ (mvp_copy_late_lt_fx ue Σ target cmd k _) _ _ _ _ _ _ _ _ hA).
Qed.

Lemma mvp_container_capb_atl_fx ue Σ kn k cmd target md :
  mvp_container_capb_atl (hxf := h0) ue Σ kn k cmd target md = true ->
  mvp_container_capb_atl (hxf := h1) ue Σ kn k cmd target md = true.
Proof.
  rw /mvp_container_capb_atl. cbv zeta.
  rw (mvp_key_caps_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  rw mvp_beta_alt_fx. change (@mvp_wx h1) with (@mvp_wx h0). try change (mvp_cap_tel_wb (hxf := h1)) with (mvp_cap_tel_wb (hxf := h0)).
  change (@mvp_yx h1) with (@mvp_yx h0). change (@mvp_bx h1) with (@mvp_bx h0).
  destruct (closedu_instance 0 k.1.2); [|discriminate].
  destruct (mvp_args_capb (hxf := h0) ue Σ target md kn _ k cmd) eqn:ha; [|discriminate].
  rw (mvp_args_capb_fx _ _ _ _ _ _ _ _ ha).
  destruct (mvp_ctors_allb cmd (mvp_rec_fields_okb k.1.1 cmd 0)); [|discriminate].
  destruct (mvp_ctors_allb cmd (mvp_rec_sorts_okb k.1.1 cmd 0)); [|discriminate].
  destruct (mvp_lead_yb _ _ _ _); [|discriminate].
  destruct (mvp_copy_indices_wb _ _ _ _ _ _); [|discriminate].
  destruct (mvp_beta_key_okb_y _ _ _ _ _ _ _ _ _ _ _); [exact id|].
  destruct (@mvp_bx h0); [|exact id]. exact (mvp_beta_key_okb_wyl_fx _ _ _ _ _ _ _ _ _ _ _).
Qed.

Lemma mvp_container_capb_fx Σ kn k cmd target md :
  mvp_container_capb (hxf := h0) Σ kn k cmd target md = true -> mvp_container_capb (hxf := h1) Σ kn k cmd target md = true.
Proof.
  rw /mvp_container_capb.
  destruct (mvp_container_capb_atl (hxf := h0) None Σ kn k cmd target md) eqn:e0.
  - rw (mvp_container_capb_atl_fx _ _ _ _ _ _ _ e0). reflexivity.
  - destruct (mvp_container_capb_atl (hxf := h1) None Σ kn k cmd target md); [reflexivity|].
    exact (mvp_container_capb_atl_fx _ _ _ _ _ _ _).
Qed.

Lemma mvp_copy_capb_fx Σ kn target md :
  mvp_copy_capb (hxf := h0) Σ kn target md = true -> mvp_copy_capb (hxf := h1) Σ kn target md = true.
Proof.
  rw /mvp_copy_capb.
  rw (mvp_keys_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  rw mvp_copies_recb_fx.
  rw (mvp_caps_closedb_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  move=> /andP [/andP [hk ->] ->]. rw andb_true_r andb_true_r.
  apply forallb_forall. intros k hin. move: (proj1 (forallb_forall _ _) hk k hin).
  destruct (mvp_container Σ k) as [cmd|]; [|exact id]. exact (mvp_container_capb_fx _ _ _ _ _ _).
Qed.

Lemma mvp_s2_keys_okb_fx Σ kn target md :
  mvp_s2_keys_okb (hxf := h1) Σ kn target md = mvp_s2_keys_okb (hxf := h0) Σ kn target md.
Proof. by rw (mvp_s2_keys_okb_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Lemma mvp_tbl_fok_fx Σ target md kn :
  mvp_tbl_fok (hxf := h1) Σ target md kn = mvp_tbl_fok (hxf := h0) Σ target md kn.
Proof. rw /mvp_tbl_fok (mvp_key_caps_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) (mvp_keys_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity. Qed.
End FxMono.
