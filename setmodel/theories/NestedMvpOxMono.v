(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import List ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations
 NestedSupportedTarget NestedMvpCompile ModelNestedBlockRealization NestedMvpInfer NestedMvpILead NestedMvpConv NestedMvpCvLead NestedMvpInferX.
From MetaRocq.SetModel Require Import NestedMvpTarget NestedMvpShare NestedMvpShareChecks.

(** * Run 35: the flag record and the eighth switch [mvp_ox]

    Two groups of facts about how the checks of NestedMvpTarget.v and
    NestedMvpShareChecks.v depend on the flag record [mvp_hxf].

    - The compiled block reads the record only through the six switches
      [mvp_kx], [mvp_cx], [mvp_ux], [mvp_sx], [mvp_wx], [mvp_nx]
      ([mvp_compile_kx], formerly in ModelNestedEnv.v; its two components
      [mvp_originals_kx], [mvp_copies_kx] and the capture check of the
      fields [mvp_caps_okb_kx] are stated separately).
    - The capture checks are monotone in the eighth switch [mvp_ox]
      (Section [OxMono]).

    This file is not part of the trusted gate text: it only proves facts
    about it. *)

(** ** The compiled block and the flag record *)

Lemma mvp_originals_kx (h1 h2 : mvp_hxf) Σ kn tg md :
  @mvp_kx h1 = @mvp_kx h2 ->
  @mvp_cx h1 = @mvp_cx h2 ->
  @mvp_ux h1 = @mvp_ux h2 ->
  @mvp_sx h1 = @mvp_sx h2 ->
  @mvp_wx h1 = @mvp_wx h2 ->
  @mvp_nx h1 = @mvp_nx h2 ->
  mvp_originals (hxf := h1) Σ kn tg md = mvp_originals (hxf := h2) Σ kn tg md.
Proof. destruct h1 as [a k c x s w n o q], h2 as [b k' c' x' s' w' n' o' q']. cbn. intros -> -> -> -> -> ->. reflexivity. Qed.

Lemma mvp_copies_kx {ft : mvp_ftab} (h1 h2 : mvp_hxf) Σ kn tg md :
  @mvp_kx h1 = @mvp_kx h2 ->
  @mvp_cx h1 = @mvp_cx h2 ->
  @mvp_ux h1 = @mvp_ux h2 ->
  @mvp_sx h1 = @mvp_sx h2 ->
  @mvp_wx h1 = @mvp_wx h2 ->
  @mvp_nx h1 = @mvp_nx h2 ->
  mvp_copies (hxf := h1) Σ kn tg md = mvp_copies (hxf := h2) Σ kn tg md.
Proof. destruct h1 as [a k c x s w n o q], h2 as [b k' c' x' s' w' n' o' q']. cbn. intros -> -> -> -> -> ->. reflexivity. Qed.

Lemma mvp_caps_okb_kx (h1 h2 : mvp_hxf) Σ kn tg md :
  @mvp_kx h1 = @mvp_kx h2 ->
  @mvp_cx h1 = @mvp_cx h2 ->
  @mvp_ux h1 = @mvp_ux h2 ->
  @mvp_sx h1 = @mvp_sx h2 ->
  @mvp_wx h1 = @mvp_wx h2 ->
  @mvp_nx h1 = @mvp_nx h2 ->
  mvp_caps_okb (hxf := h1) Σ kn tg md = mvp_caps_okb (hxf := h2) Σ kn tg md.
Proof. destruct h1 as [a k c x s w n o q], h2 as [b k' c' x' s' w' n' o' q']. cbn. intros -> -> -> -> -> ->. reflexivity. Qed.

Lemma mvp_compile_kx {ft : mvp_ftab} (h1 h2 : mvp_hxf) Σ kn tg md :
  @mvp_kx h1 = @mvp_kx h2 ->
  @mvp_cx h1 = @mvp_cx h2 ->
  @mvp_ux h1 = @mvp_ux h2 ->
  @mvp_sx h1 = @mvp_sx h2 ->
  @mvp_wx h1 = @mvp_wx h2 ->
  @mvp_nx h1 = @mvp_nx h2 ->
  mvp_compile (hxf := h1) Σ kn tg md = mvp_compile (hxf := h2) Σ kn tg md.
Proof.
  intros e1 e2 e3 e4 e5 e6. rewrite /mvp_compile.
  rewrite (mvp_originals_kx h1 h2 _ _ _ _ e1 e2 e3 e4 e5 e6) (mvp_copies_kx h1 h2 _ _ _ _ e1 e2 e3 e4 e5 e6). reflexivity.
Qed.

(** ** The capture checks are monotone in the eighth switch [mvp_ox]
    (read only by [mvp_s2_arg_mb], through [mvp_clam0_wb]).  The checks that
    do not read it depend on the record through the compiled block
    ([mvp_compile_kx]) and through other fields.  With the
    universe-free mode ([ue = None]) the widened leaf is false
    ([mvp_clam0_ib_none]), so the mode of a key ([mvp_key_ue]) does not
    depend on the switch.  The equalities are proved by rewriting with
    [mvp_compile_kx] below the unfolded definitions, not by converting the
    two instances of a whole check (which costs seconds per lemma). *)
Section OxMono.
Context {orc : mvp_orc} {ft : mvp_ftab} (h : mvp_hxf).
Notation h0 := (mvp_ox_set false h).
Notation h1 := (mvp_ox_set true h).

Lemma mvp_clam0_ib_none D target md caps a : forall T, mvp_clam0_ib None D target md caps a T = false.
Proof.
  induction a; intros T; cbn [mvp_clam0_ib]; try reflexivity.
  - destruct T; try reflexivity.
    match goal with |- (if ?c then _ else _) = _ => destruct c; [|reflexivity] end. exact (IHa _).
  - destruct T; try reflexivity.
    match goal with |- (if ?c then _ else _) = _ => destruct c; [|reflexivity] end.
    destruct (nth_error _ _); [|reflexivity]. cbv zeta.
    match goal with |- (if ?c then _ else _) = _ => destruct c; reflexivity end.
Qed.

Lemma mvp_s2_arg_mb_ox ue D target md caps ui a p :
  mvp_s2_arg_mb (hxf := h0) ue D target md caps ui a p = true -> mvp_s2_arg_mb (hxf := h1) ue D target md caps ui a p = true.
Proof.
  rewrite /mvp_s2_arg_mb. change (@mvp_ssw h1) with (@mvp_ssw h0). destruct (@mvp_ssw h0); [|discriminate].
  destruct (mvp_noup a); [discriminate|]. exact (mvp_clam0_wb_mono _ _ _ _ _ _ _ _).
Qed.

Lemma mvp_s2_arg_mb_ox_none D target md caps ui a p :
  mvp_s2_arg_mb (hxf := h1) None D target md caps ui a p = mvp_s2_arg_mb (hxf := h0) None D target md caps ui a p.
Proof.
  rewrite /mvp_s2_arg_mb. change (@mvp_ssw h1) with (@mvp_ssw h0). destruct (@mvp_ssw h0); [|reflexivity].
  destruct (mvp_noup a); [reflexivity|]. rewrite /mvp_clam0_wb.
  destruct (mvp_clam0_mb _ _ _ _ _ _ _); [reflexivity|]. exact (mvp_clam0_ib_none _ _ _ _ _ _).
Qed.

Lemma mvp_arg_r14_capb_ox ue D target md kn caps ui a p :
  mvp_arg_r14_capb (hxf := h1) ue D target md kn caps ui a p = mvp_arg_r14_capb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rewrite /mvp_arg_r14_capb /mvp_arg_r10_capb /mvp_arg_s5_capb /mvp_copyref_arg_mb /mvp_lamcopyref_arg_mb
    /mvp_ccopyref_arg_mb /mvp_lamccopyref_arg_mb.
  rewrite (mvp_compile_kx h1 h0 D kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.

Lemma mvp_beta_alt_ox ue Σ target md kn caps k cmd :
  mvp_beta_alt (hxf := h1) ue Σ target md kn caps k cmd = mvp_beta_alt (hxf := h0) ue Σ target md kn caps k cmd.
Proof.
  rewrite /mvp_beta_alt /mvp_beta_alt_r26 /mvp_beta_alt_r10 /mvp_beta_copyb /mvp_beta_ccopyb /mvp_beta_lccopyb
    /mvp_beta_redcb /mvp_beta_redccb /mvp_beta_redlcb /mvp_beta_redlc_indb.
  rewrite (mvp_compile_kx h1 h0 Σ kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.

Lemma mvp_copies_recb_ox Σ kn target md :
  mvp_copies_recb (hxf := h1) Σ kn target md = mvp_copies_recb (hxf := h0) Σ kn target md.
Proof.
  rewrite /mvp_copies_recb (mvp_originals_kx h1 h0 Σ kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) (mvp_copies_kx h1 h0 Σ kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  reflexivity.
Qed.

Lemma mvp_arg_capb_ox ue D target md kn caps ui a p :
  mvp_arg_capb (hxf := h0) ue D target md kn caps ui a p = true -> mvp_arg_capb (hxf := h1) ue D target md kn caps ui a p = true.
Proof.
  rewrite /mvp_arg_capb.
  rewrite mvp_arg_r14_capb_ox.
  destruct (mvp_arg_r14_capb (hxf := h0) ue D target md kn caps ui a p); [reflexivity|].
  change (mvp_hole_x_mb (hxf := h1) D target md caps ui a p) with (mvp_hole_x_mb (hxf := h0) D target md caps ui a p).
  destruct (mvp_hole_x_mb (hxf := h0) D target md caps ui a p); [reflexivity|].
  destruct (mvp_s2_arg_mb (hxf := h0) ue D target md caps ui a p) eqn:hs.
  - intros _. rewrite (mvp_s2_arg_mb_ox _ _ _ _ _ _ _ _ hs). reflexivity.
  - change (@mvp_ox h0) with false. cbv iota. discriminate.
Qed.

Lemma mvp_arg_capb_ox_none D target md kn caps ui a p :
  mvp_arg_capb (hxf := h1) None D target md kn caps ui a p = mvp_arg_capb (hxf := h0) None D target md kn caps ui a p.
Proof.
  rewrite /mvp_arg_capb.
  rewrite mvp_arg_r14_capb_ox.
  destruct (mvp_arg_r14_capb (hxf := h0) None D target md kn caps ui a p); [reflexivity|].
  change (mvp_hole_x_mb (hxf := h1) D target md caps ui a p) with (mvp_hole_x_mb (hxf := h0) D target md caps ui a p).
  destruct (mvp_hole_x_mb (hxf := h0) D target md caps ui a p); [reflexivity|].
  rewrite (mvp_s2_arg_mb_ox_none _ _ _ _ _ _ _).
  destruct (mvp_s2_arg_mb (hxf := h0) None D target md caps ui a p); [reflexivity|].
  change (@mvp_ox h0) with false. change (@mvp_ox h1) with true. cbv iota.
  exact (mvp_open_arg_wb_none None D md _ caps ui a p eq_refl).
Qed.

Lemma forallb2_mono_ox {A B} (p q : A -> B -> bool) : (forall a b, p a b = true -> q a b = true) ->
  forall l l', forallb2 p l l' = true -> forallb2 q l l' = true.
Proof.
  intros hpq. induction l as [|a l IH]; intros [|b l']; cbn [forallb2]; try exact id.
  move=> /andP [h1 h2]. rewrite (hpq _ _ h1) (IH _ h2). reflexivity.
Qed.

Lemma forallb2_ext_ox {A B} (p q : A -> B -> bool) : (forall a b, p a b = q a b) ->
  forall l l', forallb2 p l l' = forallb2 q l l'.
Proof.
  intros hpq. induction l as [|a l IH]; intros [|b l']; cbn [forallb2]; try reflexivity.
  rewrite (hpq a b) (IH l'). reflexivity.
Qed.

Lemma mvp_args_r11_capb_ox ue D target md kn caps k cmd :
  mvp_args_r11_capb (hxf := h0) ue D target md kn caps k cmd = true -> mvp_args_r11_capb (hxf := h1) ue D target md kn caps k cmd = true.
Proof.
  rewrite /mvp_args_r11_capb. change (@mvp_wx h1) with (@mvp_wx h0). move=> /andP [ha ->].
  rewrite (forallb2_mono_ox _ _ (mvp_arg_capb_ox ue D target md kn caps k.1.2) _ _ ha). reflexivity.
Qed.

Lemma mvp_args_r11_capb_ox_none D target md kn caps k cmd :
  mvp_args_r11_capb (hxf := h1) None D target md kn caps k cmd = mvp_args_r11_capb (hxf := h0) None D target md kn caps k cmd.
Proof.
  rewrite /mvp_args_r11_capb. change (@mvp_wx h1) with (@mvp_wx h0).
  rewrite (forallb2_ext_ox _ _ (mvp_arg_capb_ox_none D target md kn caps k.1.2)). reflexivity.
Qed.

Lemma mvp_dargs_go_ox ue D target md kn caps ui : forall args prev safe ps,
  mvp_dargs_go (hxf := h0) ue D target md kn caps ui prev safe args ps = true ->
  mvp_dargs_go (hxf := h1) ue D target md kn caps ui prev safe args ps = true.
Proof.
  induction args as [|a args IH]; intros prev safe [|p ps]; cbn [mvp_dargs_go]; try exact id.
  change (@mvp_nx h1) with (@mvp_nx h0).
  move=> /andP [/andP [/andP [-> ->] ha] hr]. rewrite (mvp_arg_capb_ox _ _ _ _ _ _ _ _ _ ha).
  rewrite (IH _ _ _ hr). reflexivity.
Qed.

Lemma mvp_dargs_go_ox_none D target md kn caps ui : forall args prev safe ps,
  mvp_dargs_go (hxf := h1) None D target md kn caps ui prev safe args ps =
  mvp_dargs_go (hxf := h0) None D target md kn caps ui prev safe args ps.
Proof.
  induction args as [|a args IH]; intros prev safe [|p ps]; cbn [mvp_dargs_go]; try reflexivity.
  change (@mvp_nx h1) with (@mvp_nx h0). rewrite mvp_arg_capb_ox_none.
  rewrite IH. reflexivity.
Qed.

Lemma mvp_args_capb_ox ue D target md kn caps k cmd :
  mvp_args_capb (hxf := h0) ue D target md kn caps k cmd = true -> mvp_args_capb (hxf := h1) ue D target md kn caps k cmd = true.
Proof.
  rewrite /mvp_args_capb /mvp_dargs_capb. move=> /orP [hr|/andP [hd hw]].
  - rewrite (mvp_args_r11_capb_ox _ _ _ _ _ _ _ _ hr). reflexivity.
  - rewrite (mvp_dargs_go_ox _ _ _ _ _ _ _ _ _ _ _ hd). change (@mvp_wx h1) with (@mvp_wx h0). rewrite hw. apply orb_true_r.
Qed.

Lemma mvp_args_capb_ox_none D target md kn caps k cmd :
  mvp_args_capb (hxf := h1) None D target md kn caps k cmd = mvp_args_capb (hxf := h0) None D target md kn caps k cmd.
Proof.
  rewrite /mvp_args_capb /mvp_dargs_capb mvp_args_r11_capb_ox_none mvp_dargs_go_ox_none. reflexivity.
Qed.

Lemma mvp_container_capb_atl_ox ue Σ kn k cmd target md :
  mvp_container_capb_atl (hxf := h0) ue Σ kn k cmd target md = true ->
  mvp_container_capb_atl (hxf := h1) ue Σ kn k cmd target md = true.
Proof.
  rewrite /mvp_container_capb_atl. cbv zeta.
  change (mvp_key_caps (hxf := h1) Σ kn target md k) with (mvp_key_caps (hxf := h0) Σ kn target md k).
  rewrite mvp_beta_alt_ox. change (@mvp_wx h1) with (@mvp_wx h0).
  destruct (closedu_instance 0 k.1.2); [|discriminate].
  destruct (mvp_args_capb (hxf := h0) ue Σ target md kn _ k cmd) eqn:ha; [|discriminate].
  rewrite (mvp_args_capb_ox _ _ _ _ _ _ _ _ ha). exact id.
Qed.

Lemma mvp_container_capb_atl_ox_none Σ kn k cmd target md :
  mvp_container_capb_atl (hxf := h1) None Σ kn k cmd target md = mvp_container_capb_atl (hxf := h0) None Σ kn k cmd target md.
Proof.
  rewrite /mvp_container_capb_atl. cbv zeta.
  change (mvp_key_caps (hxf := h1) Σ kn target md k) with (mvp_key_caps (hxf := h0) Σ kn target md k).
  rewrite mvp_beta_alt_ox. change (@mvp_wx h1) with (@mvp_wx h0).
  rewrite mvp_args_capb_ox_none. reflexivity.
Qed.

Lemma mvp_container_capb_ox Σ kn k cmd target md :
  mvp_container_capb (hxf := h0) Σ kn k cmd target md = true -> mvp_container_capb (hxf := h1) Σ kn k cmd target md = true.
Proof.
  rewrite /mvp_container_capb mvp_container_capb_atl_ox_none.
  destruct (mvp_container_capb_atl (hxf := h0) None Σ kn k cmd target md); [reflexivity|].
  exact (mvp_container_capb_atl_ox _ _ _ _ _ _ _).
Qed.

Lemma mvp_key_ue_ox Σ kn k cmd target md :
  mvp_key_ue (hxf := h1) Σ kn k cmd target md = mvp_key_ue (hxf := h0) Σ kn k cmd target md.
Proof. rewrite /mvp_key_ue mvp_container_capb_atl_ox_none. reflexivity. Qed.

Lemma mvp_copy_capb_ox Σ kn target md :
  mvp_copy_capb (hxf := h0) Σ kn target md = true -> mvp_copy_capb (hxf := h1) Σ kn target md = true.
Proof.
  rewrite /mvp_copy_capb.
  change (mvp_keys (hxf := h1) Σ kn target md) with (mvp_keys (hxf := h0) Σ kn target md).
  rewrite mvp_copies_recb_ox.
  change (mvp_caps_closedb (hxf := h1) Σ kn target md) with (mvp_caps_closedb (hxf := h0) Σ kn target md).
  move=> /andP [/andP [hk ->] ->]. rewrite andb_true_r andb_true_r.
  apply forallb_forall. intros k hin. move: (proj1 (forallb_forall _ _) hk k hin).
  destruct (mvp_container Σ k) as [cmd|]; [|exact id]. exact (mvp_container_capb_ox _ _ _ _ _ _).
Qed.

Lemma mvp_s2_keys_okb_ox Σ kn target md :
  mvp_s2_keys_okb (hxf := h1) Σ kn target md = mvp_s2_keys_okb (hxf := h0) Σ kn target md.
Proof. reflexivity. Qed.

Lemma mvp_tbl_fok_ox Σ target md kn :
  mvp_tbl_fok (hxf := h1) Σ target md kn = mvp_tbl_fok (hxf := h0) Σ target md kn.
Proof. reflexivity. Qed.
End OxMono.

(** ** Run 36 (P): the capture checks are monotone in the ninth switch
    [mvp_px] (read only by [mvp_arg_capb], through [mvp_open_arg_wb]).
    The same chain as Section [OxMono]; with [ue = None] the open class is
    false at both values ([mvp_open_arg_wb_none]). *)
Section PxMono.
Context {orc : mvp_orc} {ft : mvp_ftab} (h : mvp_hxf).
Notation h0 := (mvp_px_set false h).
Notation h1 := (mvp_px_set true h).



Lemma mvp_s2_arg_mb_px ue D target md caps ui a p :
  mvp_s2_arg_mb (hxf := h1) ue D target md caps ui a p = mvp_s2_arg_mb (hxf := h0) ue D target md caps ui a p.
Proof.
  rewrite /mvp_s2_arg_mb. change (@mvp_ssw h1) with (@mvp_ssw h0). change (@mvp_ox h1) with (@mvp_ox h0). reflexivity.
Qed.

Lemma mvp_arg_r14_capb_px ue D target md kn caps ui a p :
  mvp_arg_r14_capb (hxf := h1) ue D target md kn caps ui a p = mvp_arg_r14_capb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rewrite /mvp_arg_r14_capb /mvp_arg_r10_capb /mvp_arg_s5_capb /mvp_copyref_arg_mb /mvp_lamcopyref_arg_mb
    /mvp_ccopyref_arg_mb /mvp_lamccopyref_arg_mb.
  rewrite (mvp_compile_kx h1 h0 D kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.

Lemma mvp_beta_alt_px ue Σ target md kn caps k cmd :
  mvp_beta_alt (hxf := h1) ue Σ target md kn caps k cmd = mvp_beta_alt (hxf := h0) ue Σ target md kn caps k cmd.
Proof.
  rewrite /mvp_beta_alt /mvp_beta_alt_r26 /mvp_beta_alt_r10 /mvp_beta_copyb /mvp_beta_ccopyb /mvp_beta_lccopyb
    /mvp_beta_redcb /mvp_beta_redccb /mvp_beta_redlcb /mvp_beta_redlc_indb.
  rewrite (mvp_compile_kx h1 h0 Σ kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.

Lemma mvp_copies_recb_px Σ kn target md :
  mvp_copies_recb (hxf := h1) Σ kn target md = mvp_copies_recb (hxf := h0) Σ kn target md.
Proof.
  rewrite /mvp_copies_recb (mvp_originals_kx h1 h0 Σ kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) (mvp_copies_kx h1 h0 Σ kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  reflexivity.
Qed.

Lemma mvp_arg_capb_px ue D target md kn caps ui a p :
  mvp_arg_capb (hxf := h0) ue D target md kn caps ui a p = true -> mvp_arg_capb (hxf := h1) ue D target md kn caps ui a p = true.
Proof.
  rewrite /mvp_arg_capb.
  rewrite mvp_arg_r14_capb_px.
  destruct (mvp_arg_r14_capb (hxf := h0) ue D target md kn caps ui a p); [reflexivity|].
  change (mvp_hole_x_mb (hxf := h1) D target md caps ui a p) with (mvp_hole_x_mb (hxf := h0) D target md caps ui a p).
  destruct (mvp_hole_x_mb (hxf := h0) D target md caps ui a p); [reflexivity|].
  rewrite (mvp_s2_arg_mb_px _ _ _ _ _ _ _ _).
  destruct (mvp_s2_arg_mb (hxf := h0) ue D target md caps ui a p); [reflexivity|].
  change (@mvp_ox h1) with (@mvp_ox h0). destruct (@mvp_ox h0); [|exact id].
  change (@mvp_px h0) with false. change (@mvp_px h1) with true.
  intros hw. exact (mvp_open_arg_wb_mono ue D md caps ui a p hw true).
Qed.

Lemma mvp_arg_capb_px_none D target md kn caps ui a p :
  mvp_arg_capb (hxf := h1) None D target md kn caps ui a p = mvp_arg_capb (hxf := h0) None D target md kn caps ui a p.
Proof.
  rewrite /mvp_arg_capb.
  rewrite mvp_arg_r14_capb_px.
  destruct (mvp_arg_r14_capb (hxf := h0) None D target md kn caps ui a p); [reflexivity|].
  change (mvp_hole_x_mb (hxf := h1) D target md caps ui a p) with (mvp_hole_x_mb (hxf := h0) D target md caps ui a p).
  destruct (mvp_hole_x_mb (hxf := h0) D target md caps ui a p); [reflexivity|].
  rewrite (mvp_s2_arg_mb_px _ _ _ _ _ _ _ _).
  destruct (mvp_s2_arg_mb (hxf := h0) None D target md caps ui a p); [reflexivity|].
  change (@mvp_ox h1) with (@mvp_ox h0). destruct (@mvp_ox h0); [|reflexivity].
  rewrite (mvp_open_arg_wb_none None D md _ caps ui a p eq_refl) (mvp_open_arg_wb_none None D md _ caps ui a p eq_refl).
  reflexivity.
Qed.

Lemma forallb2_mono_px {A B} (p q : A -> B -> bool) : (forall a b, p a b = true -> q a b = true) ->
  forall l l', forallb2 p l l' = true -> forallb2 q l l' = true.
Proof.
  intros hpq. induction l as [|a l IH]; intros [|b l']; cbn [forallb2]; try exact id.
  move=> /andP [h1 h2]. rewrite (hpq _ _ h1) (IH _ h2). reflexivity.
Qed.

Lemma forallb2_ext_px {A B} (p q : A -> B -> bool) : (forall a b, p a b = q a b) ->
  forall l l', forallb2 p l l' = forallb2 q l l'.
Proof.
  intros hpq. induction l as [|a l IH]; intros [|b l']; cbn [forallb2]; try reflexivity.
  rewrite (hpq a b) (IH l'). reflexivity.
Qed.

Lemma mvp_args_r11_capb_px ue D target md kn caps k cmd :
  mvp_args_r11_capb (hxf := h0) ue D target md kn caps k cmd = true -> mvp_args_r11_capb (hxf := h1) ue D target md kn caps k cmd = true.
Proof.
  rewrite /mvp_args_r11_capb. change (@mvp_wx h1) with (@mvp_wx h0). move=> /andP [ha ->].
  rewrite (forallb2_mono_px _ _ (mvp_arg_capb_px ue D target md kn caps k.1.2) _ _ ha). reflexivity.
Qed.

Lemma mvp_args_r11_capb_px_none D target md kn caps k cmd :
  mvp_args_r11_capb (hxf := h1) None D target md kn caps k cmd = mvp_args_r11_capb (hxf := h0) None D target md kn caps k cmd.
Proof.
  rewrite /mvp_args_r11_capb. change (@mvp_wx h1) with (@mvp_wx h0).
  have e := forallb2_ext_px (mvp_arg_capb (hxf := h1) None D target md kn caps k.1.2)
    (mvp_arg_capb (hxf := h0) None D target md kn caps k.1.2) (mvp_arg_capb_px_none D target md kn caps k.1.2)
    k.2 (List.rev cmd.(ind_params)).
  exact (f_equal2 andb e eq_refl).
Qed.

Lemma mvp_dargs_go_px ue D target md kn caps ui : forall args prev safe ps,
  mvp_dargs_go (hxf := h0) ue D target md kn caps ui prev safe args ps = true ->
  mvp_dargs_go (hxf := h1) ue D target md kn caps ui prev safe args ps = true.
Proof.
  induction args as [|a args IH]; intros prev safe [|p ps]; cbn [mvp_dargs_go]; [exact id|exact id|exact id|].
  change (@mvp_nx h1) with (@mvp_nx h0).
  move=> /andP [/andP [/andP [-> ->] ha] hr]. rewrite (mvp_arg_capb_px _ _ _ _ _ _ _ _ _ ha).
  rewrite (IH _ _ _ hr). reflexivity.
Qed.

Lemma mvp_dargs_go_px_none D target md kn caps ui : forall args prev safe ps,
  mvp_dargs_go (hxf := h1) None D target md kn caps ui prev safe args ps =
  mvp_dargs_go (hxf := h0) None D target md kn caps ui prev safe args ps.
Proof.
  induction args as [|a args IH]; intros prev safe [|p ps]; cbn [mvp_dargs_go]; [reflexivity|reflexivity|reflexivity|].
  change (@mvp_nx h1) with (@mvp_nx h0). rewrite mvp_arg_capb_px_none.
  rewrite IH. reflexivity.
Qed.

Lemma mvp_args_capb_px ue D target md kn caps k cmd :
  mvp_args_capb (hxf := h0) ue D target md kn caps k cmd = true -> mvp_args_capb (hxf := h1) ue D target md kn caps k cmd = true.
Proof.
  rewrite /mvp_args_capb /mvp_dargs_capb. move=> /orP [hr|/andP [hd hw]].
  - rewrite (mvp_args_r11_capb_px _ _ _ _ _ _ _ _ hr). reflexivity.
  - rewrite (mvp_dargs_go_px _ _ _ _ _ _ _ _ _ _ _ hd). change (@mvp_wx h1) with (@mvp_wx h0). rewrite hw. apply orb_true_r.
Qed.

Lemma mvp_args_capb_px_none D target md kn caps k cmd :
  mvp_args_capb (hxf := h1) None D target md kn caps k cmd = mvp_args_capb (hxf := h0) None D target md kn caps k cmd.
Proof.
  rewrite /mvp_args_capb /mvp_dargs_capb mvp_args_r11_capb_px_none mvp_dargs_go_px_none. reflexivity.
Qed.

Lemma mvp_container_capb_atl_px ue Σ kn k cmd target md :
  mvp_container_capb_atl (hxf := h0) ue Σ kn k cmd target md = true ->
  mvp_container_capb_atl (hxf := h1) ue Σ kn k cmd target md = true.
Proof.
  rewrite /mvp_container_capb_atl. cbv zeta.
  change (mvp_key_caps (hxf := h1) Σ kn target md k) with (mvp_key_caps (hxf := h0) Σ kn target md k).
  rewrite mvp_beta_alt_px. change (@mvp_wx h1) with (@mvp_wx h0).
  destruct (closedu_instance 0 k.1.2); [|discriminate].
  destruct (mvp_args_capb (hxf := h0) ue Σ target md kn _ k cmd) eqn:ha; [|discriminate].
  rewrite (mvp_args_capb_px _ _ _ _ _ _ _ _ ha). exact id.
Qed.

Lemma mvp_container_capb_atl_px_none Σ kn k cmd target md :
  mvp_container_capb_atl (hxf := h1) None Σ kn k cmd target md = mvp_container_capb_atl (hxf := h0) None Σ kn k cmd target md.
Proof.
  rewrite /mvp_container_capb_atl. cbv zeta.
  change (mvp_key_caps (hxf := h1) Σ kn target md k) with (mvp_key_caps (hxf := h0) Σ kn target md k).
  rewrite mvp_beta_alt_px. change (@mvp_wx h1) with (@mvp_wx h0).
  rewrite mvp_args_capb_px_none. reflexivity.
Qed.

Lemma mvp_container_capb_px Σ kn k cmd target md :
  mvp_container_capb (hxf := h0) Σ kn k cmd target md = true -> mvp_container_capb (hxf := h1) Σ kn k cmd target md = true.
Proof.
  rewrite /mvp_container_capb mvp_container_capb_atl_px_none.
  destruct (mvp_container_capb_atl (hxf := h0) None Σ kn k cmd target md); [reflexivity|].
  exact (mvp_container_capb_atl_px _ _ _ _ _ _ _).
Qed.

Lemma mvp_key_ue_px Σ kn k cmd target md :
  mvp_key_ue (hxf := h1) Σ kn k cmd target md = mvp_key_ue (hxf := h0) Σ kn k cmd target md.
Proof. rewrite /mvp_key_ue mvp_container_capb_atl_px_none. reflexivity. Qed.

Lemma mvp_copy_capb_px Σ kn target md :
  mvp_copy_capb (hxf := h0) Σ kn target md = true -> mvp_copy_capb (hxf := h1) Σ kn target md = true.
Proof.
  rewrite /mvp_copy_capb.
  change (mvp_keys (hxf := h1) Σ kn target md) with (mvp_keys (hxf := h0) Σ kn target md).
  rewrite mvp_copies_recb_px.
  change (mvp_caps_closedb (hxf := h1) Σ kn target md) with (mvp_caps_closedb (hxf := h0) Σ kn target md).
  move=> /andP [/andP [hk ->] ->]. rewrite andb_true_r andb_true_r.
  apply forallb_forall. intros k hin. move: (proj1 (forallb_forall _ _) hk k hin).
  destruct (mvp_container Σ k) as [cmd|]; [|exact id]. exact (mvp_container_capb_px _ _ _ _ _ _).
Qed.

Lemma mvp_s2_keys_okb_px Σ kn target md :
  mvp_s2_keys_okb (hxf := h1) Σ kn target md = mvp_s2_keys_okb (hxf := h0) Σ kn target md.
Proof. reflexivity. Qed.

Lemma mvp_tbl_fok_px Σ target md kn :
  mvp_tbl_fok (hxf := h1) Σ target md kn = mvp_tbl_fok (hxf := h0) Σ target md kn.
Proof. reflexivity. Qed.
End PxMono.
