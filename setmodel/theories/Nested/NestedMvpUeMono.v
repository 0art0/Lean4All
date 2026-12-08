(** * Run 127 (D126-2): universe-option monotonicity of the key checks

    The final acceptance gives the order check [mvp_order_gb] at the key
    universe option ([None] or [Some (mvp_levels md cmd)],
    [mvp_born_okb_final_key]) and the argument and index checks at the
    entry universe option ([None] or [Some (Lf T)],
    [mvp_born_okb_final_entry]), while the constructor theorems take one
    option.  The smallest bridge, without any level-set inclusion:
    - [mvp_order_gb] reads the option only through its shape
      ([mvp_copy_late_lt]: [Some _] adds an alternative, the level set is
      not read), so it is monotone along [mvp_ue_shape_le];
    - the capture telescope [mvp_cap_tel_wb] and the index check
      [mvp_copy_indices_wb] at [None] hold at every option (at [None] they
      are their old, level-free tests; [mvp_ufreeb] only grows).
    The common option is then the entry one when it is [Some _], the key
    one otherwise ([mvp_ue_join]). *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMvpCompile NestedMvpInfer NestedMvpILead
  NestedMvpTarget NestedMvpCvLead NestedMvpLateG.
Set Default Goal Selector "!".

Import PCUICEnvironment.

Definition mvp_ue_shape_le (ue1 ue2 : option LevelSet.t) : Prop :=
  match ue1, ue2 with
  | None, _ => True
  | Some _, Some _ => True
  | Some _, None => False
  end.

(** The common option of an entry option [ue] and a key option [uk]. *)
Definition mvp_ue_join (ue uk : option LevelSet.t) : option LevelSet.t :=
  match ue with Some L => Some L | None => uk end.

Lemma mvp_ue_join_ok ue uk G : mvp_ue_ok ue G -> mvp_ue_ok uk G -> mvp_ue_ok (mvp_ue_join ue uk) G.
Proof. by destruct ue. Qed.

Lemma mvp_ue_join_shape ue uk : mvp_ue_shape_le uk (mvp_ue_join ue uk).
Proof. by destruct ue, uk. Qed.

(** An argument option below the theorem option: [None] or itself. *)
Lemma mvp_ue_ok_below ue ua G : ua = None \/ ua = ue -> mvp_ue_ok ue G -> mvp_ue_ok ua G.
Proof. move=> hua h. case: hua => ->; [exact I|exact h]. Qed.

Lemma mvp_ufreeb_none ue t : mvp_ufreeb None t -> mvp_ufreeb ue t.
Proof. destruct ue as [L|]; cbn; [by move=> ->|exact id]. Qed.

Section Mono.
Context {cf : checker_flags} {orc : mvp_orc} {hxf : mvp_hxf}.

Lemma mvp_cap_telescope_okb_none ue D caps :
  mvp_cap_telescope_okb None D caps -> mvp_cap_telescope_okb ue D caps.
Proof.
  rw /mvp_cap_telescope_okb. move=> /forallb_forall h. apply/forallb_forall => nb hnb.
  move: (h nb hnb). rw /mvp_cap_binder_okb.
  move=> /andP [/andP [/andP [/andP [h1 h2] h3] h4] h5].
  by rw h1 (mvp_ufreeb_none ue _ h2) h3 h4 h5.
Qed.

Lemma mvp_cap_tel_wb_none ue D w caps : mvp_cap_tel_wb None D w caps -> mvp_cap_tel_wb ue D w caps.
Proof.
  move=> h. apply mvp_cap_tel_wb_of_okb. apply mvp_cap_telescope_okb_none.
  move: h. rw /mvp_cap_tel_wb. case e: (mvp_cap_telescope_okb None D caps) => //.
  case: w => //=. rw /mvp_cap_telescope_wb. move=> /forallb_forall h.
  move: e. rw /mvp_cap_telescope_okb. move=> /negbT /negP; elim. apply/forallb_forall => nb hnb.
  move: (h nb hnb). rw /mvp_cap_binder_wb.
  by case: (mvp_cap_binder_okb None D nb).
Qed.

Lemma mvp_cap_tel_wb_below ue ua D w caps : ua = None \/ ua = ue ->
  mvp_cap_tel_wb ua D w caps -> mvp_cap_tel_wb ue D w caps.
Proof. move=> hua. case: hua => ->; [apply mvp_cap_tel_wb_none|exact id]. Qed.

Lemma mvp_copy_ixb_none ue Σ k bc : mvp_copy_ixb None Σ k bc -> mvp_copy_ixb ue Σ k bc.
Proof.
  rw /mvp_copy_ixb. move=> /orP [->|/andP [h1 /forallb_forall h2]] //.
  apply/orP; right. rw h1 /=. apply/forallb_forall => d hd. exact (mvp_ufreeb_none ue _ (h2 d hd)).
Qed.

Lemma mvp_copy_ix_cvb_none cv ue Σ k bc : mvp_copy_ix_cvb cv None Σ k bc -> mvp_copy_ix_cvb cv ue Σ k bc.
Proof.
  rw /mvp_copy_ix_cvb. move=> /orP [/orP [h|->]|/andP [h1 /forallb_forall h2]].
  - by rw (mvp_copy_ixb_none ue _ _ _ h).
  - by rw orbT.
  - rw h1 /=. apply/orP; right. apply/forallb_forall => d hd. exact (mvp_ufreeb_none ue _ (h2 d hd)).
Qed.

Lemma mvp_copy_ix_wb_none w cv ue Σ k bc : mvp_copy_ix_wb w cv None Σ k bc -> mvp_copy_ix_wb w cv ue Σ k bc.
Proof.
  rw /mvp_copy_ix_wb. case e: (mvp_copy_ix_cvb cv None Σ k bc).
  - by rw (mvp_copy_ix_cvb_none cv ue Σ k bc e).
  - by case: w.
Qed.

Lemma mvp_copy_indices_wb_none w cv ue Σ k cmd :
  mvp_copy_indices_wb w cv None Σ k cmd -> mvp_copy_indices_wb w cv ue Σ k cmd.
Proof.
  rw /mvp_copy_indices_wb. move=> /forallb_forall h. apply/forallb_forall => bc hbc.
  exact (mvp_copy_ix_wb_none w cv ue Σ k bc (h bc hbc)).
Qed.

Lemma mvp_copy_late_lt_shape ue1 ue2 Σ target cmd k A q d : mvp_ue_shape_le ue1 ue2 ->
  mvp_copy_late_lt ue1 Σ target cmd k A q d -> mvp_copy_late_lt ue2 Σ target cmd k A q d.
Proof.
  rw /mvp_copy_late_lt. case: mvp_fx => //.
  destruct ue1, ue2; cbn => // _ h. by rw h.
Qed.

Lemma mvp_order_gb_shape lsc ue1 ue2 Σ target C k cmd : mvp_ue_shape_le ue1 ue2 ->
  mvp_order_gb lsc ue1 Σ target C k cmd -> mvp_order_gb lsc ue2 Σ target C k cmd.
Proof.
  move=> hs. rw /mvp_order_gb. move=> h0. apply/forallb_forall => b hb. apply/forallb_forall => c hc.
  move/forallb_forall: h0 => /(_ b hb) /forallb_forall /(_ c hc). cbv zeta. move/andP => [h1 h2].
  apply/andP; split; [|exact h2]. move: h1. case: mvp_copy_late_fieldsb => //.
  apply mvp_late_fieldsb_g_mono. intros q d. rw /mvp_late_lt_g.
  case e: (mvp_copy_late_lt ue1 Σ target cmd k _ q d).
  - by rw (mvp_copy_late_lt_shape ue1 ue2 Σ target cmd k _ q d hs e).
  - by case: (mvp_copy_late_lt ue2 Σ target cmd k _ q d).
Qed.

End Mono.
