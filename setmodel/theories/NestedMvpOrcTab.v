(** * Run 107: a lift oracle read from a precomputed answer table

    [mvp_orc_memo ϕ pairs tbl] ([NestedMvpInfer]) decides its candidate pairs
    with [leq0_universe_check ϕ] each time it is built; on the constraints of
    the quoted typing environment one query costs about 100 s (run 106), so a
    measurement that rebuilds it, or a run that tries several oracles, pays
    the whole table every time.

    [mvp_orc_tab ok tbl] accepts a lift exactly when the pair is listed in
    [ok].  It is sound for [leq_sort ϕ] as soon as every pair of [ok] passes
    the certified checker ([mvp_up_tab_sound]): the table is a certificate,
    checked once by a boolean, and the oracle itself never runs the checker.
    On a certified table it accepts the same lifts as [mvp_orc_memo ϕ ok tbl]
    ([mvp_up_tab_memo_le], [mvp_up_memo_tab_le]).  Nothing is wired into the
    gate.

    [mvp_tab_certw ϕ okw] certifies each pair against a SUBSET of [ϕ]: the
    constraints whose levels all lie in a level set [W] given with the pair
    (untrusted, typically the levels below the right-hand side).  Validity
    over a subset implies validity over [ϕ] ([leq_sort_subset]), whatever [W]
    is; on the quoted typing environment this replaces a query over all its
    constraints by a query over the few that can matter
    ([mvp_up_tabw_sound]). *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes UniversesDec Environment.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SetModel Require Import NestedMvpInfer.

Definition mvp_tab_certb (ϕ : UnivConstraintSet.t) (ok : list (Sort.t × Sort.t)) : bool :=
  let chk := leq0_universe_check ϕ in
  forallb (fun p => mvp_sort_leqb chk p.1 p.2) ok.

Definition mvp_orc_tab (ok : list (Sort.t × Sort.t)) (tbl : list (term × term × mvp_ctrace)) : mvp_orc :=
  {| mvp_upb := fun s s' => existsb (fun p => (p.1 == s) && (p.2 == s')) ok; mvp_tbl := tbl;
     mvp_extb := true; mvp_fasb := false |}.

Lemma mvp_tab_mem ok s s' :
  existsb (fun p : Sort.t × Sort.t => (p.1 == s) && (p.2 == s')) ok -> In (s, s') ok.
Proof.
  move=> /existsb_exists [[a b] [hin heq]]. cbn in heq.
  destruct (eqb_spec a s) as [e1|]; [|discriminate]. destruct (eqb_spec b s') as [e2|]; [|discriminate].
  now subst a b.
Qed.

Lemma mvp_up_tab_sound ϕ ok tbl : mvp_tab_certb ϕ ok -> @mvp_up_sound (mvp_orc_tab ok tbl) ϕ.
Proof.
  rewrite /mvp_tab_certb => /forallb_forall hok s s' /= hm.
  have hin := mvp_tab_mem _ _ _ hm. specialize (hok _ hin). cbn in hok.
  exact (mvp_up_check_sound ϕ tbl s s' hok).
Qed.

Lemma mvp_up_tab_fas_sound ϕ ok tbl : mvp_tab_certb ϕ ok -> @mvp_up_sound (mvp_orc_fas (mvp_orc_tab ok tbl)) ϕ.
Proof. intros h. apply mvp_up_fas_sound. now apply mvp_up_tab_sound. Qed.

Lemma mvp_up_tab_memo_le ϕ ok tbl : mvp_tab_certb ϕ ok -> mvp_up_le (mvp_orc_tab ok tbl) (mvp_orc_memo ϕ ok tbl).
Proof.
  rewrite /mvp_tab_certb => /forallb_forall hok. split; [|split; cbn; auto].
  intros s s' hm. cbn. apply existsb_exists. exists (s, s'). split; [|cbn; now rewrite !eqb_refl].
  apply filter_In. have hin := mvp_tab_mem _ _ _ hm. split; [exact hin|exact (hok _ hin)].
Qed.

Lemma mvp_up_memo_tab_le ϕ ok tbl : mvp_up_le (mvp_orc_memo ϕ ok tbl) (mvp_orc_tab ok tbl).
Proof.
  split; [|split; cbn; auto]. intros s s'. cbn. move=> /existsb_exists [p [hin heq]].
  apply existsb_exists. exists p. split; [|exact heq]. now apply filter_In in hin as [].
Qed.

(** Certification against restricted constraint sets. *)
Definition mvp_cstr_in (W : LevelSet.t) (c : UnivConstraint.t) : bool :=
  LevelSet.subset (Universe.levels c.1.1) W && LevelSet.subset (Universe.levels c.2) W.

Definition mvp_restrict (W : LevelSet.t) (ϕ : UnivConstraintSet.t) : UnivConstraintSet.t :=
  UnivConstraintSet.filter (mvp_cstr_in W) ϕ.

Lemma mvp_restrict_sub W ϕ : UnivConstraintSet.Subset (mvp_restrict W ϕ) ϕ.
Proof. intros c hc. now apply UnivConstraintSet.filter_spec in hc as []; [|intros ? ? ->]. Qed.

Definition mvp_tab_certw (ϕ : UnivConstraintSet.t) (okw : list ((Sort.t × Sort.t) × LevelSet.t)) : bool :=
  forallb (fun p => mvp_sort_leqb (leq0_universe_check (mvp_restrict p.2 ϕ)) p.1.1 p.1.2) okw.

Lemma mvp_up_tabw_sound ϕ okw tbl : mvp_tab_certw ϕ okw -> @mvp_up_sound (mvp_orc_tab (map fst okw) tbl) ϕ.
Proof.
  rewrite /mvp_tab_certw => /forallb_forall hok s s' /= hm.
  have hin := mvp_tab_mem _ _ _ hm. apply in_map_iff in hin as [[[a b] W] [e hin]]. cbn in e. injection e as -> ->.
  specialize (hok _ hin). cbn in hok.
  apply (leq_sort_subset _ _ _ _ (mvp_restrict_sub W ϕ)).
  exact (mvp_up_check_sound (mvp_restrict W ϕ) tbl s s' hok).
Qed.

Lemma mvp_up_tabw_fas_sound ϕ okw tbl : mvp_tab_certw ϕ okw ->
  @mvp_up_sound (mvp_orc_fas (mvp_orc_tab (map fst okw) tbl)) ϕ.
Proof. intros h. apply mvp_up_fas_sound. now apply mvp_up_tabw_sound. Qed.

(** The table obtained by keeping the candidates that certify is certified
    (the probe builds its table this way). *)
Definition mvp_tab_filterw (ϕ : UnivConstraintSet.t) (V : list ((Sort.t × Sort.t) × LevelSet.t)) :=
  filter (fun pw => mvp_tab_certw ϕ [pw]) V.

Lemma mvp_tab_filterw_cert ϕ V : mvp_tab_certw ϕ (mvp_tab_filterw ϕ V).
Proof.
  rewrite /mvp_tab_certw /mvp_tab_filterw. apply forallb_forall => x /filter_In [_ h].
  cbn in h. now move/andP: h => [h _].
Qed.

Lemma mvp_up_tab_filterw_sound ϕ V tbl :
  @mvp_up_sound (mvp_orc_fas (mvp_orc_tab (map fst (mvp_tab_filterw ϕ V)) tbl)) ϕ.
Proof. apply mvp_up_tabw_fas_sound, mvp_tab_filterw_cert. Qed.
