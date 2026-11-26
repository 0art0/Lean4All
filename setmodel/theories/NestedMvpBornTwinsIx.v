(** * Run 135 (D134-2): the order check with the lead at [mvp_late_cv3], and
    the old-key check against the G2 key set

    - [mvp_orig_orderb4]: [mvp_orig_orderb3] whose lead part reads the late
      oracle [mvp_late_cv3] (the lead part of [mvp_orig_orderb3] reads
      [mvp_late_cve]/[mvp_gate_cv] and refuses on convSpec0 under A' at the
      first-occurrence rows of conv_Fix, conv_CoFix, conv_fix_up and
      conv_cofix_up: the delta gap [mvp_cv_d11] of run 129).  Implied by the
      old check ([mvp_orig_orderb4_of_3]); its lead part gives
      [mvp_orig_lead_cvb] at [mvp_late_cv3] ([mvp_orig_orderb4_lead]).
    - [mvp_born_oldkeyb_ix]: [mvp_born_oldkeyb] over the G2 keys
      [mvp_keys_k_ix] with the G2 captures [mvp_key_caps_k_ix], the base
      read in the G2 key list; [mvp_born_oldkeyb_ix_at] is the twin of
      [mvp_born_oldkeyb_at].  Not read by the gate. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpCompile NestedMvpInfer NestedMvpIContainer
  NestedMvpTarget NestedMvpShare NestedMvpBorn NestedMvpBornGxS NestedMvpBornOrigCv NestedMvpCapT NestedMvpBornIxW NestedMvpBornIxW
  NestedMvpBornBodiesFinal NestedMvpCompileIx NestedMvpShareIx NestedMvpIndexed3.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Section TwinsIx.
Context {orc : mvp_orc} {hxf : mvp_hxf}.

Definition mvp_orig_orderb4 (Σ : global_declarations) kn target md : bool :=
  mvp_late_okb_d mvp_dx (mvp_late_cv3 Σ kn md) Σ kn target md &&
  mvp_orig_lead_cvb (mvp_late_cv3 Σ kn md) Σ kn target md.

Lemma mvp_orig_orderb4_of_3 Σ kn target md : mvp_orig_orderb3 Σ kn target md -> mvp_orig_orderb4 Σ kn target md.
Proof.
  rewrite /mvp_orig_orderb3 /mvp_orig_orderb4. move=> /andP [h1 h2]. rewrite h1 /=.
  apply (mvp_orig_lead_cvb_mono _ _ (mvp_late_cv3_of_late Σ kn md)).
  exact (mvp_orig_lead_dvb_late _ _ _ (mvp_gate_cv_late_e _ Σ kn md) _ _ _ _ h2).
Qed.

Lemma mvp_orig_orderb4_late Σ kn target md : mvp_orig_orderb4 Σ kn target md ->
  mvp_late_okb_d mvp_dx (mvp_late_cv3 Σ kn md) Σ kn target md.
Proof. by move=> /andP []. Qed.

Lemma mvp_orig_orderb4_lead Σ kn target md : mvp_orig_orderb4 Σ kn target md ->
  mvp_orig_lead_cvb (mvp_late_cv3 Σ kn md) Σ kn target md.
Proof. by move=> /andP []. Qed.

(** The G2 old-key check. *)
Definition mvp_born_oldkeyb_ix (D : global_declarations) kn target md (T : mvp_btab) : bool :=
  let ik := mvp_inner_keys_ix D kn target md in
  let keys := mvp_keys_k_ix D kn target md ik in
  forallb (fun k => match mvp_container D k with
    | Some cmd => existsb (fun k0 => k == k0) (mvp_bkeys T) &&
        (mvp_base_in D keys k =? mvp_base_in D (mvp_bkeys T) k) &&
        forallb2 mvp_binder_eqb (mvp_key_caps_k_ix D kn target md ik k) (mvp_bcaps T k) &&
        mvp_cap_sorts_okb_t mvp_cap_sort_okb_u (mvp_bcaps T k) k.1.2 cmd &&
        forallb (fun bc => negb (Sort.is_propositional bc.(ind_sort)@[k.1.2])) cmd.(ind_bodies)
    | None => true end) keys.

Lemma mvp_born_oldkeyb_ix_at D kn target md T k cmd : mvp_born_oldkeyb_ix D kn target md T ->
  In k (mvp_keys_k_ix D kn target md (mvp_inner_keys_ix D kn target md)) -> mvp_container D k = Some cmd ->
  [/\ In k (mvp_bkeys T),
      mvp_base_in D (mvp_keys_k_ix D kn target md (mvp_inner_keys_ix D kn target md)) k = mvp_base_in D (mvp_bkeys T) k,
      mvp_key_caps_k_ix D kn target md (mvp_inner_keys_ix D kn target md) k = mvp_bcaps T k,
      mvp_cap_sorts_okb_t mvp_cap_sort_okb_u (mvp_bcaps T k) k.1.2 cmd &
      forallb (fun bc => negb (Sort.is_propositional bc.(ind_sort)@[k.1.2])) cmd.(ind_bodies)].
Proof.
  move=> /forallb_forall h hk hc. move: (h k hk). rewrite hc.
  move=> /andP [/andP [/andP [/andP [he /Nat.eqb_eq hb] hcp] hs] hn]. split; [|exact hb| |exact hs|exact hn].
  - apply existsb_exists in he as [k0 [hin e]]. apply eqb_eq in e. by subst k0.
  - exact (mvp_binders_eqb_eq _ _ hcp).
Qed.

End TwinsIx.
