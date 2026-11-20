(** * Run 95: the born index check over the whole syntax (D95-1 candidate)

    The run 95 diagnosis (handoff, run 95 block) found that, at the table
    level set [mvp_tab_levels], every remaining universe failure of the n3
    born field check [mvp_born_ixcvb] is structural.  The offending index
    terms and telescope types have no level outside the set, but they contain
    [tApp], [tUp], [tLambda], [tCase], ..., which [mvp_levels_okb] (and
    [mvp_univ_free]) refuse.  This file gives the variant whose universe
    conjuncts use [mvp_ufreeb_all] ([on_universes] over the whole syntax,
    NestedMvpBornLevels.v):
    - [mvp_born_ixcvb_a], implied by the old check ([mvp_born_ixcvb_a_of]),
      with the same soundness statement as [mvp_born_ixcvb_sound]
      ([mvp_born_ixcvb_a_sound], the same hypotheses);
    - the n3 field checks over it: [mvp_born_fieldb_n3a],
      [mvp_born_fields_okb_n3a], [mvp_born_allb_n3a(_k)], with
      [mvp_born_fieldb_n3a_inst] (the analogue of [mvp_born_fieldb_n3_inst])
      and [mvp_born_fields_okb_n3a_nth];
    - [mvp_born_okb_n3a]: the run 95 table-set acceptance
      [mvp_born_okb_n3_t] with this field check.
    The consumers of [mvp_born_fieldb_n3_inst] still read the old check; moving
    them is the remaining step (handoff §1).  Nothing upstream changes. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICClosed PCUICTyping
  PCUICGuardSpecification PCUICWfUniverses.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax
  NestedMvpCompile NestedMvpCvLead NestedMvpTarget NestedMvpInfer NestedMvpIContainer
  NestedMvpCtorTyping NestedMvpShare NestedMvpBorn NestedMvpBornChecks NestedMvpConv
  NestedMvpBornIxC NestedMvpBornBeta2 NestedMvpBornNu NestedMvpShareChecks NestedMvpBornChecksN3 NestedMvpBornLevels.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Local Abbreviation bres := (option (mvp_btab * inductive * mvp_key * list term)).

Section IxAll.
Context {cf : checker_flags} {orc : mvp_orc}.
Context (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool)
  (cv : context -> Sort.t -> term -> term -> bool).

Definition mvp_born_ixcvb_a (ue : option LevelSet.t) (Γ : context) (T : mvp_btab) (k' : mvp_key)
  (bc : one_inductive_body) (idx : list term) : bool :=
  let Δ := mvp_bixk_ixtele T k' bc in
  mvp_inst_check_cvi lk oki cv Γ idx Δ && forallb (mvp_ufreeb_all ue) idx &&
  forallb (fun d => mvp_ufreeb_all ue d.(decl_type)) Δ.

Lemma mvp_born_ixcvb_a_of ue Γ T k' bc idx :
  mvp_born_ixcvb lk oki cv ue Γ T k' bc idx -> mvp_born_ixcvb_a ue Γ T k' bc idx.
Proof.
  rw /mvp_born_ixcvb /mvp_born_ixcvb_a. move=> /andP [/andP [h1 h2] h3].
  rw h1 /=. apply/andP; split.
  - apply forallb_forall => t ht. apply mvp_ufreeb_all_of. exact (proj1 (forallb_forall _ _) h2 t ht).
  - apply forallb_forall => d hd. apply mvp_ufreeb_all_of. exact (proj1 (forallb_forall _ _) h3 d hd).
Qed.

Context {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect} (Σ : global_env_ext) (wfΣ : wf Σ)
  (hlk : forall k, lk k = lookup_env Σ.1 k)
  (hoki : forall ud u, oki ud u -> forallb (wf_universeb Σ) u -> consistent_instance_ext Σ ud u)
  {hup : mvp_up_sound (global_constraints Σ.1)}
  (hcv : mvp_cv_sound Σ cv).

Theorem mvp_born_ixcvb_a_sound ue (hue : mvp_ue_ok ue (global_ext_levels Σ)) Γ T k' bc idx :
  mvp_born_ixcvb_a ue Γ T k' bc idx -> wf_local Σ Γ ->
  ctx_inst (typing Σ) Γ idx (mvp_bixk_ixtele T k' bc).
Proof.
  rw /mvp_born_ixcvb_a. move=> /andP [/andP [hc hts] hΔ] hw.
  have hu1 : forallb (wf_universes Σ) idx.
  { apply forallb_forall. intros t ht. move/forallb_forall: hts => /(_ t ht).
    exact (mvp_ufreeb_all_wf Σ ue t hue). }
  have hu2 : forallb (fun d => wf_universes Σ d.(decl_type)) (mvp_bixk_ixtele T k' bc).
  { apply forallb_forall. intros d hd. move/forallb_forall: hΔ => /(_ d hd).
    exact (mvp_ufreeb_all_wf Σ ue _ hue). }
  eapply ctx_inst_impl;
    [exact (mvp_inst_check_cvi_sound lk oki Σ wfΣ hlk hoki cv hcv Γ _ _ hc hw hu1 hu2)|].
  intros t U [ht _]. exact ht.
Qed.

End IxAll.

(** *** The n3 born field check over [mvp_born_ixcvb_a] *)
Section FieldA.
Context {cf : checker_flags} {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.
Context (sb : bool) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Context (ik keys : list mvp_key) (mt : mutual_inductive_body) (norigs : nat).
Context (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool)
  (cv : context -> Sort.t -> term -> term -> bool) (ue : option LevelSet.t).
Context (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (kc : list nested_binder) (Tc : context).

Let bat := mvp_bixk_at_n2 sb Σ target md T C cmd k kc Tc.
Let fctx := mvp_bixk_fctx_n3 sb Σ target md ik keys mt norigs T C cmd k kc Tc.

Definition mvp_born_ixcv_at_n3a (q : nat) (r : bres) : bool :=
  match r with
  | Some (_, ind', k', idx) =>
    match mvp_bcontainer Σ ind' with
    | Some (_, b) => mvp_born_ixcvb_a lk oki cv ue (fctx q) T k' b idx
    | None => false
    end
  | None => false
  end.

Definition mvp_born_fieldb_n3a (q : nat) (d : context_decl) : bool :=
  let r := bat q d.(decl_type) in
  mvp_born_ixcv_at_n3a q r && mvp_born_sortb_n3 sb Σ target T C cmd k kc q d r &&
  match r with Some (_, _, _, idx) => mvp_born_capb_n3 sb Σ target md T C cmd k kc Tc q idx | None => false end.

Fixpoint mvp_born_fields_okb_n3a (q : nat) (F : context) : bool :=
  match F with
  | [] => true
  | d :: F =>
    match bat q d.(decl_type) with
    | Some _ => mvp_born_fieldb_n3a q d
    | None => true
    end && mvp_born_fields_okb_n3a (S q) F
  end.

Lemma mvp_born_fieldb_n3a_of q d :
  mvp_born_fieldb_n3 sb Σ target md ik keys mt norigs lk oki cv ue T C cmd k kc Tc q d -> mvp_born_fieldb_n3a q d.
Proof.
  rw /mvp_born_fieldb_n3 /mvp_born_fieldb_n3a /mvp_born_ixcv_at_n3 /mvp_born_ixcv_at_n3a.
  rw -/bat -/fctx.
  destruct (bat q d.(decl_type)) as [[[[T' ind'] k'] idx]|]; [|by rw /= ?andbF].
  destruct (mvp_bcontainer Σ ind') as [[c' b]|]; [|by rw /= ?andbF].
  move=> /andP [/andP [h1 h2] h3]. by rw (mvp_born_ixcvb_a_of _ _ _ _ _ _ _ _ _ h1) h2 h3.
Qed.

Lemma mvp_born_fieldb_n3a_inst q d : mvp_born_fieldb_n3a q d ->
  ∑ T' ind' k' idx c' b, (bat q d.(decl_type) = Some (T', ind', k', idx)) ×
    (mvp_bcontainer Σ ind' = Some (c', b)) × mvp_born_ixcvb_a lk oki cv ue (fctx q) T k' b idx.
Proof.
  rw /mvp_born_fieldb_n3a /mvp_born_ixcv_at_n3a.
  destruct (bat q d.(decl_type)) as [[[[T' ind'] k'] idx]|]; [|by rw /= ?andbF ?andFb].
  destruct (mvp_bcontainer Σ ind') as [[c' b]|] eqn:e; [|by rw /= ?andbF ?andFb].
  move=> /andP [/andP [h _] _]. by exists T', ind', k', idx, c', b.
Qed.

Lemma mvp_born_fields_okb_n3a_nth q F i d : mvp_born_fields_okb_n3a q F -> nth_error F i = Some d ->
  isSome (bat (q + i) d.(decl_type)) -> mvp_born_fieldb_n3a (q + i) d.
Proof.
  induction F as [|d0 F IH] in q, i |- *; [by destruct i|]. cbn.
  move/andP => [h1 h2]. destruct i as [|i]; cbn.
  - move=> [= <-]. rw Nat.add_0_r. by destruct bat.
  - intros hn. rw -Nat.add_succ_comm. exact (IH _ _ h2 hn).
Qed.

Lemma mvp_born_fields_okb_n3a_of q F :
  mvp_born_fields_okb_n3 sb Σ target md ik keys mt norigs lk oki cv ue T C cmd k kc Tc q F ->
  mvp_born_fields_okb_n3a q F.
Proof.
  induction F as [|d F IH] in q |- *; [done|]. cbn. rw -/bat.
  move/andP => [h1 h2]. apply/andP; split; [|exact (IH _ h2)].
  destruct (bat q d.(decl_type)); [exact (mvp_born_fieldb_n3a_of _ _ h1)|done].
Qed.
End FieldA.

Section AllA.
Context {cf : checker_flags} {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.
Context (sb : bool) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).

Definition mvp_born_allb_n3a_k (ik keys : list mvp_key) (mt : mutual_inductive_body) (norigs : nat)
  lk oki cv ue (T : mvp_btab) (k : mvp_key) : bool :=
  match mvp_container Σ k with
  | Some cmd => let kc := mvp_bcaps T k in
    forallb (fun b => forallb (fun c => let Tc := List.rev c.(cstr_args) in
      mvp_born_fields_okb_n3a sb Σ target md ik keys mt norigs lk oki cv ue T k.1.1 cmd k kc Tc 0 Tc) b.(ind_ctors)) cmd.(ind_bodies)
  | None => true
  end.

Definition mvp_born_allb_n3a lk oki cv ue (b : mvp_bshared) : bool :=
  forallb (mvp_born_allb_n3a_k b.(bsh_sh).(msh_ik) b.(bsh_sh).(msh_keys) b.(bsh_mt) #|b.(bsh_sh).(msh_origs)|
    lk oki cv ue b.(bsh_T)) (mvp_bkeys b.(bsh_T)).

Lemma mvp_born_allb_n3a_of lk oki cv ue b :
  mvp_born_allb_n3 sb Σ target md lk oki cv ue b -> mvp_born_allb_n3a lk oki cv ue b.
Proof.
  rw /mvp_born_allb_n3 /mvp_born_allb_n3a. move/forallb_forall => h.
  apply forallb_forall => k hk. move: (h k hk). rw /mvp_born_allb_n3_k /mvp_born_allb_n3a_k.
  destruct mvp_container as [cmd|]; [|done].
  move/forallb_forall => h1. apply forallb_forall => bd hb. move/forallb_forall: (h1 bd hb) => h2.
  apply forallb_forall => c hc. apply mvp_born_fields_okb_n3a_of; exact (h2 c hc).
Qed.

(** The n3 acceptance at the table set with the whole-syntax field check. *)
Definition mvp_born_okb_n3a lk oki cv (b : mvp_bshared) : bool :=
  let L := mvp_tab_levels Σ md b.(bsh_T) in
  if mvp_bixk_closedb_n2 sb Σ target md b.(bsh_T) then
  if mvp_born_allb_n3a lk oki cv (Some L) b then
  if mvp_born_ctorsb_n3 sb Σ target md b.(bsh_sh).(msh_keys) b.(bsh_T) then
  if mvp_born_consb_t Σ md b.(bsh_sh).(msh_keys) b.(bsh_T) then
  if mvp_born_keyb_n3 sb Σ kn target md b then
  if mvp_copies_validb_bsh Σ kn target md b then
  if mvp_copy_capb_n3_l sb Σ kn target md L b then mvp_origs_validb_bsh kn target md b
  else false else false else false else false else false else false else false.

Lemma mvp_born_okb_n3a_of lk oki cv b :
  mvp_born_okb_n3_t sb Σ kn target md lk oki cv b -> mvp_born_okb_n3a lk oki cv b.
Proof.
  rw /mvp_born_okb_n3_t /mvp_born_okb_n3a.
  destruct mvp_bixk_closedb_n2; [|done].
  destruct (mvp_born_allb_n3 _ _ _ _ _ _ _ _ _) eqn:e; [|done].
  by rw (mvp_born_allb_n3a_of _ _ _ _ _ e).
Qed.
End AllA.
