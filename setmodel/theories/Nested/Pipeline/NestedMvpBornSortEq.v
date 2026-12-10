(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes.
Require MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping MetaRocq.PCUIC.PCUICAst.
Require MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification.
Require MetaRocq.PCUIC.PCUICWfUniverses MetaRocq.SetModel.Nested.SupportedNestedSpec.
Require MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMutualSyntax.
Require MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpCvLead.
Require MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedMvpInfer.
Require MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpCtorTyping.
Require MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks MetaRocq.SetModel.Nested.NestedMvpConv.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxC MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxW.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBeta2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornNu.
Require MetaRocq.SetModel.Nested.NestedMvpShareChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecksN3.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornLevels MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxAll.
Require MetaRocq.SetModel.Nested.NestedMvpBetaChain Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
(** * Run 97 (D96-2): the born sort test up to the universe oracle

    [mvp_born_sortb_n3] compares the copy field sort [σ] with the capped copy
    sort by syntactic equality.  A one-sided [leq_sort] arm is NOT sound for
    the compiled field: [nested_field_target] compiles a born field to a bare
    [tInd] whose type is exactly [tSort] of the copy sort, the constructor
    telescope ([type_local_ctx]) requires the declared sort, and the typing
    system has no subsumptive cumulativity rule ([type_Conv] reads a
    conversion, [type_Up] needs an explicit lift node).  A strict inequality
    would need a [tUp] wrapper in the compiled field (handoff, D97-1).

    This file gives the two-sided arm: the sorts are compared by [mvp_seqb]
    ([s == s'] or [mvp_upb s s' && mvp_upb s' s]; NestedMvpBetaChain.v),
    which is sound for [eq_sort] ([mvp_seqb_sound]), hence for retyping at
    the other sort ([mvp_resort_ty], [type_Conv] + [conv_Sort]).
    - [mvp_born_sortb_n3e], implied by [mvp_born_sortb_n3]
      ([mvp_born_sortb_n3e_of]); soundness [mvp_born_sortb_n3e_sound] (eq_sort
      and equal relevance) and [mvp_born_sortb_n3e_retype];
    - [mvp_born_fieldb_n3e], [mvp_born_fields_okb_n3e], [mvp_born_allb_n3e(_k)]:
      the [n3a] checks with this sort test, each implied by its [n3a]
      counterpart, with [mvp_born_fieldb_n3e_inst] (same statement as
      [mvp_born_fieldb_n3a_inst]) and [mvp_born_fields_okb_n3e_nth];
    - [mvp_born_okb_n3e]: [mvp_born_okb_n3a] with this field check.
    Nothing upstream changes; decidable. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICClosed PCUICTyping
  PCUICGuardSpecification PCUICWfUniverses.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax
  NestedMvpCompile NestedMvpCvLead NestedMvpTarget NestedMvpInfer NestedMvpIContainer
  NestedMvpCtorTyping NestedMvpShare NestedMvpBorn NestedMvpBornChecks NestedMvpConv
  NestedMvpBornIxC NestedMvpBornIxW NestedMvpBornBeta2 NestedMvpBornNu NestedMvpShareChecks NestedMvpBornChecksN3
  NestedMvpBornLevels NestedMvpBornIxAll NestedMvpBetaChain.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Local Abbreviation bres := (option (mvp_btab * inductive * mvp_key * list term)).

(** ** Retyping at an oracle-equal sort *)

Lemma mvp_seqb_relevance {orc : mvp_orc} {ϕ} {hs : mvp_up_sound ϕ} s s' :
  mvp_seqb s s' -> relevance_of_sort s = relevance_of_sort s'.
Proof. move=> /(mvp_seqb_sound (ϕ := ϕ)). by destruct s, s'. Qed.

Lemma mvp_seqb_retype {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect} {orc : mvp_orc} (Σ : global_env_ext) (wfΣ : wf Σ) {hs : mvp_up_sound (global_ext_constraints Σ)} Γ X s s' :
  mvp_seqb s s' -> wf_sort Σ s' -> Σ ;;; Γ |- X : tSort s -> Σ ;;; Γ |- X : tSort s'.
Proof. intros e w h. exact (mvp_resort_ty Σ wfΣ h (mvp_seqb_sound s s' e) w). Qed.

Section FieldE.
Context {cf : checker_flags} {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.
Context (sb : bool) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Context (ik keys : list mvp_key) (mt : mutual_inductive_body) (norigs : nat).
Context (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool)
  (cv : context -> Sort.t -> term -> term -> bool) (ue : option LevelSet.t).
Context (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (kc : list nested_binder) (Tc : context).

Let bat := mvp_bixk_at_n2 sb Σ target md T C cmd k kc Tc.

(** The copy field sort and the capped copy sort the old test compares. *)
Definition mvp_born_fsort (q : nat) (d : context_decl) : sort :=
  mvp_copy_sort_sh_n2 sb Σ target C cmd k kc q (mvp_set_sort (subst_instance k.1.2 d.(decl_sort)) d).

Definition mvp_born_csort (r : bres) : option sort :=
  match r with
  | Some (_, ind', k', _) =>
    match mvp_bcontainer Σ ind' with
    | Some (c', b) => Some (mvp_cap_sort_u (mvp_bcaps T k') k'.1.2 c' (subst_instance k'.1.2 b.(ind_sort)))
    | None => None
    end
  | None => None
  end.

Definition mvp_born_sortb_n3e (q : nat) (d : context_decl) (r : bres) : bool :=
  match mvp_born_csort r with
  | Some s => mvp_seqb (mvp_born_fsort q d) s &&
      (relevance_of_sort (mvp_born_fsort q d) == relevance_of_sort d.(decl_sort))
  | None => false
  end.

Lemma mvp_born_sortb_n3e_of q d r :
  mvp_born_sortb_n3 sb Σ target T C cmd k kc q d r -> mvp_born_sortb_n3e q d r.
Proof.
  rw /mvp_born_sortb_n3 /mvp_born_sortb_n3e /mvp_born_csort /mvp_born_fsort.
  destruct r as [[[[T' ind'] k'] idx]|]; [|done].
  destruct (mvp_bcontainer Σ ind') as [[c' b]|]; [|done].
  move=> /andP [h1 h2]. rw h2 andbT /mvp_seqb. by rw h1.
Qed.

Lemma mvp_born_sortb_n3e_sound {ϕ} {hs : mvp_up_sound ϕ} q d r : mvp_born_sortb_n3e q d r ->
  ∑ s, (mvp_born_csort r = Some s) × eq_sort ϕ (mvp_born_fsort q d) s ×
    (relevance_of_sort (mvp_born_fsort q d) = relevance_of_sort d.(decl_sort)) ×
    (relevance_of_sort s = relevance_of_sort d.(decl_sort)).
Proof.
  rw /mvp_born_sortb_n3e. destruct (mvp_born_csort r) as [s|]; [|done].
  move=> /andP [h1 h2]. apply eqb_eq in h2. exists s. split; [reflexivity|split; [exact (mvp_seqb_sound _ _ h1)|split]].
  - exact h2.
  - rw -h2. symmetry. exact (mvp_seqb_relevance (ϕ := ϕ) _ _ h1).
Qed.

Definition mvp_born_fieldb_n3e (q : nat) (d : context_decl) : bool :=
  let r := bat q d.(decl_type) in
  mvp_born_ixcv_at_n3a sb Σ target md ik keys mt norigs lk oki cv ue T C cmd k kc Tc q r &&
  mvp_born_sortb_n3e q d r &&
  match r with Some (_, _, _, idx) => mvp_born_capb_n3 sb Σ target md T C cmd k kc Tc q idx | None => false end.

Fixpoint mvp_born_fields_okb_n3e (q : nat) (F : context) : bool :=
  match F with
  | [] => true
  | d :: F =>
    match bat q d.(decl_type) with
    | Some _ => mvp_born_fieldb_n3e q d
    | None => true
    end && mvp_born_fields_okb_n3e (S q) F
  end.

Lemma mvp_born_fieldb_n3e_of q d :
  mvp_born_fieldb_n3a sb Σ target md ik keys mt norigs lk oki cv ue T C cmd k kc Tc q d -> mvp_born_fieldb_n3e q d.
Proof.
  rw /mvp_born_fieldb_n3a /mvp_born_fieldb_n3e -/bat.
  move=> /andP [/andP [h1 h2] h3]. by rw h1 (mvp_born_sortb_n3e_of _ _ _ h2) h3.
Qed.

Lemma mvp_born_fieldb_n3e_inst q d : mvp_born_fieldb_n3e q d ->
  ∑ T' ind' k' idx c' b, (bat q d.(decl_type) = Some (T', ind', k', idx)) ×
    (mvp_bcontainer Σ ind' = Some (c', b)) ×
    mvp_born_ixcvb_a lk oki cv ue (mvp_bixk_fctx_n3 sb Σ target md ik keys mt norigs T C cmd k kc Tc q) T k' b idx.
Proof.
  rw /mvp_born_fieldb_n3e /mvp_born_ixcv_at_n3a -/bat.
  destruct (bat q d.(decl_type)) as [[[[T' ind'] k'] idx]|]; [|by rw /= ?andbF ?andFb].
  destruct (mvp_bcontainer Σ ind') as [[c' b]|] eqn:e; [|by rw /= ?andbF ?andFb].
  move=> /andP [/andP [h _] _]. by exists T', ind', k', idx, c', b.
Qed.

(** The sort conjunct of an accepted field, in the form of the soundness lemma. *)
Lemma mvp_born_fieldb_n3e_sort q d : mvp_born_fieldb_n3e q d -> mvp_born_sortb_n3e q d (bat q d.(decl_type)).
Proof. rw /mvp_born_fieldb_n3e -/bat. by move=> /andP [/andP [_ ->] _]. Qed.

Lemma mvp_born_fields_okb_n3e_nth q F i d : mvp_born_fields_okb_n3e q F -> nth_error F i = Some d ->
  isSome (bat (q + i) d.(decl_type)) -> mvp_born_fieldb_n3e (q + i) d.
Proof.
  induction F as [|d0 F IH] in q, i |- *; [by destruct i|]. cbn.
  move/andP => [h1 h2]. destruct i as [|i]; cbn.
  - move=> [= <-]. rw Nat.add_0_r. by destruct bat.
  - intros hn. rw -Nat.add_succ_comm. exact (IH _ _ h2 hn).
Qed.

Lemma mvp_born_fields_okb_n3e_of q F :
  mvp_born_fields_okb_n3a sb Σ target md ik keys mt norigs lk oki cv ue T C cmd k kc Tc q F ->
  mvp_born_fields_okb_n3e q F.
Proof.
  induction F as [|d F IH] in q |- *; [done|]. cbn. rw -/bat.
  move/andP => [h1 h2]. apply/andP; split; [|exact (IH _ h2)].
  destruct (bat q d.(decl_type)); [exact (mvp_born_fieldb_n3e_of _ _ h1)|done].
Qed.
End FieldE.

Section AllE.
Context {cf : checker_flags} {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.
Context (sb : bool) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).

Definition mvp_born_allb_n3e_k (ik keys : list mvp_key) (mt : mutual_inductive_body) (norigs : nat)
  lk oki cv ue (T : mvp_btab) (k : mvp_key) : bool :=
  match mvp_container Σ k with
  | Some cmd => let kc := mvp_bcaps T k in
    forallb (fun b => forallb (fun c => let Tc := List.rev c.(cstr_args) in
      mvp_born_fields_okb_n3e sb Σ target md ik keys mt norigs lk oki cv ue T k.1.1 cmd k kc Tc 0 Tc) b.(ind_ctors)) cmd.(ind_bodies)
  | None => true
  end.

Definition mvp_born_allb_n3e lk oki cv ue (b : mvp_bshared) : bool :=
  forallb (mvp_born_allb_n3e_k b.(bsh_sh).(msh_ik) b.(bsh_sh).(msh_keys) b.(bsh_mt) #|b.(bsh_sh).(msh_origs)|
    lk oki cv ue b.(bsh_T)) (mvp_bkeys b.(bsh_T)).

Lemma mvp_born_allb_n3e_of lk oki cv ue b :
  mvp_born_allb_n3a sb Σ target md lk oki cv ue b -> mvp_born_allb_n3e lk oki cv ue b.
Proof.
  rw /mvp_born_allb_n3a /mvp_born_allb_n3e. move/forallb_forall => h.
  apply forallb_forall => k hk. move: (h k hk). rw /mvp_born_allb_n3a_k /mvp_born_allb_n3e_k.
  destruct mvp_container as [cmd|]; [|done].
  move/forallb_forall => h1. apply forallb_forall => bd hb. move/forallb_forall: (h1 bd hb) => h2.
  apply forallb_forall => c hc. apply mvp_born_fields_okb_n3e_of; exact (h2 c hc).
Qed.

(** The run 95 table-set acceptance with the oracle sort test. *)
Definition mvp_born_okb_n3e lk oki cv (b : mvp_bshared) : bool :=
  let L := mvp_tab_levels Σ md b.(bsh_T) in
  if mvp_bixk_closedb_n2 sb Σ target md b.(bsh_T) then
  if mvp_born_allb_n3e lk oki cv (Some L) b then
  if mvp_born_ctorsb_n3 sb Σ target md b.(bsh_sh).(msh_keys) b.(bsh_T) then
  if mvp_born_consb_t Σ md b.(bsh_sh).(msh_keys) b.(bsh_T) then
  if mvp_born_keyb_n3 sb Σ kn target md b then
  if mvp_copies_validb_bsh Σ kn target md b then
  if mvp_copy_capb_n3_l sb Σ kn target md L b then mvp_origs_validb_bsh kn target md b
  else false else false else false else false else false else false else false.

Lemma mvp_born_okb_n3e_of lk oki cv b :
  mvp_born_okb_n3a sb Σ kn target md lk oki cv b -> mvp_born_okb_n3e lk oki cv b.
Proof.
  rw /mvp_born_okb_n3a /mvp_born_okb_n3e.
  destruct mvp_bixk_closedb_n2; [|done].
  destruct (mvp_born_allb_n3a _ _ _ _ _ _ _ _ _) eqn:e; [|done].
  by rw (mvp_born_allb_n3e_of _ _ _ _ _ e).
Qed.
End AllE.

Module NestedMvpBornLevelsSrc.
(** * Run 97: the table level set over the source declaration (D96-3)

    The table level set [mvp_tab_levels D md T] collects the levels of the
    declaration [md] handed to the born checks and of the key containers.
    In the pipeline [md] is the born pre-environment block [md2]
    ([mvp_born_pre_env]), in which the nested occurrences have been replaced
    by references to the target: the universe instances of those occurrences
    (the key instances) are gone from [md2], and a level that occurs only
    there is missing from the set (probe run 97: [PCUICCumulativitySpec.616],
    the second instance level of the All3 key, hence the refusal of the
    lift chain of table entry 41 and of the consistency conjunct on it).

    The fix is general: the set is extended with the levels of a second
    declaration [md0] (in the pipeline the source block before the pre-env
    pass), [mvp_tab_levels_s D md0 md T].  Soundness asks the same facts of
    [md0] as of [md] ([mvp_tab_levels_global]: a fresh name and
    [on_inductive]); the key instance levels themselves are NOT added (the
    consistency conjunct is checked against the set, so that would be
    circular).

    - [mvp_tab_levels_s], containing [mvp_tab_levels D md T]
      ([mvp_tab_levels_s_sub]) and global under the two well-formedness
      facts ([mvp_tab_levels_s_global], [mvp_tab_levels_s_ue_ok]);
    - [mvp_born_consb_l]: the consistency conjunct at a given set, implied
      by [mvp_born_consb_t] at any superset of the table set
      ([mvp_born_consb_l_of_t]), sound at any global set
      ([mvp_born_consb_l_consistent]);
    - [mvp_born_okb_n3s md0]: [mvp_born_okb_n3e] at the extended set.
    Decidable; nothing upstream changes. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification MetaRocq.PCUIC.PCUICWfUniverses.
Import MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpCvLead MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpCtorTyping MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks MetaRocq.SetModel.Nested.NestedMvpConv MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxC MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxW MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBeta2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornNu MetaRocq.SetModel.Nested.NestedMvpShareChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecksN3 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornLevels MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxAll MetaRocq.SetModel.Nested.NestedMvpBetaChain.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Definition mvp_tab_levels_s (D : global_declarations) (md0 md : mutual_inductive_body) (T : mvp_btab) : LevelSet.t :=
  LevelSet.union (mvp_tab_levels D md T) (mvp_tab_levels D md0 T).

Lemma mvp_tab_levels_s_sub D md0 md T : LevelSet.Subset (mvp_tab_levels D md T) (mvp_tab_levels_s D md0 md T).
Proof. intros l hl. apply LevelSet.union_spec. now left. Qed.

Section Global.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn kn0 : kername) (md md0 : mutual_inductive_body).
Let D := Σ0.(declarations).
Context (wfΣ0 : wf Σ0)
  (hud : on_udecl Σ0.(universes) md.(ind_universes)) (fkn : fresh_global kn D)
  (onI : on_inductive (lift_typing typing) (Σ0, md.(ind_universes)) kn md)
  (hud0 : on_udecl Σ0.(universes) md0.(ind_universes)) (fkn0 : fresh_global kn0 D)
  (onI0 : on_inductive (lift_typing typing) (Σ0, md0.(ind_universes)) kn0 md0).

Lemma mvp_tab_levels_s_global (T : mvp_btab) :
  LevelSet.Subset (mvp_tab_levels_s D md0 md T) (global_levels Σ0.(universes)).
Proof.
  intros l hl. apply LevelSet.union_spec in hl as [hl|hl].
  - exact (mvp_tab_levels_global Σ0 kn md wfΣ0 hud fkn onI T l hl).
  - exact (mvp_tab_levels_global Σ0 kn0 md0 wfΣ0 hud0 fkn0 onI0 T l hl).
Qed.

Lemma mvp_tab_levels_s_ue_ok (T : mvp_btab) (φ : universes_decl) (Σt : global_env) :
  Σt.(universes) = Σ0.(universes) ->
  mvp_ue_ok (Some (mvp_tab_levels_s D md0 md T)) (global_ext_levels (Σt, φ)).
Proof.
  intros hu l hl. apply LevelSet.union_spec. right. cbn. rw hu.
  exact (mvp_tab_levels_s_global T l hl).
Qed.
End Global.

(** ** The consistency conjunct at a given set *)
Definition mvp_born_consb_l (D : global_declarations) (L : LevelSet.t) (keys : list mvp_key) (T : mvp_btab) : bool :=
  forallb (fun k => if existsb (fun k0 => k == k0) keys then true else
    match mvp_container D k with
    | Some cmd => if mvp_poly_inst cmd.(ind_universes) k.1.2
        then forallb (mvp_univ_okb L) k.1.2 else false
    | None => true end) (mvp_bkeys T).

Lemma mvp_born_consb_l_of_t D md L keys T : LevelSet.Subset (mvp_tab_levels D md T) L ->
  mvp_born_consb_t D md keys T -> mvp_born_consb_l D L keys T.
Proof.
  intros hL. rw /mvp_born_consb_t /mvp_born_consb_l. move/forallb_forall => h.
  apply/forallb_forall => k hk. move: (h k hk). case: existsb => //.
  destruct (mvp_container D k) as [cmd|]; [|done].
  case: mvp_poly_inst => //. move/forallb_forall => hu. apply/forallb_forall => u hu'.
  exact (mvp_univ_okb_mono _ _ u hL (hu u hu')).
Qed.

Lemma mvp_born_consb_l_consistent {cf : checker_flags} (Σ : global_env_ext) D L keys T k cmd :
  LevelSet.Subset L (global_ext_levels Σ) -> mvp_born_consb_l D L keys T ->
  In k (mvp_bkeys T) -> ~ In k keys -> mvp_container D k = Some cmd ->
  consistent_instance_ext Σ cmd.(ind_universes) k.1.2.
Proof.
  intros hL. rw /mvp_born_consb_l. move/forallb_forall => h hk hn hcm. move: (h k hk).
  destruct existsb eqn:he.
  - exfalso. apply existsb_exists in he as [k0 [hin he]]. apply eqb_eq in he. subst k0. exact (hn hin).
  - rw hcm. destruct mvp_poly_inst eqn:hp; [|done]. move=> hu.
    apply (mvp_poly_inst_sound Σ _ _ hp). apply forallb_forall. intros u hu'.
    apply (mvp_univ_okb_wf Σ L u hL). exact (proj1 (forallb_forall _ _) hu u hu').
Qed.

(** ** The acceptance at the extended set *)
Section AllS.
Context {cf : checker_flags} {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.
Context (sb : bool) (Σ : global_declarations) (kn target : kername) (md0 md : mutual_inductive_body).

Definition mvp_born_okb_n3s lk oki cv (b : mvp_bshared) : bool :=
  let L := mvp_tab_levels_s Σ md0 md b.(bsh_T) in
  if mvp_bixk_closedb_n2 sb Σ target md b.(bsh_T) then
  if mvp_born_allb_n3e sb Σ target md lk oki cv (Some L) b then
  if mvp_born_ctorsb_n3 sb Σ target md b.(bsh_sh).(msh_keys) b.(bsh_T) then
  if mvp_born_consb_l Σ L b.(bsh_sh).(msh_keys) b.(bsh_T) then
  if mvp_born_keyb_n3 sb Σ kn target md b then
  if mvp_copies_validb_bsh Σ kn target md b then
  if mvp_copy_capb_n3_l sb Σ kn target md L b then mvp_origs_validb_bsh kn target md b
  else false else false else false else false else false else false else false.
End AllS.
End NestedMvpBornLevelsSrc.
