(** * Run 95 (D94-1): one table-wide level set for the born acceptance

    The born consistency conjunct [mvp_born_consb] and the universe test of
    the born field check read one level set per key, [mvp_levels md cmd]
    (the levels of the source block and of the key's own container).  On
    the real environment, born keys instantiate a container with levels of
    ANOTHER container of the table (run 94 §2), so the per-key set rejects
    them.  This file defines the union of the per-key sets over all the
    containers of the born table, [mvp_tab_levels], and proves that it lies
    within the global levels as soon as every per-key set does (which
    [mvp_key_levels] gives in a well-formed environment).

    - [mvp_tab_levels D md T]: decidable, the union of [mvp_levels md cmd]
      over the keys of [T] whose container is [cmd].
    - [mvp_levels_sub_tab]: each per-key set is contained in it, so every
      old check at the per-key set implies the check at the table set
      ([mvp_born_consb_t_of_old], [mvp_ufreeb_tab_of_key]).
    - [mvp_tab_levels_global] and [mvp_tab_ue_ok]: the table set is global,
      so [Some (mvp_tab_levels D md T)] satisfies the [mvp_ue_ok]
      obligation of [mvp_ufreeb_wf]/[mvp_born_ixcvb_sound].
    - [mvp_born_consb_t]: the consistency conjunct at the table set, with
      [mvp_born_consb_t_in] and [mvp_born_consb_t_consistent] (born-only
      key -> consistent instance), the analogue of
      [mvp_bshare_key_consistent]'s born branch.
    - [mvp_born_allb_n3_t], [mvp_container_capb_n3_l], [mvp_copy_capb_n3_t],
      [mvp_born_okb_n3_t]: the run 94 n3 checks with the table set as [ue]
      (the capture check tries [None] first, as before; the set is computed
      once per table).
    Nothing upstream changes. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping PCUICGuardSpecification PCUICWfUniverses PCUICPrimitive.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax
  NestedMvpCompile NestedMvpCvLead NestedMvpTarget NestedMvpInfer NestedMvpIContainer
  NestedMvpCtorTyping NestedMvpShare NestedMvpBorn NestedMvpBornChecks NestedMvpBornKey
  NestedMvpBornIxK NestedMvpBornIxC NestedMvpBornIxW NestedMvpBornBeta2 NestedMvpBornNu NestedMvpShareChecks
  NestedMvpBornChecksN3.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

(** ** The table-wide level set *)

Definition mvp_tab_levels_l (D : global_declarations) (md : mutual_inductive_body) (ks : list mvp_key) : LevelSet.t :=
  fold_right (fun k acc => match mvp_container D k with
    | Some cmd => LevelSet.union (mvp_levels md cmd) acc
    | None => acc end) LevelSet.empty ks.

Definition mvp_tab_levels (D : global_declarations) (md : mutual_inductive_body) (T : mvp_btab) : LevelSet.t :=
  mvp_tab_levels_l D md (mvp_bkeys T).

Lemma mvp_levels_sub_tab_l D md ks k cmd : In k ks -> mvp_container D k = Some cmd ->
  LevelSet.Subset (mvp_levels md cmd) (mvp_tab_levels_l D md ks).
Proof.
  induction ks as [|k0 ks IH]; cbn; [easy|]. intros [->|hin] hcm l hl.
  - rewrite hcm. apply LevelSet.union_spec. now left.
  - destruct (mvp_container D k0); [apply LevelSet.union_spec; right|]; exact (IH hin hcm l hl).
Qed.

Lemma mvp_levels_sub_tab D md T k cmd : In k (mvp_bkeys T) -> mvp_container D k = Some cmd ->
  LevelSet.Subset (mvp_levels md cmd) (mvp_tab_levels D md T).
Proof. exact (mvp_levels_sub_tab_l D md _ k cmd). Qed.

(** Any bound on the per-key sets of the table bounds the table set. *)
Lemma mvp_tab_levels_l_sub D md ks G :
  (forall k cmd, In k ks -> mvp_container D k = Some cmd -> LevelSet.Subset (mvp_levels md cmd) G) ->
  LevelSet.Subset (mvp_tab_levels_l D md ks) G.
Proof.
  induction ks as [|k0 ks IH]; cbn; intros h l hl.
  - now apply LevelSet.empty_spec in hl.
  - have IH' := IH (fun k cmd hin => h k cmd (or_intror hin)).
    destruct (mvp_container D k0) as [cmd|] eqn:hc; [|exact (IH' l hl)].
    apply LevelSet.union_spec in hl as [hl|hl]; [exact (h k0 cmd (or_introl eq_refl) hc l hl)|exact (IH' l hl)].
Qed.

(** Monotonicity of the level tests in the level set. *)
Lemma mvp_univ_okb_mono L L' u : LevelSet.Subset L L' -> mvp_univ_okb L u -> mvp_univ_okb L' u.
Proof.
  intros hL hu. apply LevelExprSet.for_all_spec; [intros x y ->; reflexivity|].
  apply LevelExprSet.for_all_spec in hu; [|intros x y ->; reflexivity].
  intros e he. apply LevelSet.mem_spec, hL, LevelSet.mem_spec. exact (hu e he).
Qed.

Lemma mvp_sort_okb_mono L L' s : LevelSet.Subset L L' -> mvp_sort_okb L s -> mvp_sort_okb L' s.
Proof. intros hL. destruct s; cbn; try easy. exact (mvp_univ_okb_mono L L' _ hL). Qed.

Lemma mvp_levels_okb_mono L L' t : LevelSet.Subset L L' -> mvp_levels_okb L t -> mvp_levels_okb L' t.
Proof.
  intros hL. have hu := fun u => mvp_univ_okb_mono L L' u hL. have hs := fun s => mvp_sort_okb_mono L L' s hL.
  induction t using term_forall_list_ind; cbn; try discriminate; try reflexivity.
  - apply hs.
  - move=> /andP [/andP [/andP [h1 h2] h3] h4]. rewrite (hs _ h1) (hs _ h2) (IHt1 h3) (IHt2 h4). reflexivity.
  - intros h. solve_all.
  - move=> /andP [h1 h2]. apply/andP; split; solve_all.
  - move=> /andP [h1 h2]. apply/andP; split; solve_all.
Qed.

Lemma mvp_ufreeb_mono_set L L' t : LevelSet.Subset L L' -> mvp_ufreeb (Some L) t -> mvp_ufreeb (Some L') t.
Proof. intros hL. cbn. move=> /orP [h|h]; apply/orP; [now left|right; exact (mvp_levels_okb_mono L L' t hL h)]. Qed.

Lemma mvp_ufreeb_tab_of_key D md T k cmd t : In k (mvp_bkeys T) -> mvp_container D k = Some cmd ->
  mvp_ufreeb (Some (mvp_levels md cmd)) t -> mvp_ufreeb (Some (mvp_tab_levels D md T)) t.
Proof. intros hk hc. apply mvp_ufreeb_mono_set. exact (mvp_levels_sub_tab D md T k cmd hk hc). Qed.

(** ** The consistency conjunct at the table set *)

Definition mvp_born_consb_t (D : global_declarations) (md : mutual_inductive_body) (keys : list mvp_key) (T : mvp_btab) : bool :=
  let L := mvp_tab_levels D md T in
  forallb (fun k => if existsb (fun k0 => k == k0) keys then true else
    match mvp_container D k with
    | Some cmd => if mvp_poly_inst cmd.(ind_universes) k.1.2
        then forallb (mvp_univ_okb L) k.1.2 else false
    | None => true end) (mvp_bkeys T).

Lemma mvp_born_consb_t_of_old D md keys T : mvp_born_consb D md keys T -> mvp_born_consb_t D md keys T.
Proof.
  rewrite /mvp_born_consb /mvp_born_consb_t. move/forallb_forall => h. apply/forallb_forall => k hk.
  move: (h k hk). case: existsb => //. destruct (mvp_container D k) as [cmd|] eqn:hc; [|done].
  case: mvp_poly_inst => //. move/forallb_forall => hu. apply/forallb_forall => u hu'.
  exact (mvp_univ_okb_mono _ _ u (mvp_levels_sub_tab D md T k cmd hk hc) (hu u hu')).
Qed.

Lemma mvp_born_consb_t_in D md keys T k cmd : mvp_born_consb_t D md keys T ->
  In k (mvp_bkeys T) -> ~ In k keys -> mvp_container D k = Some cmd ->
  mvp_poly_inst cmd.(ind_universes) k.1.2 /\ forallb (mvp_univ_okb (mvp_tab_levels D md T)) k.1.2.
Proof.
  rewrite /mvp_born_consb_t. move/forallb_forall => h hk hn hcm. move: (h k hk).
  destruct existsb eqn:he.
  - exfalso. apply existsb_exists in he as [k0 [hin he]]. apply eqb_eq in he. subst k0. exact (hn hin).
  - rewrite hcm. by case: mvp_poly_inst.
Qed.

(** ** The table set is global *)
Section Global.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn : kername) (md : mutual_inductive_body).
Let univs := md.(ind_universes).
Let Σ : global_env_ext := (Σ0, univs).
Let D := Σ0.(declarations).
Context (wfΣ0 : wf Σ0) (hud : on_udecl Σ0.(universes) univs) (fkn : fresh_global kn D)
  (onI : on_inductive (lift_typing typing) Σ kn md).

Lemma mvp_tab_levels_global (T : mvp_btab) :
  LevelSet.Subset (mvp_tab_levels D md T) (global_levels Σ0.(universes)).
Proof.
  apply mvp_tab_levels_l_sub. intros k cmd _ hcm.
  exact (mvp_key_levels Σ0 kn md wfΣ0 hud fkn onI k cmd hcm).
Qed.

(** The [mvp_ue_ok] obligation for the table set, in the source
    environment and in any environment over the same universes. *)
Lemma mvp_tab_ue_ok_univs (T : mvp_btab) (φ : universes_decl) (Σt : global_env) :
  Σt.(universes) = Σ0.(universes) ->
  mvp_ue_ok (Some (mvp_tab_levels D md T)) (global_ext_levels (Σt, φ)).
Proof.
  intros hu l hl. apply LevelSet.union_spec. right. cbn. rewrite hu.
  exact (mvp_tab_levels_global T l hl).
Qed.

Lemma mvp_tab_ue_ok (T : mvp_btab) : mvp_ue_ok (Some (mvp_tab_levels D md T)) (global_ext_levels Σ).
Proof. exact (mvp_tab_ue_ok_univs T univs Σ0 eq_refl). Qed.

(** A born-only key accepted by [mvp_born_consb_t] has a consistent
    instance. *)
Lemma mvp_born_consb_t_consistent keys T k cmd : mvp_born_consb_t D md keys T ->
  In k (mvp_bkeys T) -> ~ In k keys -> mvp_container D k = Some cmd ->
  consistent_instance_ext Σ cmd.(ind_universes) k.1.2.
Proof.
  intros hcs hk hn hcm. have [hp hu] := mvp_born_consb_t_in D md keys T k cmd hcs hk hn hcm.
  apply (mvp_poly_inst_sound Σ _ _ hp). apply forallb_forall. intros u hu'.
  apply (mvp_univ_okb_wf Σ (mvp_tab_levels D md T) u); [exact (mvp_tab_ue_ok T)|].
  exact (proj1 (forallb_forall _ _) hu u hu').
Qed.
End Global.

(** ** The n3 checks at the table set *)
Section N3T.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.
Context (sb : bool) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).

(** The capture check: [None] first, then a given level set [L] (the
    table set below, in place of the per-key set, which it contains).  The
    level set is a parameter so that it is computed once per table. *)
Definition mvp_container_capb_n3_l (L : LevelSet.t) (T : mvp_btab) (k : mvp_key) (cmd mt : mutual_inductive_body) (caps : list nested_binder) : bool :=
  if mvp_container_capb_atl_n3 sb Σ target md T None k cmd mt caps then true
  else mvp_container_capb_atl_n3 sb Σ target md T (Some L) k cmd mt caps.

Lemma mvp_container_capb_n3_l_ue L T k cmd mt caps : mvp_container_capb_n3_l L T k cmd mt caps ->
  { ue : option LevelSet.t | (ue = None \/ ue = Some L) /\
    mvp_container_capb_atl_n3 sb Σ target md T ue k cmd mt caps }.
Proof.
  rewrite /mvp_container_capb_n3_l.
  destruct (mvp_container_capb_atl_n3 sb Σ target md T None k cmd mt caps) eqn:e.
  - intros _. exists None. split; [now left|exact e].
  - intros h. exists (Some L). split; [now right|exact h].
Qed.

Definition mvp_copy_capb_n3_l (L : LevelSet.t) (b : mvp_bshared) : bool :=
  forallb (fun e : mvp_key * list nested_binder => match mvp_container Σ e.1 with
    | Some cmd => mvp_container_capb_n3_l L b.(bsh_T) e.1 cmd b.(bsh_mt) e.2
    | None => true end) b.(bsh_T) &&
  mvp_copies_recb_sh target md #|b.(bsh_sh).(msh_origs)| b.(bsh_cps) &&
  mvp_caps_closedb_k Σ kn target md b.(bsh_sh).(msh_ik).

Definition mvp_copy_capb_n3_t (b : mvp_bshared) : bool :=
  mvp_copy_capb_n3_l (mvp_tab_levels Σ md b.(bsh_T)) b.

(** The born field check with the table set as [ue]. *)
Definition mvp_born_allb_n3_t lk oki cv (b : mvp_bshared) : bool :=
  mvp_born_allb_n3 sb Σ target md lk oki cv (Some (mvp_tab_levels Σ md b.(bsh_T))) b.

(** The n3 acceptance at the table set (computed once). *)
Definition mvp_born_okb_n3_t lk oki cv (b : mvp_bshared) : bool :=
  let L := mvp_tab_levels Σ md b.(bsh_T) in
  if mvp_bixk_closedb_n2 sb Σ target md b.(bsh_T) then
  if mvp_born_allb_n3 sb Σ target md lk oki cv (Some L) b then
  if mvp_born_ctorsb_n3 sb Σ target md b.(bsh_sh).(msh_keys) b.(bsh_T) then
  if mvp_born_consb_t Σ md b.(bsh_sh).(msh_keys) b.(bsh_T) then
  if mvp_born_keyb_n3 sb Σ kn target md b then
  if mvp_copies_validb_bsh Σ kn target md b then
  if mvp_copy_capb_n3_l L b then mvp_origs_validb_bsh kn target md b
  else false else false else false else false else false else false else false.
End N3T.

(** ** A level test on the whole syntax (run 95 diagnosis of allb)

    On the real environment the born field check fails on the universe test
    of the index terms and of the index telescope even at the table set,
    although NO level of these terms lies outside the table set (probe P4):
    [mvp_levels_okb] (as [mvp_univ_free]) only accepts the fragment
    [tRel]/[tSort]/[tProd]/[tConst]/[tInd]/[tConstruct], and the indices
    contain [tUp], [tApp], [tLambda], [tCase], ... .  [mvp_levels_all L] is
    the same level test on the whole syntax, i.e. [wf_universes] with the
    level set [L] in place of the global levels; it is decidable, contains
    the fragment test ([mvp_levels_okb_all]), and is sound for
    [wf_universes] when [L] is global ([mvp_levels_all_wf]).  It is not yet
    read by any check (run 95 handoff, D95-1). *)

Lemma mvp_on_sortb_mono {cf : checker_flags} (fu fu' : Universe.t -> bool) s :
  (forall u, fu u -> fu' u) -> on_sortb fu s -> on_sortb fu' s.
Proof. intros h. destruct s; cbn; auto. Qed.

Lemma mvp_test_primu_mono {T} (P : T -> Type) (pu pu' : Universe.t -> bool) (pt pt' : T -> bool) p : tPrimProp P p ->
  (forall u, pu u -> pu' u) -> (forall x, P x -> pt x -> pt' x) -> test_primu pu pt p -> test_primu pu' pt' p.
Proof.
  destruct p as [? []]; cbn; intros hP hu ht; simp test_primu; auto.
  destruct hP as [h1 [h2 h3]].
  move/andP => [/andP [/andP [a1 a2] a3] a4]. rewrite (hu _ a1) (ht _ h2 a3) (ht _ h1 a4) /=.
  rewrite andb_true_r. solve_all.
Qed.

Lemma mvp_on_universes_mono {cf : checker_flags} (fu fu' : Universe.t -> bool) (fc : nat -> term -> bool) t :
  (forall u, fu u -> fu' u) -> on_universes fu fc t -> on_universes fu' fc t.
Proof.
  intros h. have hs : forall s, on_sortb fu s -> on_sortb fu' s := fun s => @mvp_on_sortb_mono cf fu fu' s h.
  have hf : forall u, forallb fu u -> forallb fu' u.
  { intros u. apply forallb_impl. intros x _. apply h. }
  induction t using term_forall_list_ind; cbn; auto.
  all: rewrite ?andb_true_r.
  all: repeat match goal with |- is_true (_ && _) -> _ => move/andP => [? ?] end.
  all: repeat match goal with H : is_true (_ && _) |- _ => move/andP: H => [? ?] end.
  all: repeat (apply/andP; split).
  all: try solve [apply hs; assumption | apply hf; assumption].
  all: try solve [match goal with H : is_true (on_universes ?f ?g ?x) -> _, H2 : is_true (on_universes ?f ?g ?x) |- _ => exact (H H2) end].
  all: try solve [solve_all].
  all: try solve [eapply mvp_test_primu_mono; tea; intros x hx; exact hx].
  match goal with Hb : is_true (forallb (test_branch _ (on_universes fu fc)) l) |- _ => move: Hb end.
  clear -X0. induction X0 as [|b l [hc hb] _ IH]; cbn; [done|].
  rewrite /test_branch. move/andP => [/andP [h1 h2] h3]. rewrite h1 (hb h2) /=. exact (IH h3).
Qed.

Definition mvp_levels_all {cf : checker_flags} (L : LevelSet.t) (t : term) : bool :=
  on_universes (mvp_univ_okb L) closedu t.

Lemma mvp_levels_all_wf {cf : checker_flags} (Σ : global_env_ext) L t :
  LevelSet.Subset L (global_ext_levels Σ) -> mvp_levels_all L t -> wf_universes Σ t.
Proof. intros hL. apply mvp_on_universes_mono. intros u. exact (mvp_univ_okb_wf Σ L u hL). Qed.

Lemma mvp_levels_okb_all {cf : checker_flags} L t : mvp_levels_okb L t -> mvp_levels_all L t.
Proof.
  rewrite /mvp_levels_all.
  have hs : forall s, mvp_sort_okb L s -> on_sortb (mvp_univ_okb L) s by intros []; cbn.
  induction t using term_forall_list_ind; cbn; try discriminate; try reflexivity.
  - apply hs.
  - move=> /andP [/andP [/andP [h1 h2] h3] h4]. rewrite (hs _ h1) (hs _ h2) (IHt1 h3) (IHt2 h4). reflexivity.
  - auto.
  - move=> /andP [h1 h2]. rewrite h1 /=. solve_all.
  - move=> /andP [h1 h2]. rewrite h1 /=. solve_all.
Qed.

Definition mvp_ufreeb_all {cf : checker_flags} (ue : option LevelSet.t) (t : term) : bool :=
  match ue with
  | None => mvp_univ_free t
  | Some L => mvp_univ_free t || mvp_levels_all L t
  end.

Lemma mvp_ufreeb_all_of {cf : checker_flags} ue t : mvp_ufreeb ue t -> mvp_ufreeb_all ue t.
Proof.
  destruct ue as [L|]; cbn; [|done]. move/orP => [h|h]; apply/orP; [now left|right; exact (mvp_levels_okb_all L t h)].
Qed.

Lemma mvp_ufreeb_all_wf {cf : checker_flags} (Σ : global_env_ext) ue t :
  mvp_ue_ok ue (global_ext_levels Σ) -> mvp_ufreeb_all ue t -> wf_universes Σ t.
Proof.
  destruct ue as [L|]; cbn; intros hL.
  - move=> /orP [h|h]; [exact (mvp_univ_free_wf Σ t h)|exact (mvp_levels_all_wf Σ L t hL h)].
  - exact (mvp_univ_free_wf Σ t).
Qed.
