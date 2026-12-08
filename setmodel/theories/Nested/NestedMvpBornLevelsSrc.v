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
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification PCUICWfUniverses.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax
  NestedMvpCompile NestedMvpCvLead NestedMvpTarget NestedMvpInfer NestedMvpIContainer
  NestedMvpCtorTyping NestedMvpShare NestedMvpBorn NestedMvpBornChecks NestedMvpConv
  NestedMvpBornIxC NestedMvpBornIxW NestedMvpBornBeta2 NestedMvpBornNu NestedMvpShareChecks NestedMvpBornChecksN3
  NestedMvpBornLevels NestedMvpBornIxAll NestedMvpBetaChain NestedMvpBornSortEq.
From Stdlib Require Import ssreflect ssrbool.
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
