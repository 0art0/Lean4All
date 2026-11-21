(** * Run 104 (D102-2): the levels written in the environment are global

    Run 104's probe found that the offending levels of the C2 entries
    (PCUICCumulativitySpec.616, .639, .643, .645, .743, .747, .751, .754)
    are written in the bodies of constants of the environment
    ([conv_branches], [conv_branch], [conv_mfixpoint], [conv_mfixpoint_up]),
    not in the source block.  [mvp_env_levels D] collects, with [mvp_lv],
    the non-variable levels of every constant type and body and, with
    [mvp_lv_block], of every inductive block of [D].  For a well-formed
    environment they are levels of the global universe set
    ([mvp_env_levels_global]); so [mvp_tab_levels_e], the run 97 table
    level set extended by them, is still a set of global levels
    ([mvp_tab_levels_e_global]).  Decidable (a fold), no new hypothesis.
    Not wired into a gate arm (see the run 104 RESUME block). *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICWfUniverses PCUICGuardSpecification.
From MetaRocq.SetModel Require Import NestedMvpInfer NestedMvpCtorTyping NestedMvpBorn NestedMvpBornLevels NestedMvpBornLevelsSrc.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Definition mvp_lv_decl (d : global_decl) (acc : LevelSet.t) : LevelSet.t :=
  match d with
  | ConstantDecl cb => mvp_lv cb.(cst_type) (match cb.(cst_body) with Some b => mvp_lv b acc | None => acc end)
  | InductiveDecl md => mvp_lv_block md acc
  end.

Definition mvp_env_levels (D : global_declarations) : LevelSet.t :=
  fold_right (fun kd acc => mvp_lv_decl kd.2 acc) (LevelSet.singleton Level.lzero) D.

Section Global.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.

Lemma mvp_lzero_global univs : LevelSet.Subset (LevelSet.singleton Level.lzero) (global_levels univs).
Proof.
  intros l hl. apply LevelSet.singleton_spec in hl as ->. rewrite /global_levels.
  apply LevelSet.union_spec. right. now apply LevelSet.singleton_spec.
Qed.

Lemma mvp_env_levels_global univs retro D :
  on_global_univs univs -> on_global_decls (lift_typing typing) univs retro D ->
  LevelSet.Subset (mvp_env_levels D) (global_levels univs).
Proof.
  intros hu hd. induction hd as [|rest k d hd IH [hf ud hud og]]; cbn; [exact (mvp_lzero_global univs)|].
  set Σ : global_env_ext := (mk_global_env univs rest retro, universes_decl_of_decl d) in og.
  have wfΣ : wf Σ.1 by split; [exact (box hu)|exact hd].
  destruct d as [cb|md]; cbn in og |- *.
  - destruct og as [[hb [s' [ht _]]] _].
    apply (mvp_lv_sub Σ); [exact (proj1 (andb_prop _ _ (typing_wf_universes (Σ := Σ) wfΣ ht)))|].
    destruct (cst_body cb) as [b|]; cbn in hb; [|exact IH].
    apply (mvp_lv_sub Σ); [|exact IH].
    exact (proj1 (andb_prop _ _ (typing_wf_universes (Σ := Σ) wfΣ hb))).
  - exact (mvp_lv_block_sub univs retro rest k md _ hu hd hf hud og IH).
Qed.
End Global.

(** The run 97 table level set extended by the environment levels. *)
Definition mvp_tab_levels_e (D : global_declarations) (md0 md : mutual_inductive_body) (T : mvp_btab) : LevelSet.t :=
  LevelSet.union (mvp_tab_levels_s D md0 md T) (mvp_env_levels D).

Lemma mvp_tab_levels_e_sub D md0 md T : LevelSet.Subset (mvp_tab_levels_s D md0 md T) (mvp_tab_levels_e D md0 md T).
Proof. intros l hl. apply LevelSet.union_spec. now left. Qed.

Section GlobalE.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn kn0 : kername) (md md0 : mutual_inductive_body).
Let D := Σ0.(declarations).
Context (wfΣ0 : wf Σ0)
  (hud : on_udecl Σ0.(universes) md.(ind_universes)) (fkn : fresh_global kn D)
  (onI : on_inductive (lift_typing typing) (Σ0, md.(ind_universes)) kn md)
  (hud0 : on_udecl Σ0.(universes) md0.(ind_universes)) (fkn0 : fresh_global kn0 D)
  (onI0 : on_inductive (lift_typing typing) (Σ0, md0.(ind_universes)) kn0 md0).

Lemma mvp_tab_levels_e_global (T : mvp_btab) :
  LevelSet.Subset (mvp_tab_levels_e D md0 md T) (global_levels Σ0.(universes)).
Proof.
  intros l hl. apply LevelSet.union_spec in hl as [hl|hl].
  - exact (mvp_tab_levels_s_global Σ0 kn kn0 md md0 wfΣ0 hud fkn onI hud0 fkn0 onI0 T l hl).
  - destruct wfΣ0 as [[hu] hd]. exact (mvp_env_levels_global _ _ _ hu hd l hl).
Qed.

Lemma mvp_tab_levels_e_ue_ok (T : mvp_btab) (φ : universes_decl) (Σt : global_env) :
  Σt.(universes) = Σ0.(universes) ->
  mvp_ue_ok (Some (mvp_tab_levels_e D md0 md T)) (global_ext_levels (Σt, φ)).
Proof.
  intros hu l hl. apply LevelSet.union_spec. right. cbn. rewrite hu.
  exact (mvp_tab_levels_e_global T l hl).
Qed.
End GlobalE.
