(** * Run 99 (D98-2): [NestedMvpBornPre] at any positivity criterion

    The run 98 file needs the environment [(kn, InductiveDecl md0) :: D]
    well formed at the default criterion, because [mvp_zeta_on_inductive]
    is stated there.  With the criterion-generic twin
    [mvp_zeta_on_inductive_g] (NestedMvpZetaTypingG.v) the same facts hold
    for any criterion [pc] with a stability proof [pst]; in particular at
    [mvp_true_pc], the criterion of the KK layer ([mvp_kk_env_model]).

    - [mvp_born_pre_oi_g], [mvp_born_pre_levels_global_g],
      [mvp_born_pre_ue_ok_g]: the run 98 lemmas, at [pc];
    - [mvp_born_pre_ue_ok_true]: the [mvp_ue_ok] obligation at [mvp_true_pc].
    Nothing upstream changes; no new hypothesis. *)
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification PCUICWfUniverses.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpInfer NestedMvpCtorTyping
  NestedMvpNormPass NestedMvpNormPassOn NestedMvpZeta NestedMvpZetaTyping NestedMvpZetaTypingG NestedMvpNormGen
  NestedMvpShare NestedMvpBorn NestedMvpBornLevels NestedMvpBornLevelsSrc NestedMvpBornPre NestedMvpMutualizePos NestedMvpNorm.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

(** Run 137: the lemmas only use that the block is the zeta block followed
    by the generic normalisation pass with SOME table, so they are stated
    over [mvp_born_pre_ex]; [mvp_born_pre_env] (and the A′ pass with the
    extended table, ModelNestedKKBornFoldIx.v) are instances. *)
Definition mvp_born_pre_ex (rest : global_declarations) (kn : kername) (md0 md : mutual_inductive_body) : Type :=
  ∑ md1 ncs, (mvp_zeta_block kn md0 = Some md1) ×
    (mvp_norm_block_g mvp_nfl_on (mvp_norm_lk rest kn md1) ncs kn md1 = Some md).

Lemma mvp_born_pre_env_ex rest kn md0 md : mvp_born_pre_env rest kn md0 = Some md -> mvp_born_pre_ex rest kn md0 md.
Proof.
  rw /mvp_born_pre_env. destruct (mvp_zeta_block kn md0) as [md1|] eqn:hz; [|discriminate].
  intros hn. eexists md1, _. split; [exact hz|exact hn].
Qed.

Section PreG.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
  {pcd : PositivityCriterion} {pstd : PositivityStable}.
Context (univs : ContextSet.t) (retro : Retroknowledge.t) (rest : global_declarations) (kn : kername)
  (md0 md : mutual_inductive_body).
Let Σr := mk_global_env univs rest retro.
Let φ := md0.(ind_universes).
Context (wft : wf (positivity_criterion := pcd) (mk_global_env univs ((kn, InductiveDecl md0) :: rest) retro))
  (hpre : mvp_born_pre_ex rest kn md0 md).

Lemma mvp_triv_link_g Σ kn' md' i T :
  positive_constructor (PositivityCriterion:=pcd) Σ kn' md' i T ->
  positive_constructor (PositivityCriterion:=mvp_triv_pc) Σ kn' md' i T.
Proof. intros _. exact tt. Qed.

Let wfp : wf (positivity_criterion := pcd) Σr.
Proof. destruct wft as [hu hd]. split; [exact hu|]. cbn in hd. now depelim hd. Qed.

Let wfr : wf (positivity_criterion := mvp_triv_pc) Σr.
Proof. apply (on_global_env_criterion_transfer (pc:=pcd)); [exact mvp_triv_link_g|exact wfp]. Qed.

Let dat : on_global_decls_data (pc := pcd) (lift_typing typing) univs retro rest kn (InductiveDecl md0).
Proof. destruct wft as [hu hd]. cbn in hd. now depelim hd. Qed.

Let fkn : fresh_global kn rest := kn_fresh _ _ _ _ _ _ dat.
Let hud0 : on_udecl univs φ := on_udecl_udecl _ _ _ _ _ _ dat.
Let oi0 : on_inductive (pc := mvp_triv_pc) (lift_typing typing) (Σr, φ) kn md0.
Proof.
  exact (on_global_decl_criterion_transfer (pc:=pcd) (pc':=mvp_triv_pc) _ _ kn (InductiveDecl md0)
    (fun md' i T => mvp_triv_link_g _ kn md' i T) (on_global_decl_d _ _ _ _ _ _ dat)).
Qed.

Lemma mvp_born_pre_univ_g : md.(ind_universes) = φ.
Proof.
  move: hpre => [md1 [ncs [hz hn]]]. destruct (mvp_norm_block_g_inv _ _ _ _ _ _ hn) as [_ [e5 _ _ _ _]].
  destruct (mvp_zeta_block_inv _ _ _ hz) as [_ [_ [_ [_ [e [_ _]]]]]]. now rw e5 e.
Qed.

Lemma mvp_born_pre_oi_g : on_inductive (pc := mvp_triv_pc) (lift_typing typing) (Σr, φ) kn md.
Proof.
  move: hpre => [md1 [ncs [hz hn]]].
  have wfp0 : wf (positivity_criterion := pcd) (arities_env (Σr, φ) kn md0).1
    := wf_arities_env (positivity_criterion := pcd) (unbox wfp.1) wfp.2 fkn hud0 (on_global_decl_d _ _ _ _ _ _ dat).
  have wfa0 : wf (positivity_criterion := mvp_triv_pc) (arities_env (Σr, φ) kn md0).1
    := wf_arities_env (positivity_criterion := mvp_triv_pc) (unbox wfr.1) wfr.2 fkn hud0 oi0.
  have ear : arities_env (Σr, φ) kn md1 = arities_env (Σr, φ) kn md0
    by rw /arities_env (mvp_zeta_arities _ _ _ hz).
  have oi1 := mvp_zeta_on_inductive_g (gcc := gcc) (pst := pstd) kn (Σr, φ) md0 md1 wfp0 (on_global_decl_d _ _ _ _ _ _ dat) hz.
  rw -ear in wfa0.
  exact (mvp_norm_g_on_inductive (pc0 := mvp_triv_pc) (pst0 := mvp_triv_pst) _ _ _ kn (Σr, φ) md1 md
    wfa0 (fun _ => eq_refl) oi1 hn).
Qed.

Lemma mvp_born_pre_levels_global_g (T : mvp_btab) :
  LevelSet.Subset (mvp_tab_levels_s rest md0 md T) (global_levels univs).
Proof.
  have hud : on_udecl univs md.(ind_universes) by rw mvp_born_pre_univ_g; exact hud0.
  have oi : on_inductive (pc := mvp_triv_pc) (lift_typing typing) (Σr, md.(ind_universes)) kn md
    by rw mvp_born_pre_univ_g; exact mvp_born_pre_oi_g.
  exact (mvp_tab_levels_s_global (pc := mvp_triv_pc) (pst := mvp_triv_pst) Σr kn kn md md0
    wfr hud fkn oi hud0 fkn oi0 T).
Qed.

Lemma mvp_born_pre_ue_ok_g (T : mvp_btab) (φt : universes_decl) (Σt : global_env) :
  Σt.(universes) = univs ->
  mvp_ue_ok (Some (mvp_tab_levels_s rest md0 md T)) (global_ext_levels (Σt, φt)).
Proof.
  intros hu l hl. apply LevelSet.union_spec. right. cbn. rw hu.
  exact (mvp_born_pre_levels_global_g T l hl).
Qed.
End PreG.

(** At the KK criterion. *)
#[local] Instance mvp_bpg_true_pst : @PositivityStable mvp_true_pc.
Proof. constructor; intros; exact tt. Qed.

Lemma mvp_born_pre_ue_ok_true {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
  univs retro rest kn md0 md
  (wft : wf (positivity_criterion := mvp_true_pc) (mk_global_env univs ((kn, InductiveDecl md0) :: rest) retro))
  (hpre : mvp_born_pre_env rest kn md0 = Some md) (T : mvp_btab) (φt : universes_decl) (Σt : global_env) :
  Σt.(universes) = univs ->
  mvp_ue_ok (Some (mvp_tab_levels_s rest md0 md T)) (global_ext_levels (Σt, φt)).
Proof. exact (mvp_born_pre_ue_ok_g (pcd := mvp_true_pc) univs retro rest kn md0 md wft (mvp_born_pre_env_ex _ _ _ _ hpre) T φt Σt). Qed.
