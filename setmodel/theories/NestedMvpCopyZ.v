(* Distributed under the terms of the MIT license. *)
(** * Run 195: container facts for the zeta image (let-in layer, step 2 groundwork)

    The copy layer (NestedMvpCtorTyping.v, Section Copy) reads two facts off
    a key container [cmd]: its universe levels are global levels
    ([mvp_key_levels]) and it is a typed declaration ([copy_declared],
    [copy_onI]).  For the zeta image [cmd] of a declared let-in block [cmd0]
    ([mvp_container_z], NestedMvpContainerZ.v) the declaration fact is
    replaced by the typing of the image at the prefix of the environment
    where [cmd0] is declared ([mvp_zeta_on_inductive_g], trivial
    positivity); the levels follow from it.

    Not imported by any gate file: no definition here is computational. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst
  PCUICTyping PCUICCumulativitySpec PCUICClosed PCUICClosedTyp PCUICCtxInst PCUICInductiveRenaming
  PCUICGuardSpecification PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICUnivSubstitutionConv
  PCUICUnivSubstitutionTyp PCUICCompletion PCUICWeakeningTyp PCUICSubstitution PCUICSubslet PCUICInductiveRenamingFacts.
From MetaRocq.PCUIC Require Import PCUICAbstractUniverseIdentity.
From MetaRocq.PCUIC Require PCUICAlphaAdmissible PCUICAlphaCase.
From MetaRocq.PCUIC Require PCUICUnivSubst.
From MetaRocq.PCUIC Require PCUICTelescopeWf.
From MetaRocq.PCUIC Require PCUICSigmaCalculus PCUICInstConv.
From MetaRocq.PCUIC Require PCUICConversionBoundary.
From MetaRocq.SetModel Require Import NestedMvpIContainerNpr.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualTyping
  NestedMutualChecking NestedStagedTyping NestedInductiveRenaming NestedInductiveRenamingTyping
  NestedInductiveRenamingPrefix FreshNameInvariance NestedMvpCompile NestedMvpConv NestedMvpConvD NestedMvpCvLead NestedMvpTarget NestedMvpArgsMt NestedMvpLamX NestedMvpTyping NestedMutualSyntax NestedMvpInferX
  ModelPCUICLemmas NestedMvpInfer NestedMvpCtxInst NestedMvpILead NestedMvpIContainer NestedMvpNorm NestedMvpNormPass NestedMvpNctConv
  NestedMvpXOracle NestedMvpXOracleTyp NestedMvpBetaX NestedMvpShare.
From MetaRocq.SetModel Require Import NestedMvpCapSort NestedMvpLateG NestedMvpS2L NestedMvpBetaMt.
From MetaRocq.SetModel Require Import NestedMvpCapT NestedMvpFixT.
From MetaRocq.SetModel Require Import NestedMvpCtorTyping NestedMvpContainerZ.
From MetaRocq.SetModel Require NestedMvpZeta NestedMvpZetaTypingG.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section CopyZ.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.

(** The zeta image of a block typed at its own prefix is typed there (with
    the trivial positivity criterion). *)
Lemma mvp_zeta_onI_prefix univs retro decls kn md md' :
  on_global_univs univs -> on_global_decls (lift_typing typing) univs retro decls ->
  fresh_global kn decls -> on_udecl univs md.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs decls retro, md.(ind_universes)) kn md ->
  NestedMvpZeta.mvp_zeta_block kn md = Some md' ->
  on_inductive (pc := NestedMvpNormPass.mvp_triv_pc) (lift_typing typing)
    (mk_global_env univs decls retro, md.(ind_universes)) kn md'.
Proof.
  intros hu hd hf hud onI hz.
  have wfa := wf_arities_env hu hd hf hud onI.
  exact (NestedMvpZetaTypingG.mvp_zeta_on_inductive_g (gcc := gcc) (pst := pst) kn _ md md' wfa onI hz).
Qed.

(** Its levels are global levels. *)
Lemma mvp_lv_block_sub_z univs retro decls kn md md' acc :
  on_global_univs univs -> on_global_decls (lift_typing typing) univs retro decls ->
  fresh_global kn decls -> on_udecl univs md.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs decls retro, md.(ind_universes)) kn md ->
  NestedMvpZeta.mvp_zeta_block kn md = Some md' ->
  LevelSet.Subset acc (global_levels univs) -> LevelSet.Subset (mvp_lv_block md' acc) (global_levels univs).
Proof.
  intros hu hd hf hud onI hz hacc.
  set Σ : global_env_ext := (mk_global_env univs decls retro, md.(ind_universes)).
  have wfΣ : wf Σ.1 by split; [exact (box hu)|exact hd].
  have wfa := wf_arities_env hu hd hf hud onI.
  have oi1 := NestedMvpZetaTypingG.mvp_zeta_on_inductive_g (gcc := gcc) (pst := pst) kn Σ md md' wfa onI hz.
  have ear : arities_env Σ kn md' = arities_env Σ kn md
    by rw /arities_env (NestedMvpZeta.mvp_zeta_arities _ _ _ hz).
  rw -ear in wfa.
  rw /mvp_lv_block. have hb := onInductives oi1.
  induction hb as [|b n bs o hb IH]; cbn; [exact hacc|].
  rw /mvp_lv_body.
  apply (mvp_lv_sub Σ).
  - destruct (onArity o) as [_ [s' [ht _]]].
    exact (proj1 (andb_prop _ _ (typing_wf_universes (Σ := Σ) wfΣ ht))).
  - have hc := onConstructors o. rw /on_constructors in hc.
    induction hc as [|c cu cs cus o0 hc IHc]; cbn; [exact IH|].
    apply (mvp_lv_sub (arities_env Σ kn md')); [|exact IHc].
    destruct (on_ctype o0) as [_ [s' [ht _]]].
    exact (proj1 (andb_prop _ _ (typing_wf_universes (Σ := arities_env Σ kn md') wfa ht))).
Qed.

(** The same from the declaration of the let-in block. *)
Lemma mvp_lv_block_declared_z univs retro decls kn md md' acc :
  on_global_univs univs -> on_global_decls (lift_typing typing) univs retro decls ->
  lookup_global decls kn = Some (InductiveDecl md) -> NestedMvpZeta.mvp_zeta_block kn md = Some md' ->
  LevelSet.Subset acc (global_levels univs) -> LevelSet.Subset (mvp_lv_block md' acc) (global_levels univs).
Proof.
  intros hu hd hl hz hacc. induction hd as [|rest k d hd IH [hf ud hud og]]; cbn in hl; [discriminate|].
  move: hl. case: eqb_spec => [e|_] hl; [|exact (IH hl)].
  injection hl as ->. subst k. cbn in *. exact (mvp_lv_block_sub_z univs retro rest kn md md' acc hu hd hf hud og hz hacc).
Qed.

(** [mvp_key_levels] for the let-in container lookup [mvp_container_z]:
    either the declared block or its zeta image. *)
Lemma mvp_key_levels_z (Σ0 : global_env) kn md k cmd :
  wf Σ0 -> on_udecl Σ0.(universes) md.(ind_universes) -> fresh_global kn Σ0.(declarations) ->
  on_inductive (lift_typing typing) (Σ0, md.(ind_universes)) kn md ->
  mvp_container_z Σ0.(declarations) k = Some cmd ->
  LevelSet.Subset (mvp_levels md cmd) (global_levels Σ0.(universes)).
Proof.
  intros wfΣ0 hud fkn onI hcm. rw /mvp_levels.
  destruct (mvp_container_z_spec _ _ _ hcm) as [c [hc hcase]].
  have hlk : lookup_global Σ0.(declarations) k.1.1 = Some (InductiveDecl c).
  { move: hc. rw /mvp_container. destruct (lookup_global _ k.1.1) as [[|c']|]; try discriminate. now intros [= ->]. }
  move: wfΣ0 hlk onI fkn hud. clear hcm hc. destruct Σ0 as [u d r]. cbn. intros [hu hd] hlk onI' fkn' hud'.
  apply (mvp_lv_block_sub u r d kn md _ (unbox hu) hd fkn' hud' onI').
  have h0 : LevelSet.Subset (LevelSet.singleton Level.lzero) (global_levels u).
  { intros l hl. apply LevelSet.singleton_spec in hl. subst l. apply global_levels_InSet. }
  destruct hcase as [->|hz].
  - exact (mvp_lv_block_declared u r d k.1.1 c _ (unbox hu) hd hlk h0).
  - exact (mvp_lv_block_declared_z u r d k.1.1 c cmd _ (unbox hu) hd hlk hz h0).
Qed.

End CopyZ.
