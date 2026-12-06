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

(** [mvp_key_levels] for the let-in container lookup [mvp_container_z]:
    either the declared block or its zeta image. *)
Lemma mvp_key_levels_z (Σ0 : global_env) kn md k cmd :
  wf Σ0 -> on_udecl Σ0.(universes) md.(ind_universes) -> fresh_global kn Σ0.(declarations) ->
  on_inductive (lift_typing typing) (Σ0, md.(ind_universes)) kn md ->
  mvp_container_z Σ0.(declarations) k = Some cmd ->
  LevelSet.Subset (mvp_levels md cmd) (global_levels Σ0.(universes)).
Proof.
  intros wfΣ0 hud fkn onI hcm. rw /mvp_levels.
  destruct (mvp_container_z_spec _ _ _ hcm) as [c [hlk hcase]].
  move: wfΣ0 hlk onI fkn hud. clear hcm. destruct Σ0 as [u d r]. cbn. intros [hu hd] hlk onI' fkn' hud'.
  apply (mvp_lv_block_sub u r d kn md _ (unbox hu) hd fkn' hud' onI').
  have h0 : LevelSet.Subset (LevelSet.singleton Level.lzero) (global_levels u).
  { intros l hl. apply LevelSet.singleton_spec in hl. subst l. apply global_levels_InSet. }
  destruct hcase as [->|hz].
  - exact (mvp_lv_block_declared u r d k.1.1 c _ (unbox hu) hd hlk h0).
  - exact (mvp_lv_block_declared_z u r d k.1.1 c cmd _ (unbox hu) hd hlk hz h0).
Qed.

End CopyZ.
