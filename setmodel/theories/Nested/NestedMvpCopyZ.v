(* Distributed under the terms of the MIT license. *)
(** * Run 192: let-in containers through their zeta image (R160 §2, checker side)

    [mvp_container_z Σ k] is the container block the let-in layer reads for
    the key [k]: the declared block [cmd0], or its zeta image
    [mvp_zeta_block k.1.1 cmd0] when [cmd0] has let-in constructor fields
    and the image exists.  [mvp_container_z_spec] is the disjunctive
    declaration fact of R160 ([cmd = cmd0 \/ zeta image]); a block without
    let-in fields is read as before ([mvp_container_z_noletb]).

    [mvp_icontainer_z kn cmd0] is the lazy container test: the old test
    first, then the test on the zeta image.

    [zt_recarg_okb kn Γ] decides that no recursive field of a constructor
    telescope is hidden behind a let (a field whose zeta'd type concludes
    in the block [kn] concludes in the same inductive before the zeta map);
    [zt_recarg_okb_spec] reflects it to [zt_recarg_ok], the hypothesis of
    the zeta container model ([container_model_zeta],
    ModelNestedZetaBlock.v). *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICReflect PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMvpCompile NestedMvpZeta.
Import MetaRocq.SetModel.Nested.NestedMvpIContainer.NestedMvpIContainerNpr.
Set Default Goal Selector "!".

Definition mvp_zeta_or (kn : kername) (c : mutual_inductive_body) : mutual_inductive_body :=
  if mvp_has_letb c then match mvp_zeta_block kn c with Some c' => c' | None => c end else c.

Definition mvp_container_z (Σ : global_declarations) (k : mvp_key) : option mutual_inductive_body :=
  match lookup_global Σ k.1.1 with Some (InductiveDecl c) => Some (mvp_zeta_or k.1.1 c) | _ => None end.

Lemma mvp_zeta_or_spec kn c : mvp_zeta_or kn c = c \/ mvp_zeta_block kn c = Some (mvp_zeta_or kn c).
Proof.
  rw /mvp_zeta_or. destruct (mvp_has_letb c); [|now left].
  destruct (mvp_zeta_block kn c) eqn:e; [now right|now left].
Qed.

Lemma mvp_container_z_spec Σ k cmd : mvp_container_z Σ k = Some cmd ->
  exists cmd0, lookup_global Σ k.1.1 = Some (InductiveDecl cmd0) /\ (cmd = cmd0 \/ mvp_zeta_block k.1.1 cmd0 = Some cmd).
Proof.
  rw /mvp_container_z. destruct (lookup_global Σ k.1.1) as [[|c]|]; try discriminate.
  intros [= <-]. exists c. split; [reflexivity|]. exact (mvp_zeta_or_spec k.1.1 c).
Qed.

Lemma mvp_container_z_noletb Σ k cmd : lookup_global Σ k.1.1 = Some (InductiveDecl cmd) -> mvp_has_letb cmd = false ->
  mvp_container_z Σ k = Some cmd.
Proof. intros hl h. rw /mvp_container_z hl /mvp_zeta_or h. reflexivity. Qed.

Lemma mvp_container_z_none Σ k : mvp_container Σ k = None -> mvp_container_z Σ k = None.
Proof. rw /mvp_container_z /mvp_container. destruct (lookup_global Σ k.1.1) as [[|c]|]; congruence. Qed.

(** Run 196 (A1r): the guarded container is the zeta-or image when the
    recursive-field check holds. *)
Lemma mvp_container_z_gd Σ k cmd : mvp_container Σ k = Some cmd ->
  exists cmd0, lookup_global Σ k.1.1 = Some (InductiveDecl cmd0) /\
    (cmd = cmd0 \/ (zt_block_recarg_okb k.1.1 cmd0 /\ mvp_zeta_block k.1.1 cmd0 = Some cmd /\ mvp_container_z Σ k = Some cmd)).
Proof.
  intros h. destruct (mvp_container_inv Σ k cmd h) as [c [hl ->]]. exists c. split; [exact hl|].
  destruct (mvp_zeta_gd_spec k.1.1 c) as [e|[hlb [hr hz]]]; [now left|right].
  split; [exact hr|]. split; [exact hz|]. rw /mvp_container_z hl /mvp_zeta_or hlb hz. reflexivity.
Qed.

(** The lazy container test: the old one first. *)
Definition mvp_icontainer_z (kn : kername) (cmd0 : mutual_inductive_body) : bool :=
  if mvp_icontainer (mvp_npr_full cmd0) then true
  else mvp_icontainer (mvp_npr_full (mvp_zeta_or kn cmd0)).

Lemma mvp_icontainer_z_of kn cmd0 : mvp_icontainer (mvp_npr_full cmd0) -> mvp_icontainer_z kn cmd0.
Proof. rw /mvp_icontainer_z. now intros ->. Qed.

(** The deciders [zt_recarg_okb] / [zt_block_recarg_okb] moved to
    NestedMvpZeta.v in run 196 ([mvp_container] reads them). *)

(* ---- run 211: merged from NestedMvpCopyZ.v ---- *)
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
From MetaRocq.SetModel Require Import NestedMvpIContainer.
Import MetaRocq.SetModel.Nested.NestedMvpIContainer.NestedMvpIContainerNpr.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualChecking NestedStagedTyping NestedInductiveRenaming NestedInductiveRenamingTyping
  NestedInductiveRenamingPrefix FreshNameInvariance NestedMvpCompile NestedMvpConv NestedMvpConvD NestedMvpCvLead NestedMvpTarget NestedMvpArgsMt NestedMvpLamX NestedMvpTyping NestedMutualSyntax NestedMvpInferX
  ModelPCUICLemmas NestedMvpInfer NestedMvpCtxInst NestedMvpILead NestedMvpIContainer NestedMvpNorm NestedMvpNormPass NestedMvpNctConv
  NestedMvpXOracle NestedMvpBetaX NestedMvpShare.
Import MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping.
Import MetaRocq.SetModel.Nested.NestedMvpBetaX.NestedMvpXOracleTyp.
From MetaRocq.SetModel Require Import NestedMvpBetaChain NestedMvpLateG NestedMvpBetaMt.
Import MetaRocq.SetModel.Nested.NestedMvpBetaChain.NestedMvpCapSort.
Import MetaRocq.SetModel.Nested.NestedMvpLateG.NestedMvpS2L.
From MetaRocq.SetModel Require Import NestedMvpCapT.
Import MetaRocq.SetModel.Nested.NestedMvpCapT.NestedMvpFixT.
From MetaRocq.SetModel Require Import NestedMvpCtorTyping.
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
