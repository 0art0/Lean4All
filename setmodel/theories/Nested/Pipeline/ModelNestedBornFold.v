(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require Equations.Prop.Equations Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia.
Require MetaRocq.SetModel.Core.SetTheory MetaRocq.SetModel.Core.SetLogic MetaRocq.Utils.utils MetaRocq.Common.config.
Require MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping.
Require MetaRocq.PCUIC.Conversion.PCUICUnivSubstitutionConv MetaRocq.PCUIC.Syntax.PCUICLiftSubst.
Require MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.PCUICInductiveRenaming.
Require MetaRocq.SetModel.Mutual.FreshNameInvariance MetaRocq.SetModel.Nested.NestedFixedPoint.
Require MetaRocq.SetModel.Core.ModelSets MetaRocq.SetModel.Core.ModelPCUICLemmas MetaRocq.SetModel.Core.ModelInterp.
Require MetaRocq.SetModel.Core.ModelSound MetaRocq.SetModel.Mutual.ModelGlobal MetaRocq.SetModel.Core.ModelInductive.
Require MetaRocq.SetModel.Core.ModelTelescope MetaRocq.SetModel.Nested.ModelRealizedEnvironment.
Require MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.ModelNestedGenv.
Require MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMutualSyntax.
Require MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer.
Require MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpTarget.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpNonUniform MetaRocq.SetModel.Nested.Pipeline.NestedMvpNpCapSyn.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpNpCapSynIx MetaRocq.SetModel.Nested.NestedMvpShare.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpCompileIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpIContainerIx.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpOrigIxChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornNoInner.
Require MetaRocq.SetModel.Nested.ModelNestedBlockRealization.
Require MetaRocq.SetModel.Nested.ModelGenericBlockRealization MetaRocq.SetModel.Nested.Pipeline.ModelNestedTauNewIndG.
Require MetaRocq.SetModel.Nested.ModelNestedNewInd MetaRocq.SetModel.Nested.ModelNestedIndexedRealization.
Require MetaRocq.SetModel.Nested.ModelNestedTau MetaRocq.SetModel.Nested.ModelNestedTauCopy.
Require MetaRocq.SetModel.Nested.ModelNestedTauGenv MetaRocq.SetModel.Nested.ModelNestedTauCorr.
Require MetaRocq.SetModel.Nested.NestedMvpXOracle MetaRocq.SetModel.Nested.Pipeline.ModelNestedTauNp.
Require MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornBlock MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornNp.
Require MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKbxNp MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKbxTau.
Require MetaRocq.SetModel.Nested.Pipeline.ModelNestedKKBornFoldIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBeta2.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxK.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpNormGen MetaRocq.SetModel.Nested.ModelNestedEnvCons.
Require MetaRocq.SetModel.Nested.NestedMvpNorm MetaRocq.SetModel.Nested.NestedMvpNormPass.
Require MetaRocq.SetModel.Nested.ModelNestedNormBlock MetaRocq.SetModel.Nested.NestedMvpNormPassOn.
Require MetaRocq.SetModel.Nested.NestedMvpZeta MetaRocq.SetModel.Nested.NestedMvpZetaTyping.
Require MetaRocq.SetModel.Nested.ModelNestedZetaBlock MetaRocq.SetModel.Nested.ModelNestedEnv.
Require MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornOrc MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKargs.
Require MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornCert MetaRocq.SetModel.Nested.Pipeline.ModelNestedBetaInst.
Require MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp MetaRocq.SafeChecker.GuardChecker.PCUICStructuralGuard.
Require MetaRocq.SetModel.ConsistencySpec MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornRank.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpMutualizeK MetaRocq.SetModel.Nested.Pipeline.NestedMvpMutualizeKK.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpMutualizeKLast MetaRocq.SetModel.Nested.Pipeline.NestedMvpMutualizeKKEnv.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpMutualizeKKeptP MetaRocq.SetModel.Nested.Pipeline.NestedMvpMutualizePos.
Require MetaRocq.SetModel.Nested.Pipeline.ModelNestedKKBorn MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornEnv.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpNormGen4 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFix.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal MetaRocq.SetModel.Nested.Pipeline.NestedMvpNormGenRu.

Module ModelNestedBornGate.
Import Equations.Prop.Equations.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia.
Import MetaRocq.SetModel.Core.SetTheory MetaRocq.SetModel.Core.SetLogic.
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.Conversion.PCUICUnivSubstitutionConv MetaRocq.PCUIC.Syntax.PCUICLiftSubst.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.PCUICInductiveRenaming.
Import MetaRocq.SetModel.Mutual.FreshNameInvariance.
Import MetaRocq.SetModel.Nested.NestedFixedPoint MetaRocq.SetModel.Core.ModelSets MetaRocq.SetModel.Core.ModelPCUICLemmas MetaRocq.SetModel.Core.ModelInterp.
Import MetaRocq.SetModel.Core.ModelSound MetaRocq.SetModel.Mutual.ModelGlobal MetaRocq.SetModel.Core.ModelInductive MetaRocq.SetModel.Core.ModelTelescope MetaRocq.SetModel.Nested.ModelRealizedEnvironment.
Import MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.ModelNestedGenv MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMutualSyntax.
Import MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.Pipeline.NestedMvpNonUniform.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpNpCapSyn MetaRocq.SetModel.Nested.Pipeline.NestedMvpNpCapSynIx MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpCompileIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpIContainerIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpOrigIxChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornNoInner.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx.NestedMvpBornTwinsIx.
Import MetaRocq.SetModel.Nested.ModelNestedBlockRealization MetaRocq.SetModel.Nested.ModelGenericBlockRealization MetaRocq.SetModel.Nested.Pipeline.ModelNestedTauNewIndG MetaRocq.SetModel.Nested.ModelNestedNewInd MetaRocq.SetModel.Nested.ModelNestedIndexedRealization.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedTauNewIndG.ModelNestedFieldOkG.
Import MetaRocq.SetModel.Nested.ModelNestedTau MetaRocq.SetModel.Nested.ModelNestedTauCopy MetaRocq.SetModel.Nested.ModelNestedTauGenv MetaRocq.SetModel.Nested.ModelNestedTauCorr MetaRocq.SetModel.Nested.NestedMvpXOracle MetaRocq.SetModel.Nested.Pipeline.ModelNestedTauNp.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornBlock.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornNp MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKbxNp MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKbxTau MetaRocq.SetModel.Nested.Pipeline.ModelNestedKKBornFoldIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBeta2 MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornBlock MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxK MetaRocq.SetModel.Nested.Pipeline.NestedMvpNormGen.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKbxNp.ModelNestedBornKbx MetaRocq.SetModel.Nested.Pipeline.ModelNestedKKBornFoldIx.NestedMvpNormGenUpA MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornBlock.NestedMvpBornInstIx.
Import MetaRocq.SetModel.Nested.ModelNestedEnvCons MetaRocq.SetModel.Nested.NestedMvpNorm MetaRocq.SetModel.Nested.NestedMvpNormPass MetaRocq.SetModel.Nested.ModelNestedNormBlock MetaRocq.SetModel.Nested.NestedMvpNormPassOn MetaRocq.SetModel.Nested.NestedMvpZeta MetaRocq.SetModel.Nested.NestedMvpZetaTyping MetaRocq.SetModel.Nested.ModelNestedZetaBlock MetaRocq.SetModel.Nested.ModelNestedEnv.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornOrc MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKargs MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornCert MetaRocq.SetModel.Nested.Pipeline.ModelNestedBetaInst.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKargs.ModelNestedBornCaps MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornCert.ModelNestedBornArgs.
Import MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SafeChecker.GuardChecker.PCUICStructuralGuard.
Import MetaRocq.SetModel.ConsistencySpec.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornRank MetaRocq.SetModel.Nested.Pipeline.NestedMvpMutualizeK MetaRocq.SetModel.Nested.Pipeline.NestedMvpMutualizeKK MetaRocq.SetModel.Nested.Pipeline.NestedMvpMutualizeKLast MetaRocq.SetModel.Nested.Pipeline.NestedMvpMutualizeKKEnv.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpMutualizeKKeptP MetaRocq.SetModel.Nested.Pipeline.NestedMvpMutualizePos MetaRocq.SetModel.Nested.ModelNestedGenv MetaRocq.SetModel.Nested.Pipeline.ModelNestedKKBorn MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornEnv.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornEnv.ModelNestedBornWf.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpNormGen4 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFix MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornEnv.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpNormGen4.NestedMvpBornKb MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFix.NestedMvpNormGenWl MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal.NestedMvpEnvLevels MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx.NestedMvpBornNuU.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpNormGenRu.
Set Default Goal Selector "!".

(** * Run 147 (L9): the wrapper gate [mvp_env_okb_nb]

    [mvp_env_okb_nb ncs Σ := if mvp_env_okb_n ncs Σ.decls then true else
    born_arm_b ...], the born arm of [ModelNestedBornEnv.v] at the table
    choices of the run 137-147 probes (copy tables [born_ftf]/[born_ft2f],
    level function [born_Lff], raw-args born table [born_tu] of
    [NestedMvpBornNuU.v]).  The gate [mvp_env_okb_n] and the public
    statements of [NestedEnvConsistency.v] are untouched; the wrapper's
    consistency theorem has the shape of [checked_consistency_gen_n].

    Run 150 (T1): a second born arm [born_arm_gr], the same arm over the
    copy table [born_ft2r] = [born_ft2f] with the untrusted entries of
    [NestedMvpNormGenRu.v] in front (β-redexes under lifts, convSpec0).
    The run 147 wrapper is frozen as [mvp_env_okb_nb_r147] and
    [mvp_env_okb_nb] tries the new arm lazily after it
    ([mvp_env_okb_nb_of_r147]). *)

Module ModelNestedBornGate (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornEnv.ModelNestedBornEnv Z C.
Import FX FX.BX FX.BX.BF FX.BX.BF.KE FX.BX.BF.KE.KM FX.BX.BF.KE.KM.E FX.BX.BF.KE.KM.E.L.

Section Gate.
Context {cf : checker_flags} {orc : mvp_orc}.

Definition born_ftf (d' : global_declarations) (kn tg : kername) (md2 : mutual_inductive_body) : mvp_ftab :=
  mvp_ngen_copy_ft_wln_ks_k true true mvp_wl_default (mvp_env_consts d') d' kn tg md2.
Definition born_ft2f (d' : global_declarations) (kn tg : kername) (md2 : mutual_inductive_body) : mvp_ftab2 :=
  mvp_ngen_copy_ft2nfr4_ks_k (ft := born_ftf d' kn tg md2) true 8 true mvp_wl_default (mvp_env_consts d') d' kn tg md2.
Definition born_Lff (d' : global_declarations) (kn : kername) (md' md2 : mutual_inductive_body) :=
  mvp_tab_levels_e d' md' md2.
Definition born_tu (d : global_declarations) (kn : kername) (md : mutual_inductive_body) : mvp_btab :=
  let tg := mvp_target_name d kn in
  mvp_btabu (hxf := mvp_hkcusxwnoplcitbdergyaf_on) true d kn tg md
    (ft := born_ftf d kn tg md) (ft2 := born_ft2f d kn tg md) (orc := orc).

Definition born_arm_gb (ncs : list (term × NestedMvpNorm.mvp_nc)) (Σ : global_env) : bool :=
  born_arm_b (orc := orc) (hxf := mvp_hkcusxwnoplcitbdergyaf_on) (cf := cf) ncs true true
    born_ftf born_ft2f born_Lff born_tu Σ.(universes) Σ.(retroknowledge) Σ.(declarations).

(** Run 150: the copy table with the entries for β-redexes under lifts. *)
Definition born_ft2r (d' : global_declarations) (kn tg : kername) (md2 : mutual_inductive_body) : mvp_ftab2 :=
  mvp_ft2_ru (hxf := mvp_hkcusxwnoplcitbdergyaf_on) (ft := born_ftf d' kn tg md2) (ft2 := born_ft2f d' kn tg md2)
    (orc := orc) true d' kn tg md2.
Definition born_tur (d : global_declarations) (kn : kername) (md : mutual_inductive_body) : mvp_btab :=
  let tg := mvp_target_name d kn in
  mvp_btabu (hxf := mvp_hkcusxwnoplcitbdergyaf_on) true d kn tg md
    (ft := born_ftf d kn tg md) (ft2 := born_ft2r d kn tg md) (orc := orc).
Definition born_arm_gr (ncs : list (term × NestedMvpNorm.mvp_nc)) (Σ : global_env) : bool :=
  born_arm_b (orc := orc) (hxf := mvp_hkcusxwnoplcitbdergyaf_on) (cf := cf) ncs true true
    born_ftf born_ft2r born_Lff born_tur Σ.(universes) Σ.(retroknowledge) Σ.(declarations).

(** L9: the wrapper gate, lazily (run 147, frozen). *)
Definition mvp_env_okb_nb_r147 (ncs : list (term × NestedMvpNorm.mvp_nc)) (Σ : global_env) : bool :=
  if mvp_env_okb_n ncs Σ.(declarations) then true else born_arm_gb ncs Σ.

(** Run 150: the wrapper gate with the second born arm, lazily (run 151:
    frozen under this name; the wrapper [mvp_env_okb_nb] of
    ModelNestedBornFold.v adds the multi-block born fold). *)
Definition mvp_env_okb_nb_r150 (ncs : list (term × NestedMvpNorm.mvp_nc)) (Σ : global_env) : bool :=
  if mvp_env_okb_n ncs Σ.(declarations) then true else
  if born_arm_gb ncs Σ then true else born_arm_gr ncs Σ.

Lemma mvp_env_okb_nb_r150_of_r147 ncs Σ : mvp_env_okb_nb_r147 ncs Σ = true -> mvp_env_okb_nb_r150 ncs Σ = true.
Proof. rw /mvp_env_okb_nb_r147 /mvp_env_okb_nb_r150. case: mvp_env_okb_n => //= ->. done. Qed.

Lemma mvp_env_okb_nb_r150_of_n ncs Σ : mvp_env_okb_n ncs Σ.(declarations) = true -> mvp_env_okb_nb_r150 ncs Σ = true.
Proof. by rw /mvp_env_okb_nb_r150 => ->. Qed.

Theorem checked_consistency_gen_nb_r150 (ncs : list (term × NestedMvpNorm.mvp_nc)) (Σ : global_env_ext) na s t
  {hup : mvp_up_sound (global_constraints Σ.1)} :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ ->
  axiom_free Σ.1 -> mvp_env_okb_nb_r150 ncs Σ.1 = true ->
  Sort.is_propositional s = true ->
  @typing cf structural_guard_checker Σ [] t (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False.
Proof.
  destruct Σ as [[univs decls retro] φ]; cbn in *. intros hretro hwf haf hok hs ht.
  move: hok. rw /mvp_env_okb_nb_r150 /=. case hn: mvp_env_okb_n => /=; [move=> _|case hg: born_arm_gb => /= hb].
  - have hm : realized_env_model (mk_global_env univs decls retro) (genv_checked_n ncs decls).
    { destruct hwf as [[[hu] hdecls] _].
      exact (nested_env_model_n ncs univs retro decls (hup := hup) hretro hu hdecls haf hn). }
    exact (realized_consistency (mk_global_env univs decls retro, φ) _ hm na s t hwf hs ht).
  - exact (born_arm_consistency (hpxs := mvp_px_sound_hkcusxwnoplcitbdergyaf) (ft := mvp_ft_nil) ncs true true
      born_ftf born_ft2f born_Lff born_tu univs retro (hup := hup) decls φ na s t hretro hwf haf hg hs ht).
  - exact (born_arm_consistency (hpxs := mvp_px_sound_hkcusxwnoplcitbdergyaf) (ft := mvp_ft_nil) ncs true true
      born_ftf born_ft2r born_Lff born_tur univs retro (hup := hup) decls φ na s t hretro hwf haf hb hs ht).
Qed.

End Gate.

Definition checked_prop_consistency_nb_r150 {orc : mvp_orc} ncs Σ {hup : mvp_up_sound (global_constraints Σ.1)}
  na t hretro hwf haf hok ht :=
  checked_consistency_gen_nb_r150 (cf := prop_checker_flags) (orc := orc) ncs Σ (hup := hup) na sProp t hretro hwf haf hok eq_refl ht.
Definition checked_sprop_consistency_nb_r150 {orc : mvp_orc} ncs Σ {hup : mvp_up_sound (global_constraints Σ.1)}
  na t hretro hwf haf hok ht :=
  checked_consistency_gen_nb_r150 (cf := sprop_checker_flags) (orc := orc) ncs Σ (hup := hup) na sSProp t hretro hwf haf hok eq_refl ht.

End ModelNestedBornGate.
End ModelNestedBornGate.

(* ---- run 212: host file ModelNestedBornFold.v ---- *)
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.SetModel Require Import SetTheory SetLogic.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import FreshNameInvariance.
From MetaRocq.PCUIC Require PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import NestedFixedPoint ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive ModelTelescope ModelRealizedEnvironment.
From MetaRocq.SetModel Require Import NestedMutualDeclarations ModelNestedGenv SupportedNestedSpec NestedMutualSyntax.
From MetaRocq.SetModel Require Import NestedMvpInfer NestedMvpIContainer NestedMvpCompile NestedMvpTarget NestedMvpNonUniform.
From MetaRocq.SetModel Require Import NestedMvpNpCapSyn NestedMvpNpCapSynIx NestedMvpShare NestedMvpShareIx NestedMvpBorn.
From MetaRocq.SetModel Require Import NestedMvpCompileIx NestedMvpIContainerIx NestedMvpOrigIxChecks NestedMvpShareIx NestedMvpBornNoInner.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx.NestedMvpBornTwinsIx.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelGenericBlockRealization ModelNestedTauNewIndG ModelNestedNewInd ModelNestedIndexedRealization.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedTauNewIndG.ModelNestedFieldOkG.
From MetaRocq.SetModel Require Import ModelNestedTau ModelNestedTauCopy ModelNestedTauGenv ModelNestedTauCorr NestedMvpXOracle ModelNestedTauNp.
From MetaRocq.SetModel Require Import ModelNestedBornBlock.
From MetaRocq.SetModel Require Import ModelNestedBornNp ModelNestedBornKbxNp ModelNestedBornKbxTau ModelNestedKKBornFoldIx NestedMvpBornBeta2 ModelNestedBornBlock NestedMvpBornChecks NestedMvpBornIxK NestedMvpNormGen.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKbxNp.ModelNestedBornKbx MetaRocq.SetModel.Nested.Pipeline.ModelNestedKKBornFoldIx.NestedMvpNormGenUpA MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornBlock.NestedMvpBornInstIx.
From MetaRocq.SetModel Require Import ModelNestedEnvCons NestedMvpNorm NestedMvpNormPass ModelNestedNormBlock NestedMvpNormPassOn NestedMvpZeta NestedMvpZetaTyping ModelNestedZetaBlock ModelNestedEnv.
From MetaRocq.SetModel Require Import ModelNestedBornOrc ModelNestedBornKargs ModelNestedBornCert ModelNestedBetaInst.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKargs.ModelNestedBornCaps MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornCert.ModelNestedBornArgs.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard.
From MetaRocq.SetModel Require NestedMvpNorm.
From MetaRocq.SetModel Require Import ConsistencySpec.
From MetaRocq.SetModel Require Import NestedMvpBornRank NestedMvpMutualizeK NestedMvpMutualizeKK NestedMvpMutualizeKLast NestedMvpMutualizeKKEnv.
From MetaRocq.SetModel Require Import NestedMvpMutualizeKKeptP NestedMvpMutualizePos ModelNestedGenv ModelNestedKKBorn ModelNestedBornEnv.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornEnv.ModelNestedBornWf.
From MetaRocq.SetModel Require Import NestedMvpNormGen4 NestedMvpBornFix NestedMvpBornBodiesFinal NestedMvpShareIx ModelNestedBornEnv.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpNormGen4.NestedMvpBornKb MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFix.NestedMvpNormGenWl MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal.NestedMvpEnvLevels MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx.NestedMvpBornNuU.
From MetaRocq.SetModel Require Import NestedMvpNormGenRu.
Import ModelNestedBornFold.ModelNestedBornGate.
Set Default Goal Selector "!".

(** * Run 151 (T2): the multi-block born fold

    [mvp_env_okb_nbf ncs Σ] walks the declarations: constants are
    skipped (as in [mvp_env_okb_n]); an inductive block passes the run 23
    step check [mvp_block_okb_nx] (the inductive step of [mvp_env_okb_n])
    or the born step [born_fold_stepb]: a scope check of the block in the
    environment up to it, then the born step [born_step_b]
    (ModelNestedBornEnv.v) at the tables of [born_arm_gb] or of
    [born_arm_gr]; the base is checked recursively.  The model is built
    by induction, each step over the model of its base: the old step by
    [nested_env_step_n], the born step by [born_step_model] (a model of
    the born top [(kn, md) :: (tg, mt) :: base]) restricted to
    [(kn, md) :: base] ([realized_env_model_restr]; the scope of the base
    comes from its model, the scope of the block from the scope check).

    The run 150 wrapper is frozen as [mvp_env_okb_nb_r150]; the wrapper
    [mvp_env_okb_nb] tries the fold lazily after it ([mvp_env_okb_nb_of_r150],
    [mvp_env_okb_nb_of_f]) and [checked_consistency_gen_nb] keeps the shape
    of [checked_consistency_gen_n].  New content only. *)

Module ModelNestedBornFold (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornGate.ModelNestedBornGate Z C.
Import FX FX.BX FX.BX.BF FX.BX.BF.KE FX.BX.BF.KE.KM FX.BX.BF.KE.KM.E FX.BX.BF.KE.KM.E.L.

(** A model of an environment is a model of a sub-environment with the
    same universes, provided the sub-environment is closed in scope
    (the only fields that read the declared names covariantly). *)
Lemma realized_env_model_restr {cf : checker_flags} univs retro (ds db : global_declarations) (g : genv) :
  (forall x, In x ds -> In x db) ->
  (forall c cb, declared_constant (mk_global_env univs ds retro) c cb ->
    wfm (declared_name (mk_global_env univs ds retro)) 0 cb.(cst_type) /\
    forall b, cb.(cst_body) = Some b -> wfm (declared_name (mk_global_env univs ds retro)) 0 b) ->
  (forall ind mdecl idecl, declared_inductive (mk_global_env univs ds retro) ind mdecl idecl ->
    ind_closed (declared_name (mk_global_env univs ds retro)) mdecl idecl ×
    tclosed (declared_name (mk_global_env univs ds retro)) #|mdecl.(ind_params)| (List.rev idecl.(ind_indices))) ->
  realized_env_model (mk_global_env univs db retro) g ->
  realized_env_model (mk_global_env univs ds retro) g.
Proof.
  intros hin hw hc R.
  have hdc : forall c cb, declared_constant (mk_global_env univs ds retro) c cb ->
    declared_constant (mk_global_env univs db retro) c cb by (intros c cb; apply hin).
  have hdm : forall c m, declared_minductive (mk_global_env univs ds retro) c m ->
    declared_minductive (mk_global_env univs db retro) c m by (intros c m; apply hin).
  have hdi : forall i m b, declared_inductive (mk_global_env univs ds retro) i m b ->
    declared_inductive (mk_global_env univs db retro) i m b by (intros i m b [h1 h2]; split; [exact (hdm _ _ h1)|exact h2]).
  constructor; [exact (rm_ok _ _ R)|]. constructor.
  - exact hw.
  - intros ? ? ? ? ? ? h. exact (rm_type _ _ R _ _ _ _ _ _ (hdc _ _ h)).
  - intros ? ? ? ? ? ? h. exact (rm_body _ _ R _ _ _ _ _ _ (hdc _ _ h)).
  - intros ? ? ? ? ? h. exact (rm_quot _ _ R _ _ _ _ _ (hdc _ _ h)).
  - intros ? ? ? h. exact (rm_quot_ty _ _ R _ _ _ (hdc _ _ h)).
  - intros ? ? ? ? h. exact (rm_quot_lift _ _ R _ _ _ _ (hdc _ _ h)).
  - intros ? ? ? ? ? ? ? h. exact (rm_ind _ _ R _ _ _ _ _ _ _ (hdi _ _ _ h)).
  - intros ? ? ? ? ? ? ? h φ. exact (rm_sub _ _ R φ _ _ _ _ _ _ _ (hdi _ _ _ h)).
  - intros ? ? ? ? ? ? h. exact (rm_empty _ _ R _ _ _ _ _ _ (hdi _ _ _ h)).
  - intros ? ? ? ? ? ? ? h. exact (rm_noctors _ _ R _ _ _ _ _ _ _ (hdi _ _ _ h)).
  - intros ? ? ? ? ? ? ? h. exact (rm_ctor _ _ R _ _ _ _ _ _ _ (hdi _ _ _ h)).
  - intros ? ? ? ? ? ? ? ? h. exact (rm_branch _ _ R _ _ _ _ _ _ _ _ (hdi _ _ _ h)).
  - intros ? ? ? h. exact (fst (hc _ _ _ h)).
  - intros ? ? h. exact (rm_udecl _ _ R _ _ (hdm _ _ h)).
  - intros ? ? ? ? ? ? ? h. exact (rm_small _ _ R _ _ _ _ _ _ _ (hdi _ _ _ h)).
  - intros ? ? ? ? ? ? h. exact (rm_single_ctors _ _ R _ _ _ _ _ _ (hdi _ _ _ h)).
  - intros ? ? ? ? ? ? ? ? h. exact (rm_single_args _ _ R _ _ _ _ _ _ _ _ (hdi _ _ _ h)).
  - intros ? ? ? h. exact (rm_irr _ _ R _ _ _ (hdi _ _ _ h)).
  - intros ? ? ? h. exact (rm_proj_rec _ _ R _ _ _ (hdi _ _ _ h)).
  - intros ? ? ? ? ? ? ? h. exact (rm_field_prop _ _ R _ _ _ _ _ _ _ (hdi _ _ _ h)).
  - intros ? ? ? h h'. exact (rm_uniq _ _ R _ _ _ (hdm _ _ h) (hdm _ _ h')).
  - exact (rm_prim_free _ _ R).
  - intros ? ? ? ? ? h φ. exact (rm_rec _ _ R φ _ _ _ _ _ (hdm _ _ h)).
  - intros ? ? ? ? ? ? ? ? ? ? ? ? h. exact (rm_recarg _ _ R _ _ _ _ _ _ _ _ _ _ _ _ (hdi _ _ _ h)).
  - intros ? ? ? h. exact (snd (hc _ _ _ h)).
  - intros ? ? ? ? ? ? ? ? h. exact (rm_cidx _ _ R _ _ _ _ _ _ _ _ (hdi _ _ _ h)).
  - intros ? ? ? ? ? ? ? ? ? h. exact (rm_var _ _ R _ _ _ _ _ _ _ _ _ (hdi _ _ _ h)).
Qed.

(** The scope check of a block in the environment up to it. *)
Definition born_scopeb univs retro (base : global_declarations) kn md : bool :=
  mvp_closedb (declared_name (mk_global_env univs ((kn, InductiveDecl md) :: base) retro)) md.

(** The born top restricted to the block over its base. *)
Lemma born_top_restr {cf : checker_flags} univs retro base kn md tg mt (g g0 : genv) :
  born_scopeb univs retro base kn md ->
  realized_env_model (mk_global_env univs base retro) g0 ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl md) :: (tg, InductiveDecl mt) :: base) retro) g ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl md) :: base) retro) g.
Proof.
  intros hs Rb R. set (S := mk_global_env univs ((kn, InductiveDecl md) :: base) retro).
  have himp : forall c, declared_name (mk_global_env univs base retro) c -> declared_name S c.
  { intros c h. rw /declared_name /=. rw /declared_name in h. by rw h orb_true_r. }
  apply (realized_env_model_restr univs retro ((kn, InductiveDecl md) :: base)
    ((kn, InductiveDecl md) :: (tg, InductiveDecl mt) :: base) g); [| | |exact R].
  - intros x [->|h]; [left; reflexivity|right; right; exact h].
  - intros c cb [e|h]; [discriminate e|].
    have [h1 h2] := rm_wfm _ _ Rb c cb h.
    split; [exact (wfm_impl _ _ _ _ himp h1)|intros b hb; exact (wfm_impl _ _ _ _ himp (h2 b hb))].
  - intros ind mdecl idecl [hm hn]. destruct hm as [e|hm].
    + injection e as e1 e2. subst mdecl.
      split; [exact (mvp_closedb_spec _ _ _ _ hs hn)|exact (mvp_closedb_indices _ _ _ _ hs hn)].
    + have hdi : declared_inductive (mk_global_env univs base retro) ind mdecl idecl by split.
      split; [exact (ind_closed_impl _ _ _ _ himp (rm_closed _ _ Rb _ _ _ hdi))|
              exact (tclosed_impl _ _ _ _ himp (rm_idxcl _ _ Rb _ _ _ hdi))].
Qed.

(** Run 236: the fold component [born_groups] (joint recursor).  The
    interpretation of the inductives named off the new block is kept by
    every fold step ([born_offk]): a constant step keeps [g_ind], a nested
    step only redefines [kn] (its leaves are [block_step], [nested_step],
    [nested_tau_step] at [kn] and [zeta_genv]), a born step agrees off
    [kn] and its target ([born_aliasg]). *)
Definition born_offk (kn : kername) (g g' : genv) : Prop :=
  forall ind u v a, (inductive_mind ind == kn) = false -> g'.(g_ind) ind u v a = g.(g_ind) ind u v a.

Lemma born_offk_refl kn g : born_offk kn g g.
Proof. intros ind u v a _. reflexivity. Qed.

Lemma born_offk_block kn g md : born_offk kn g (block_step g kn md).
Proof. intros ind u v a h. cbn. rw /ind_of h. reflexivity. Qed.

Lemma born_offk_nested kn g tg mt nb : born_offk kn g (nested_step g kn tg mt nb).
Proof. intros ind u v a h. cbn. rw h. reflexivity. Qed.

Lemma born_offk_tau kn g tg mt caps nb : born_offk kn g (TauGenv.nested_tau_step g kn tg mt caps nb).
Proof. intros ind u v a h. cbn. rw h. reflexivity. Qed.

Lemma born_offk_zeta kn g h kn' md : born_offk kn g h -> born_offk kn g (zeta_genv h kn' md).
Proof. intros e ind u v a hi. exact (e ind u v a hi). Qed.

Lemma born_offk_if kn g (c : bool) h1 h2 : born_offk kn g h1 -> born_offk kn g h2 -> born_offk kn g (if c then h1 else h2).
Proof. by case: c. Qed.

Ltac born_offk_t :=
  lazymatch goal with
  | |- born_offk ?kn ?g ?g => exact (born_offk_refl kn g)
  | |- born_offk ?kn ?g (if ?b then _ else _) => refine (born_offk_if _ _ _ _ _ _ _); born_offk_t
  | |- born_offk ?kn ?g (match ?x with Some _ => _ | None => _ end) => destruct x; born_offk_t
  | |- born_offk ?kn ?g (block_step ?g ?kn _) => apply born_offk_block
  | |- born_offk ?kn ?g (nested_step ?g ?kn _ _ _) => apply born_offk_nested
  | |- born_offk ?kn ?g (TauGenv.nested_tau_step ?g ?kn _ _ _ _) => apply born_offk_tau
  | |- born_offk ?kn ?g (zeta_genv _ _ _) => apply born_offk_zeta; born_offk_t
  | |- born_offk ?kn ?g (let x := _ in _) => cbv zeta; born_offk_t
  | |- born_offk ?kn ?g ?h => let h' := eval red in h in change_no_check (born_offk kn g h'); born_offk_t
  end.

Lemma born_offk_step_nx {cf : checker_flags} {orc : mvp_orc} ncs g rest kn md :
  born_offk kn g (genv_step_nx ncs g rest kn md).
Proof. rw /genv_step_nx. born_offk_t. Qed.

(** The groups carried along a step that keeps the inductives off [kn]. *)
Definition born_groups_offk {cf : checker_flags} (P P' : kername -> bool) kn (g g' : genv)
  (sub : forall c, P c = true -> P' c = true) (ne : forall c, P c = true -> (kn == c) = false)
  (e : born_offk kn g g') (Gs : born_groups P g) : born_groups P' g'.
Proof.
  refine (born_groups_transport P P' g g' sub _ Gs). constructor.
  intros ind u v a hP.
  have e' : (inductive_mind ind == kn) = false.
  { have h := ne _ hP. destruct (eqb_spec (inductive_mind ind) kn) as [e0|]; [|reflexivity].
    rw e0 eqb_refl in h. discriminate. }
  rw (e ind u v a e'). exact (eqS_refl _).
Defined.

(** The groups after a born step: the step's own group, then the earlier
    groups transported along the agreement off [kn] and the target. *)
Definition born_groups_born {cf : checker_flags} univs retro (base : global_declarations) (Σn : global_env)
  kn tg mt nb (g g' : genv)
  (fkn : fresh_global kn base) (ftg : fresh_global tg base)
  (sub : forall c, declared_name (mk_global_env univs base retro) c = true -> declared_name Σn c = true)
  (dkn : declared_name Σn kn = true)
  (a : born_aliasg g g' kn tg mt nb (mk_global_env univs base retro))
  (Gs : born_groups (declared_name (mk_global_env univs base retro)) g) : born_groups (declared_name Σn) g'.
Proof.
  have ntg : forall c, declared_name (mk_global_env univs base retro) c = true ->
    negb (kn == c) && negb (tg == c) = true.
  { intros c h. have e1 := declared_name_fresh univs retro kn base c fkn h.
    have e2 := declared_name_fresh univs retro tg base c ftg h.
    destruct (eqb_spec kn c) as [->|]; [by elim e1|].
    destruct (eqb_spec tg c) as [->|]; [by elim e2|reflexivity]. }
  have subk : forall c, (kn == c) || declared_name (mk_global_env univs base retro) c = true ->
    declared_name Σn c = true.
  { intros c h. move/orP: h => [h|h]; [destruct (eqb_spec kn c) as [e|]; [rw -e; exact dkn|discriminate]|exact (sub c h)]. }
  destruct a as [_ [[ag] G]].
  exact (born_group_transport _ _ g' g' subk (ModelSets.box (fun ind u v a _ => eqS_refl _)) G
    :: born_groups_transport _ _ g g' sub (ModelSets.box (gind_agree_mono _ _ g g' ntg ag)) Gs).
Defined.

Section Fold.
Context {cf : checker_flags} {orc : mvp_orc}.

(** The born step at the two table choices of the wrapper. *)
Definition born_fold_stepb univs retro (base : global_declarations) kn md : bool :=
  if born_scopeb univs retro base kn md then
  if born_step_b (orc := orc) (hxf := mvp_hkcusxwnoplcitbdergyaf_on) (cf := cf) true true
       born_ftf born_ft2f born_Lff born_tu univs retro base kn md then true else
     born_step_b (orc := orc) (hxf := mvp_hkcusxwnoplcitbdergyaf_on) (cf := cf) true true
       born_ftf born_ft2r born_Lff born_tur univs retro base kn md
  else false.

Fixpoint mvp_env_okb_nbf_d (ncs : list (term × NestedMvpNorm.mvp_nc)) univs retro (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => mvp_env_okb_nbf_d ncs univs retro rest
  | (kn, InductiveDecl md) :: rest =>
    (if mvp_block_okb_nx ncs rest kn md then true else born_fold_stepb univs retro rest kn md) &&
    mvp_env_okb_nbf_d ncs univs retro rest
  end.

Definition mvp_env_okb_nbf (ncs : list (term × NestedMvpNorm.mvp_nc)) (Σ : global_env) : bool :=
  mvp_env_okb_nbf_d ncs Σ.(universes) Σ.(retroknowledge) Σ.(declarations).

(** The old gate is an instance of the fold. *)
Lemma mvp_env_okb_nbf_d_of_n ncs univs retro decls :
  mvp_env_okb_n ncs decls = true -> mvp_env_okb_nbf_d ncs univs retro decls = true.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn [mvp_env_okb_nbf_d]; [done|exact IH|].
  rw mvp_env_okb_n_ind => /andP [-> h]. exact (IH h).
Qed.

(** Run 236: the fold with the joint component: the model carries the
    born groups of the replaced steps, over the names of the environment. *)
Theorem mvp_env_okb_nbf_modelg ncs univs retro decls {hup : mvp_up_sound univs.2} :
  retro = Retroknowledge.empty ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs decls retro) ->
  axiom_free (mk_global_env univs decls retro) ->
  mvp_env_okb_nbf_d ncs univs retro decls = true ->
  ∑ g : genv, realized_env_model (mk_global_env univs decls retro) g ×
    born_groups (declared_name (mk_global_env univs decls retro)) g.
Proof.
  intros hretro. induction decls as [|[kn d] rest IH]; intros wfs haf hok.
  - exists (genv_checked_n ncs []). split; [|exact []]. destruct wfs as [[hu] hd].
    exact (nested_env_model_n ncs univs retro [] (hup := hup) hretro hu hd haf eq_refl).
  - have wfr := mvp_kk_wf_tail univs retro _ _ wfs.
    have [hafr hax] := mvp_kk_axf_tail univs retro _ _ haf.
    have fkn : fresh_global kn rest.
    { destruct wfs as [_ hd]. cbn in hd. depelim hd. by destruct o. }
    have sub : forall c, declared_name (mk_global_env univs rest retro) c = true ->
      declared_name (mk_global_env univs ((kn, d) :: rest) retro) c = true
      := fun c h => declared_name_cons univs retro kn d rest c h.
    have ne : forall c, declared_name (mk_global_env univs rest retro) c = true -> (kn == c) = false.
    { intros c h. have e := declared_name_fresh univs retro kn rest c fkn h.
      destruct (eqb_spec kn c) as [->|]; [by elim e|reflexivity]. }
    destruct d as [cb|md]; cbn [mvp_env_okb_nbf_d] in hok.
    + have [g [R Gs]] := IH wfr hafr hok.
      exists (mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)). split.
      * exact (mvp_kkbx_model_const univs retro rest kn cb g wfs hax R).
      * exact (born_groups_offk _ _ kn g (mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)) sub ne
          (fun ind u v a _ => eq_refl) Gs).
    + move/andP: hok => [hblk hok]. have [g [R Gs]] := IH wfr hafr hok.
      case hn: (mvp_block_okb_nx ncs rest kn md) in hblk.
      * exists (genv_step_nx ncs g rest kn md). split.
        { subst retro. destruct wfs as [[hu] hd]. cbn in hd. depelim hd.
          exact (nested_env_step_n ncs univs rest kn md g (hup := hup) hu hd o R hn). }
        exact (born_groups_offk _ _ kn g _ sub ne (born_offk_step_nx ncs g rest kn md) Gs).
      * rw /born_fold_stepb in hblk.
        case hs: (born_scopeb univs retro rest kn md) in hblk; [|discriminate].
        have step : forall tg mt (g' : genv),
          tg = mvp_target_name rest kn ->
          realized_env_model (mk_global_env univs ((kn, InductiveDecl md) :: (tg, InductiveDecl mt) :: rest) retro) g' ->
          born_aliasg g g' kn tg mt #|md.(ind_bodies)| (mk_global_env univs rest retro) ->
          ∑ g : genv, realized_env_model (mk_global_env univs ((kn, InductiveDecl md) :: rest) retro) g ×
            born_groups (declared_name (mk_global_env univs ((kn, InductiveDecl md) :: rest) retro)) g.
        { intros tg mt g' -> R' a. exists g'. split; [exact (born_top_restr univs retro rest kn md _ _ g' g hs R R')|].
          refine (born_groups_born univs retro rest _ kn _ mt _ g g' fkn (mvp_target_name_fresh rest kn) sub _ a Gs).
          rw /declared_name /= eqb_refl. reflexivity. }
        case hb: (born_step_b _ _ _ _ _ _ _ _ _ _ _) in hblk.
        { have [_ [g' [R' a]]] := born_step_modelg (hpxs := mvp_px_sound_hkcusxwnoplcitbdergyaf) (ft := mvp_ft_nil)
            true true born_ftf born_ft2f born_Lff born_tu univs retro (hup := hup) kn md rest g wfs R hb.
          exact (step _ _ g' eq_refl R' a). }
        { have [_ [g' [R' a]]] := born_step_modelg (hpxs := mvp_px_sound_hkcusxwnoplcitbdergyaf) (ft := mvp_ft_nil)
            true true born_ftf born_ft2r born_Lff born_tur univs retro (hup := hup) kn md rest g wfs R hblk.
          exact (step _ _ g' eq_refl R' a). }
Qed.

Theorem mvp_env_okb_nbf_model ncs univs retro decls {hup : mvp_up_sound univs.2} :
  retro = Retroknowledge.empty ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs decls retro) ->
  axiom_free (mk_global_env univs decls retro) ->
  mvp_env_okb_nbf_d ncs univs retro decls = true ->
  ∑ g : genv, realized_env_model (mk_global_env univs decls retro) g.
Proof.
  intros hretro wfs haf hok. have [g [R _]] := mvp_env_okb_nbf_modelg ncs univs retro decls (hup := hup) hretro wfs haf hok.
  exact (existT _ g R).
Qed.

(** Reading lemmas for the tests: the fold over a prefix of [n]
    declarations ([mvp_env_okb_nbf_seg]) and the born step at either table
    choice, without evaluating the other one. *)
Fixpoint mvp_env_okb_nbf_seg (ncs : list (term × NestedMvpNorm.mvp_nc)) univs retro (n : nat) (decls : global_declarations) : bool :=
  match n, decls with
  | 0, _ | _, [] => true
  | S n, (_, ConstantDecl _) :: rest => mvp_env_okb_nbf_seg ncs univs retro n rest
  | S n, (kn, InductiveDecl md) :: rest =>
    (if mvp_block_okb_nx ncs rest kn md then true else born_fold_stepb univs retro rest kn md) &&
    mvp_env_okb_nbf_seg ncs univs retro n rest
  end.

Lemma mvp_env_okb_nbf_d_seg ncs univs retro n decls :
  mvp_env_okb_nbf_seg ncs univs retro n decls = true ->
  mvp_env_okb_nbf_d ncs univs retro (skipn n decls) = true ->
  mvp_env_okb_nbf_d ncs univs retro decls = true.
Proof.
  revert decls. induction n as [|n IH]; intros [|[kn [cb|md]] rest] h1 h2; try exact h2.
  - exact (IH rest h1 h2).
  - cbn [mvp_env_okb_nbf_seg] in h1. cbn [mvp_env_okb_nbf_d]. move/andP: h1 => [-> h1].
    exact (IH rest h1 h2).
Qed.

Lemma born_fold_stepb_of_f univs retro base kn md :
  born_scopeb univs retro base kn md = true ->
  born_step_b (orc := orc) (hxf := mvp_hkcusxwnoplcitbdergyaf_on) (cf := cf) true true
    born_ftf born_ft2f born_Lff born_tu univs retro base kn md = true ->
  born_fold_stepb univs retro base kn md = true.
Proof. rw /born_fold_stepb => -> ->. reflexivity. Qed.

Lemma born_fold_stepb_of_r univs retro base kn md :
  born_scopeb univs retro base kn md = true ->
  born_step_b (orc := orc) (hxf := mvp_hkcusxwnoplcitbdergyaf_on) (cf := cf) true true
    born_ftf born_ft2r born_Lff born_tur univs retro base kn md = true ->
  born_fold_stepb univs retro base kn md = true.
Proof. rw /born_fold_stepb => -> ->. by case: born_step_b. Qed.

Lemma born_step_b_of {hxf : mvp_hxf} sb wd ftf ft2f Lff tu univs retro base kn md :
  mvp_kkbx_born_okb (orc := orc) (hxf := hxf) (cf := cf) sb wd ftf ft2f Lff univs retro base kn md = true ->
  born_arm_certb (orc := orc) (hxf := hxf) (cf := cf) sb ftf ft2f Lff tu univs retro base kn md = true ->
  born_step_b (orc := orc) (hxf := hxf) (cf := cf) sb wd ftf ft2f Lff tu univs retro base kn md = true.
Proof. rw /born_step_b => -> ->. reflexivity. Qed.

Lemma mvp_env_okb_nbf_d_born ncs univs retro kn md rest :
  born_fold_stepb univs retro rest kn md = true ->
  mvp_env_okb_nbf_d ncs univs retro rest = true ->
  mvp_env_okb_nbf_d ncs univs retro ((kn, InductiveDecl md) :: rest) = true.
Proof. cbn [mvp_env_okb_nbf_d] => -> ->. by case: mvp_block_okb_nx. Qed.

(** Run 151: the wrapper gate with the born fold, lazily. *)
Definition mvp_env_okb_nb (ncs : list (term × NestedMvpNorm.mvp_nc)) (Σ : global_env) : bool :=
  if mvp_env_okb_nb_r150 ncs Σ then true else mvp_env_okb_nbf ncs Σ.

Lemma mvp_env_okb_nb_of_r150 ncs Σ : mvp_env_okb_nb_r150 ncs Σ = true -> mvp_env_okb_nb ncs Σ = true.
Proof. by rw /mvp_env_okb_nb => ->. Qed.

Lemma mvp_env_okb_nb_of_r147 ncs Σ : mvp_env_okb_nb_r147 ncs Σ = true -> mvp_env_okb_nb ncs Σ = true.
Proof. move=> h. exact (mvp_env_okb_nb_of_r150 ncs Σ (mvp_env_okb_nb_r150_of_r147 ncs Σ h)). Qed.

Lemma mvp_env_okb_nb_of_n ncs Σ : mvp_env_okb_n ncs Σ.(declarations) = true -> mvp_env_okb_nb ncs Σ = true.
Proof. move=> h. exact (mvp_env_okb_nb_of_r150 ncs Σ (mvp_env_okb_nb_r150_of_n ncs Σ h)). Qed.

Lemma mvp_env_okb_nb_of_f ncs Σ : mvp_env_okb_nbf ncs Σ = true -> mvp_env_okb_nb ncs Σ = true.
Proof. rw /mvp_env_okb_nb => ->. by case: mvp_env_okb_nb_r150. Qed.

Theorem checked_consistency_gen_nb (ncs : list (term × NestedMvpNorm.mvp_nc)) (Σ : global_env_ext) na s t
  {hup : mvp_up_sound (global_constraints Σ.1)} :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ ->
  axiom_free Σ.1 -> mvp_env_okb_nb ncs Σ.1 = true ->
  Sort.is_propositional s = true ->
  @typing cf structural_guard_checker Σ [] t (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False.
Proof.
  intros hretro hwf haf hok hs ht. move: hok. rw /mvp_env_okb_nb.
  case h150: mvp_env_okb_nb_r150 => /= hf.
  - exact (checked_consistency_gen_nb_r150 ncs Σ na s t (hup := hup) hretro hwf haf h150 hs ht).
  - destruct Σ as [[univs decls retro] φ]; cbn in *.
    have [g R] := mvp_env_okb_nbf_model ncs univs retro decls (hup := hup) hretro (fst hwf) haf hf.
    exact (realized_consistency (mk_global_env univs decls retro, φ) _ R na s t hwf hs ht).
Qed.

End Fold.

Definition checked_prop_consistency_nb {orc : mvp_orc} ncs Σ {hup : mvp_up_sound (global_constraints Σ.1)}
  na t hretro hwf haf hok ht :=
  checked_consistency_gen_nb (cf := prop_checker_flags) (orc := orc) ncs Σ (hup := hup) na sProp t hretro hwf haf hok eq_refl ht.
Definition checked_sprop_consistency_nb {orc : mvp_orc} ncs Σ {hup : mvp_up_sound (global_constraints Σ.1)}
  na t hretro hwf haf hok ht :=
  checked_consistency_gen_nb (cf := sprop_checker_flags) (orc := orc) ncs Σ (hup := hup) na sSProp t hretro hwf haf hok eq_refl ht.

End ModelNestedBornFold.
