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
From MetaRocq.SetModel Require Import NestedMvpCompileIx NestedMvpIContainerIx NestedMvpOrigIxChecks NestedMvpBornTwinsIx NestedMvpBornNoInner.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelGenericBlockRealization ModelNestedFieldOkG ModelNestedNewInd ModelNestedIndexedRealization.
From MetaRocq.SetModel Require Import ModelNestedTau ModelNestedTauCopy ModelNestedTauGenv ModelNestedTauCorr NestedMvpXOracle ModelNestedTauNp.
From MetaRocq.SetModel Require Import ModelNestedBornBlock.
From MetaRocq.SetModel Require Import ModelNestedBornNp ModelNestedBornKbx ModelNestedBornKbxNp ModelNestedBornKbxTau ModelNestedKKBornFoldIx NestedMvpNormGenUpA NestedMvpBornBeta2 NestedMvpBornInstIx NestedMvpBornChecks NestedMvpBornIxK NestedMvpNormGen.
From MetaRocq.SetModel Require Import ModelNestedEnvCons NestedMvpNorm NestedMvpNormPass ModelNestedNormBlock NestedMvpNormPassOn NestedMvpZeta NestedMvpZetaTyping ModelNestedZetaBlock ModelNestedEnv.
From MetaRocq.SetModel Require Import ModelNestedBornOrc ModelNestedBornCaps ModelNestedBornArgs ModelNestedBetaInst ModelNestedBornCert.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard.
From MetaRocq.SetModel Require NestedMvpNorm.
From MetaRocq.SetModel Require Import ConsistencySpec.
From MetaRocq.SetModel Require Import NestedMvpBornRank NestedMvpMutualizeK NestedMvpMutualizeKK NestedMvpMutualizeKLast NestedMvpMutualizeKKEnv.
From MetaRocq.SetModel Require Import NestedMvpMutualizeKKeptP NestedMvpMutualizePos ModelNestedGenv ModelNestedKKBorn ModelNestedBornWf.
From MetaRocq.SetModel Require Import NestedMvpBornKb NestedMvpNormGenWl NestedMvpEnvLevels NestedMvpBornNuU ModelNestedBornEnv.
From MetaRocq.SetModel Require Import NestedMvpNormGenRu.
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
Proof. rewrite /mvp_env_okb_nb_r147 /mvp_env_okb_nb_r150. case: mvp_env_okb_n => //= ->. done. Qed.

Lemma mvp_env_okb_nb_r150_of_n ncs Σ : mvp_env_okb_n ncs Σ.(declarations) = true -> mvp_env_okb_nb_r150 ncs Σ = true.
Proof. by rewrite /mvp_env_okb_nb_r150 => ->. Qed.

Theorem checked_consistency_gen_nb_r150 (ncs : list (term × NestedMvpNorm.mvp_nc)) (Σ : global_env_ext) na s t
  {hup : mvp_up_sound (global_constraints Σ.1)} :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ ->
  axiom_free Σ.1 -> mvp_env_okb_nb_r150 ncs Σ.1 = true ->
  Sort.is_propositional s = true ->
  @typing cf structural_guard_checker Σ [] t (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False.
Proof.
  destruct Σ as [[univs decls retro] φ]; cbn in *. intros hretro hwf haf hok hs ht.
  move: hok. rewrite /mvp_env_okb_nb_r150 /=. case hn: mvp_env_okb_n => /=; [move=> _|case hg: born_arm_gb => /= hb].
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
