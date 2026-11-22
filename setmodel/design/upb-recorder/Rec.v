From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SafeChecker Require Import PCUICNativeTypingData.
From MetaRocq.PCUIC Require PCUICCumulativitySpec.
From MetaRocq.SetModel Require Import SetTheory NestedMvpElab NestedMvpElabTests NestedMvpInfer NestedMvpTarget NestedMvpMutualize NestedMvpMutualizeK NestedMvpMutualizeKK NestedMvpMutualizeKLast NestedMvpIContainer NestedMvpCompile SupportedNestedSpec NestedMutualSyntax NestedMutualDeclarations ModelNestedGenv ModelNestedEnv NestedMvpMutualizeKKEnv NestedMvpBornChecks NestedMvpBorn NestedMvpZeta NestedMvpShare NestedMvpShareChecks NestedMvpBornIx NestedMvpBornIxK NestedMvpBornIxC NestedMvpBornIxW NestedMvpConvD NestedMvpConv NestedMvpNorm NestedMvpNormPass NestedMvpZeta NestedMvpNormGen NestedMvpBornChecks NestedMvpBornStrip NestedMvpBornStripC NestedMvpNormGenCopy NestedMvpNormGenWl NestedMvpBornFix NestedMvpBetaChain NestedMvpNorm2 NestedMvpBornBeta2 NestedMvpNormGen2 NestedMvpBornNu NestedMvpNormGen3 NestedMvpCvLead NestedMvpBornChecksN3 NestedMvpBornLevels NestedMvpBornIxAll NestedMvpArgUp NestedMvpBornSortEq NestedMvpBornLevelsSrc NestedMvpBornUp.
From Stdlib Require Import ssrbool.
Local Open Scope bs_scope.
#[local] Existing Instance config.prop_checker_flags.
#[local] Instance r83_hxf : mvp_hxf := @mvp_hkcusxwnoplcitbdergyaf_on config.prop_checker_flags.
#[local] Instance r83_ft : mvp_ftab := mvp_ft_nil.
Definition orc_all : mvp_orc := {| mvp_upb := fun _ _ => true; mvp_tbl := []; mvp_extb := true; NestedMvpInfer.mvp_fasb := false |}.
#[local] Instance orc_f : mvp_orc := mvp_orc_fas orc_all.
Definition kn := el_kn.
Definition rest := el_rest_b.
Definition md := mvp_elab_block (lookup_global el_rest_b) el_kn typing_block.
Definition cs := mvp_k_conts ((kn, InductiveDecl md) :: rest).
Definition idx {A} (l : list A) := combine (seq 0 #|l|) l.
From MetaRocq.SetModel Require Import NestedMvpArgUp NestedMvpArgSOpen NestedMvpInferZ NestedMvpArgSOpenZ NestedMvpBornN5.
From MetaRocq.SetModel Require Import NestedMvpConvZ NestedMvpArgSOpenZ7 NestedMvpRechain NestedMvpRechainD.
From MetaRocq.SetModel Require Import NestedMvpInferS NestedMvpArgSOpenZ8.
From MetaRocq.SetModel Require Import NestedMvpConvZT NestedMvpArgSOpenZ9.
From MetaRocq.PCUIC Require Import PCUICWfUniverses.
From MetaRocq.SetModel Require Import NestedMvpRechain.
From MetaRocq.SetModel Require Import NestedInductiveRenaming NestedMvpTyping NestedMutualSyntax.
From MetaRocq.PCUIC Require Import PCUICCumulativitySpec.
Local Open Scope list_scope.
Definition envlv (D : global_declarations) : LevelSet.t :=
  fold_right (fun d acc => match d.2 with
    | ConstantDecl cb => mvp_lv cb.(cst_type) (match cb.(cst_body) with Some b => mvp_lv b acc | None => acc end)
    | InductiveDecl m => mvp_lv_block m acc end) (LevelSet.singleton Level.lzero) D.
From MetaRocq.Common Require Import UniversesDec.
From MetaRocq.SetModel Require Import NestedMvpOrcTab.
Definition mem2 (F : list (sort * sort)) s s' := existsb (fun p => (p.1 == s) && (p.2 == s')) F.
Definition mk (l : list (Level.t * nat)) : sort :=
  sType (match l with
  | e :: r => fold_left (fun u e => Universe.sup u (Universe.make e)) r (Universe.make e)
  | [] => Universe.of_level Level.lzero end).
(* run 107: 115 sort pairs certified true by mvp_tab_certw (restricted constraint sets) *)
Definition ok115 : list (sort * sort) := [
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.1242", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.791", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.126", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.137", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1236", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.904", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.895", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.82", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1228", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1236", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0)], mk [(Level.level "Corelib.Init.Datatypes.86", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1228", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1236", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICAst.210", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.532", 0); (Level.level "MetaRocq.Common.BasicAst.533", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.532", 0); (Level.level "MetaRocq.Common.BasicAst.533", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.level "Corelib.Init.Datatypes.87", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.440", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0); (Level.level "MetaRocq.Common.Environment.84", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.439", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.EnvironmentTyping.513", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.520", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.476", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.476", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.EnvironmentTyping.513", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.520", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.470", 0)]);
  (mk [(Level.lzero, 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.470", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.790", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.83", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.1242", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.EnvironmentTyping.513", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.520", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.1242", 0)]);
  (mk [(Level.lzero, 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.1242", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.82", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.616", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.82", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.827", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.827", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.532", 0); (Level.level "MetaRocq.Common.BasicAst.533", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.532", 0); (Level.level "MetaRocq.Common.BasicAst.533", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.532", 0); (Level.level "MetaRocq.Common.BasicAst.533", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.223", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.532", 0); (Level.level "MetaRocq.Common.BasicAst.533", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.222", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.754", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.751", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.747", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.743", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.82", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.738", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.738", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1440", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.904", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1440", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.895", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.532", 0); (Level.level "MetaRocq.Common.BasicAst.533", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 1); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.532", 0); (Level.level "MetaRocq.Common.BasicAst.533", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1440", 1); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.532", 0); (Level.level "MetaRocq.Common.BasicAst.533", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1440", 1); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.532", 0); (Level.level "MetaRocq.Common.BasicAst.533", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 1); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.82", 0); (Level.level "MetaRocq.Utils.All_Forall.83", 1)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.532", 0); (Level.level "MetaRocq.Common.BasicAst.533", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 1); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.532", 0); (Level.level "MetaRocq.Common.BasicAst.533", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 1); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.82", 0); (Level.level "MetaRocq.Utils.All_Forall.83", 1)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.645", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0)], mk [(Level.level "MetaRocq.Common.BasicAst.229", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.229", 0)], mk [(Level.level "MetaRocq.Common.BasicAst.191", 0)]);
  (mk [(Level.lzero, 0)], mk [(Level.level "MetaRocq.Common.BasicAst.230", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.230", 0)], mk [(Level.level "MetaRocq.Common.BasicAst.191", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.643", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.639", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0)], mk [(Level.level "Corelib.Init.Datatypes.197", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.82", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.632", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.632", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.532", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.532", 0); (Level.level "MetaRocq.Common.BasicAst.533", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.532", 0); (Level.level "MetaRocq.Common.BasicAst.533", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.223", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.532", 0); (Level.level "MetaRocq.Common.BasicAst.533", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.222", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.82", 0); (Level.level "MetaRocq.Utils.All_Forall.83", 1)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.532", 0); (Level.level "MetaRocq.Common.BasicAst.533", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.476", 1)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.532", 0); (Level.level "MetaRocq.Common.BasicAst.533", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.476", 1)], mk [(Level.level "MetaRocq.Utils.All_Forall.82", 0); (Level.level "MetaRocq.Utils.All_Forall.83", 1)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.82", 0); (Level.level "MetaRocq.Utils.All_Forall.83", 1)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.532", 0); (Level.level "MetaRocq.Common.BasicAst.533", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.470", 1)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.532", 0); (Level.level "MetaRocq.Common.BasicAst.533", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.470", 1)], mk [(Level.level "MetaRocq.Utils.All_Forall.82", 0); (Level.level "MetaRocq.Utils.All_Forall.83", 1)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.532", 0); (Level.level "MetaRocq.Common.BasicAst.533", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.level "MetaRocq.Common.BasicAst.532", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Common.BasicAst.533", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.532", 0); (Level.level "MetaRocq.Common.BasicAst.533", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.82", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.82", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.631", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.631", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.616", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICAst.210", 0)], mk [(Level.level "MetaRocq.Common.BasicAst.791", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.534", 0); (Level.level "MetaRocq.Utils.All_Forall.535", 0); (Level.level "MetaRocq.Utils.All_Forall.536", 0); (Level.level "MetaRocq.Utils.All_Forall.537", 1)], mk [(Level.lzero, 0); (Level.lzero, 1); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.532", 0); (Level.level "MetaRocq.Common.BasicAst.533", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.616", 1); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 1); (Level.level "MetaRocq.Utils.All_Forall.223", 1); (Level.level "MetaRocq.Utils.All_Forall.224", 1); (Level.level "Stdlib.MSets.MSetInterface.28", 0)]);
  (mk [(Level.lzero, 0); (Level.lzero, 1); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.532", 0); (Level.level "MetaRocq.Common.BasicAst.533", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.616", 1); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 1); (Level.level "MetaRocq.Utils.All_Forall.223", 1); (Level.level "MetaRocq.Utils.All_Forall.224", 1); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.534", 0); (Level.level "MetaRocq.Utils.All_Forall.535", 0); (Level.level "MetaRocq.Utils.All_Forall.536", 0); (Level.level "MetaRocq.Utils.All_Forall.537", 1)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.532", 0); (Level.level "MetaRocq.Common.BasicAst.533", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.536", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.535", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.532", 0); (Level.level "MetaRocq.Common.BasicAst.533", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICAst.210", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.534", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0)], mk [(Level.level "Stdlib.Lists.List.970", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.532", 0); (Level.level "MetaRocq.Common.BasicAst.533", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.level "Corelib.Init.Datatypes.201", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICAst.136", 0)], mk [(Level.level "MetaRocq.Common.BasicAst.791", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.791", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.223", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.222", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0)], mk [(Level.level "MetaRocq.Common.BasicAst.982", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.82", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.554", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.532", 0); (Level.level "MetaRocq.Common.BasicAst.533", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0); (Level.level "MetaRocq.Common.Environment.8939", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1236", 1); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.532", 0); (Level.level "MetaRocq.Common.BasicAst.533", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0); (Level.level "MetaRocq.Common.Environment.8939", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1440", 1); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.532", 0); (Level.level "MetaRocq.Common.BasicAst.533", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0); (Level.level "MetaRocq.Common.Environment.8939", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1440", 1); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.532", 0); (Level.level "MetaRocq.Common.BasicAst.533", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0); (Level.level "MetaRocq.Common.Environment.8939", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1236", 1); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.1242", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1228", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.532", 0); (Level.level "MetaRocq.Common.BasicAst.533", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0); (Level.level "MetaRocq.Common.Environment.8939", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1210", 1); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.532", 0); (Level.level "MetaRocq.Common.BasicAst.533", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0); (Level.level "MetaRocq.Common.Environment.8939", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1440", 1); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.532", 0); (Level.level "MetaRocq.Common.BasicAst.533", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0); (Level.level "MetaRocq.Common.Environment.8939", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1440", 1); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.532", 0); (Level.level "MetaRocq.Common.BasicAst.533", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0); (Level.level "MetaRocq.Common.Environment.8939", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1210", 1); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.1242", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1206", 0)]);
  (mk [(Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.level "MetaRocq.Common.Universes.2081", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.526", 0)]);
  (mk [(Level.level "MetaRocq.Common.EnvironmentTyping.526", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.513", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1440", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.790", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.532", 0); (Level.level "MetaRocq.Common.BasicAst.533", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.level "MetaRocq.Common.BasicAst.626", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Common.BasicAst.625", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICTyping.242", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICTyping.227", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1236", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.791", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.126", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.137", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1228", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.532", 0); (Level.level "MetaRocq.Common.BasicAst.533", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICAst.136", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1210", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.791", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.126", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.137", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1206", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.532", 0); (Level.level "MetaRocq.Common.BasicAst.533", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.level "MetaRocq.Common.BasicAst.791", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Common.BasicAst.790", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.1927", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.501", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.EnvironmentTyping.513", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.520", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.501", 0)]);
  (mk [(Level.lzero, 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.501", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.83", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.532", 0); (Level.level "MetaRocq.Common.BasicAst.533", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.82", 0)]);
  (mk [(Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.level "MetaRocq.Common.Universes.2336", 0)]);
  (mk [(Level.level "MetaRocq.Common.Universes.2336", 0)], mk [(Level.level "MetaRocq.Common.Universes.2081", 0)]);
  (mk [(Level.lzero, 0)], mk [(Level.level "MetaRocq.Utils.MROption.136", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Utils.MROption.136", 0)]);
  (mk [(Level.lzero, 1)], mk [(Level.level "MetaRocq.Utils.MROption.137", 0)]);
  (mk [(Level.lzero, 0)], mk [(Level.level "MetaRocq.Common.BasicAst.191", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.532", 0); (Level.level "MetaRocq.Common.BasicAst.533", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.level "MetaRocq.Common.BasicAst.781", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Common.BasicAst.782", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.513", 0)])].

(* run 107: the 15 pairs refuted by the full leq0_universe_check *)
Definition F15 : list (sort * sort) := [
  (mk [(Level.level "Corelib.Init.Datatypes.87", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.532", 0); (Level.level "MetaRocq.Common.BasicAst.533", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.982", 0)], mk [(Level.level "Corelib.Init.Datatypes.86", 0)]);
  (mk [(Level.level "Corelib.Init.Datatypes.86", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.982", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.439", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0); (Level.level "MetaRocq.Common.Environment.84", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.440", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.82", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.532", 0); (Level.level "MetaRocq.Common.BasicAst.533", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.535", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.534", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.222", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.532", 0); (Level.level "MetaRocq.Common.BasicAst.533", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.223", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.532", 0); (Level.level "MetaRocq.Common.BasicAst.533", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.533", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.223", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.532", 0); (Level.level "MetaRocq.Common.BasicAst.533", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.222", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.532", 0); (Level.level "MetaRocq.Common.BasicAst.533", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.82", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.532", 0); (Level.level "MetaRocq.Common.BasicAst.533", 0); (Level.level "MetaRocq.Common.BasicAst.790", 0); (Level.level "MetaRocq.Common.BasicAst.791", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)]);
  (mk [(Level.level "MetaRocq.Utils.MROption.137", 0)], mk [(Level.lzero, 1)])].
Definition orcu (u : sort -> sort -> bool) : mvp_orc :=
  mvp_orc_fas {| mvp_upb := u; mvp_tbl := []; mvp_extb := true; NestedMvpInfer.mvp_fasb := false |}.
Section WU.
Context (Σ : global_declarations) (kn target : kername) (md mt : mutual_inductive_body) (Le : LevelSet.t) (u : sort -> sort -> bool).
Fixpoint wu caps ui (i : nat) prev (args : list term) (ps : context) : list (nat * bool) :=
  match args, ps with
  | a :: args, p :: ps =>
    let p' := mvp_inst_decl ui prev p in
    let rd := mvp_rcd_arg Σ target mt ui p' a in
    (i, mvp_arg_capb_n9 (orc := orcu u) (Some Le) Σ kn target md mt caps ui rd p')
    :: wu caps ui (S i) (a :: prev) args ps
  | _, _ => [] end.
End WU.
Definition mkprep (_ : unit) :=
  let mk := mvp_mutualize_kk cs rest in
  let d' := mk.1 in
  let md' := mvp_kk_ren mk.2 kn md in
  let tg := mvp_target_name d' kn in
  match mvp_born_pre_env d' kn md' with
  | Some md2 =>
    let ks := mvp_env_consts d' in
    let ft := mvp_ngen_copy_ft_wln_ks true mvp_wl_default ks d' kn tg md2 in
    let ft2 := mvp_ngen_copy_ft2nfr_ks (ft := ft) 8 true mvp_wl_default ks d' kn tg md2 in
    let b := mvp_bshare_bixk_n3 (ft := ft) (ft2 := ft2) true d' kn tg md2 in
    let T := bsh_T b in let mt := bsh_mt b in
    let L := mvp_tab_levels d' md2 T in
    Some (d', tg, md2, mt, T, LevelSet.union L (envlv d'))
  | None => None end.
Definition runp (P : global_declarations * kername * mutual_inductive_body * mutual_inductive_body * mvp_btab * LevelSet.t) (u : sort -> sort -> bool) : list (nat * list (nat * bool)) :=
  let '(d', tg, md2, mt, T, Le) := P in
  flat_map (fun e : nat * (mvp_key * list nested_binder) => let e1 := e.2 in
     match mvp_container d' e1.1 with
     | Some cmd => [(e.1, wu d' kn tg md2 mt Le u e1.2 e1.1.1.2 0 [] e1.1.2 (List.rev cmd.(ind_params)))]
     | None => [] end) (idx T).
Definition srt (s : sort) : nat * list (Level.t * nat) :=
  match s with sProp => (0, []) | sSProp => (1, []) | sType u => (2, LevelExprSet.elements u) end.
Definition seqb (s s' : sort) : bool := s == s'.
Definition tabs := (ok115, F15).
From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlChar ExtrOCamlInt63 ExtrOCamlFloats ExtrOCamlPString.
Extract Inductive bytestring.String.t => "Byte_string.t"
  [ "Byte_string.empty" "Byte_string.cons" ] "Byte_string.case".
Extract Constant bytestring.String.append => "Byte_string.append".
Extract Constant bytestring.String.eqb => "Byte_string.eqb".
Extract Constant bytestring.String.compare =>
  "(fun a b -> match Byte_string.compare a b with 0 -> Eq | n -> if n < 0 then Lt else Gt)".
Set Extraction Output Directory "UPB_REC_OUT".
Separate Extraction mkprep runp srt seqb tabs.
