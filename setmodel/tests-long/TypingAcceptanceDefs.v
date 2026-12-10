(* Distributed under the terms of the MIT license. *)
(** * Long tests of the born acceptance on [PCUICTyping.typing]: definitions

    NOT part of the default build (see [TypingAcceptance.v] for what is
    checked, how to compile and the writing rule).  This file only DEFINES
    the data of the tests and proves their generic lemmas; it evaluates
    nothing and compiles in seconds:
    - the elaborated environment of the real [typing] block ([kn], [rest],
      [md], [cs]), its KK mutualisation ([typing_d'], [typing_md']);
    - the certified table of 397 pairs of sorts ([NEW]) and the oracle [uo];
    - the preparation [prep_at o0 d' md'] (pre-environment block, the two
      field tables, the born table and block built under the oracle [o0]);
    - the boolean [full_of] of the tests, its three parts [part_of 0 .. 2]
      and the generic lemmas that read it ([final_of_acc15b],
      [kkb_born_okb_of], [full_of_parts]). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SafeChecker Require Import PCUICNativeTypingData.
From MetaRocq.PCUIC Require PCUICCumulativitySpec.
From MetaRocq.SetModel Require Import SetTheory NestedMvpElab NestedMvpElabTests NestedMvpInfer NestedMvpTarget NestedMvpMutualize NestedMvpMutualizeK NestedMvpMutualizeKK NestedMvpMutualizeKLast NestedMvpIContainer NestedMvpCompile SupportedNestedSpec NestedMutualSyntax NestedMutualDeclarations ModelNestedGenv ModelNestedEnv NestedMvpMutualizeKKEnv NestedMvpBornChecks NestedMvpBorn NestedMvpZeta NestedMvpShare NestedMvpShareChecks NestedMvpBornIx NestedMvpBornIxK NestedMvpBornIxC NestedMvpBornIxW NestedMvpConvD NestedMvpConv NestedMvpNorm NestedMvpNormPass NestedMvpNormGen NestedMvpBornStrip NestedMvpBornStripC NestedMvpBornFix NestedMvpBetaChain NestedMvpNorm2 NestedMvpBornBeta2 NestedMvpNormGen2 NestedMvpBornNu NestedMvpNormGen3 NestedMvpCvLead NestedMvpBornChecksN3 NestedMvpBornLevels NestedMvpBornIxAll NestedMvpArgUp NestedMvpBornSortEq NestedMvpBornUp.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornStrip.NestedMvpNormGenCopy MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFix.NestedMvpNormGenWl MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornSortEq.NestedMvpBornLevelsSrc.
From MetaRocq.SetModel Require Import NestedMvpArgSOpenZ10 NestedMvpArgSOpenZ11 NestedMvpInfer.
Import MetaRocq.SetModel.Nested.NestedMvpInfer.NestedMvpOrcTab.
From Stdlib Require Import ssrbool.
Local Open Scope bs_scope.
#[local] Existing Instance config.prop_checker_flags.
#[export] Instance r83_hxf : mvp_hxf := @mvp_hkcusxwnoplcitbdergyaf_on config.prop_checker_flags.
#[export] Instance r83_ft : mvp_ftab := mvp_ft_nil.
Definition orc_all : mvp_orc := {| mvp_upb := fun _ _ => true; mvp_tbl := []; mvp_extb := true; NestedMvpInfer.mvp_fasb := false |}.
Definition orc_f : mvp_orc := mvp_orc_fas orc_all.
Definition kn := el_kn.
Definition rest := el_rest_b.
Definition md := mvp_elab_block (lookup_global el_rest_b) el_kn typing_block.
Definition cs := mvp_k_conts ((kn, InductiveDecl md) :: rest).
Definition idx {A} (l : list A) := combine (seq 0 #|l|) l.
From MetaRocq.SetModel Require Import NestedMvpArgUp NestedMvpArgSOpen NestedMvpInferZ NestedMvpArgSOpenZ NestedMvpBornN5.
From MetaRocq.SetModel Require Import NestedMvpConvZ NestedMvpArgSOpenZ7 NestedMvpRechainD.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpRechainD.NestedMvpRechain.
From MetaRocq.SetModel Require Import NestedMvpInferS NestedMvpArgSOpenZ8.
From MetaRocq.SetModel Require Import NestedMvpConvZ NestedMvpArgSOpenZ9 NestedMvpConvTmpl NestedMvpArgSOpenZ10.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpConvZ.NestedMvpConvZT.
From MetaRocq.PCUIC Require Import PCUICWfUniverses.
From MetaRocq.SetModel Require Import NestedMvpRechainD.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpRechainD.NestedMvpRechain.
From MetaRocq.SetModel Require Import NestedInductiveRenaming NestedMvpTyping NestedMutualSyntax.
From MetaRocq.PCUIC Require Import PCUICCumulativitySpec.
Local Open Scope list_scope.
Definition envlv (D : global_declarations) : LevelSet.t :=
  fold_right (fun d acc => match d.2 with
    | ConstantDecl cb => mvp_lv cb.(cst_type) (match cb.(cst_body) with Some b => mvp_lv b acc | None => acc end)
    | InductiveDecl m => mvp_lv_block m acc end) (LevelSet.singleton Level.lzero) D.
From MetaRocq.Common Require Import UniversesDec.
From MetaRocq.SetModel Require Import NestedMvpInfer.
Import MetaRocq.SetModel.Nested.NestedMvpInfer.NestedMvpOrcTab.
Definition mem2 (F : list (sort * sort)) s s' := existsb (fun p => (p.1 == s) && (p.2 == s')) F.
Definition mk (l : list (Level.t * nat)) : sort :=
  sType (match l with
  | e :: r => fold_left (fun u e => Universe.sup u (Universe.make e)) r (Universe.make e)
  | [] => Universe.of_level Level.lzero end).
From MetaRocq.SetModel Require Import NestedMvpBornBodiesFinal NestedMvpSrcArity NestedMvpArgSOpenZ12 NestedMvpBornN12.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal.NestedMvpEnvLevels MetaRocq.SetModel.Nested.Pipeline.NestedMvpSrcArity.NestedMvpCopyArity.
Definition orcu (u : sort -> sort -> bool) : mvp_orc :=
  mvp_orc_fas {| mvp_upb := u; mvp_tbl := []; mvp_extb := true; NestedMvpInfer.mvp_fasb := false |}.
From MetaRocq.SetModel Require Import NestedMvpNormGen4 NestedMvpConvCert NestedMvpArgSOpenZ13.
Definition acb13 {orc : mvp_orc} {ft : mvp_ftab} (Σ : global_declarations) (kn tg : kername) (md : mutual_inductive_body)
  (ue : option LevelSet.t) (mt : mutual_inductive_body) (caps : list nested_binder) (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  mvp_args_capb_n13 ue Σ kn tg md mt caps k cmd.
From MetaRocq.SetModel Require Import NestedMvpConvRup NestedMvpArgSOpenZ14 NestedMvpBornN14 NestedMvpArgSOpenD15 NestedMvpBornGxS.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornGxS.NestedMvpBornN15.
Definition acb15 {orc : mvp_orc} {ft : mvp_ftab} (Σ : global_declarations) (kn tg : kername) (md : mutual_inductive_body)
  (ue : option LevelSet.t) (mt : mutual_inductive_body) (caps : list nested_binder) (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  mvp_args_capb_n15 ue Σ kn tg md mt caps k cmd.
(* Run 153: levels PCUICCumulativitySpec.1227/1231/1249/1257/1473 renamed to .1232/.1236/.1254/.1262/.1506
   after the merge of fully-annotated-syntax (run 152), as in [NEW419] of TypingAcceptanceDefs3.v. *)
Definition NEW : list (sort * sort) := [
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1506", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.530", 0)]);
  (mk [(Level.level "MetaRocq.Common.EnvironmentTyping.530", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1506", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1506", 1)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.530", 1)]);
  (mk [(Level.level "MetaRocq.Common.EnvironmentTyping.530", 1)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1506", 1)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.616", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.537", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.537", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.616", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 1); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.616", 1); (Level.level "MetaRocq.Utils.All_Forall.222", 1); (Level.level "MetaRocq.Utils.All_Forall.223", 1); (Level.level "MetaRocq.Utils.All_Forall.224", 1)], mk [(Level.level "MetaRocq.Utils.All_Forall.537", 1)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.537", 1)], mk [(Level.lzero, 1); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.616", 1); (Level.level "MetaRocq.Utils.All_Forall.222", 1); (Level.level "MetaRocq.Utils.All_Forall.223", 1); (Level.level "MetaRocq.Utils.All_Forall.224", 1)]);
  (mk [(Level.level "MetaRocq.Common.EnvironmentTyping.470", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.83", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.83", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.470", 0)]);
  (mk [(Level.level "MetaRocq.Common.EnvironmentTyping.470", 1)], mk [(Level.level "MetaRocq.Utils.All_Forall.83", 1)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.83", 1)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.470", 1)]);
  (mk [(Level.level "MetaRocq.Common.EnvironmentTyping.478", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.83", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.83", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.478", 0)]);
  (mk [(Level.level "MetaRocq.Common.EnvironmentTyping.478", 1)], mk [(Level.level "MetaRocq.Utils.All_Forall.83", 1)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.83", 1)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.478", 1)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1506", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1506", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1506", 1)], mk [(Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 1)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 1)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1506", 1)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.83", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.83", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 1)], mk [(Level.level "MetaRocq.Utils.All_Forall.83", 1)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.83", 1)], mk [(Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 1)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1506", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1236", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1236", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1506", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1506", 1)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1236", 1)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1236", 1)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1506", 1)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1506", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1262", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1262", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1506", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1506", 1)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1262", 1)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1262", 1)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1506", 1)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Common.BasicAst.820", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.Common.BasicAst.821", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "MetaRocq.Common.BasicAst.1012", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.1012", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "Corelib.Init.Datatypes.86", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "Corelib.Init.Datatypes.87", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICAst.210", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICAst.136", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.440", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.84", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.439", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "Corelib.Init.Datatypes.86", 0); (Level.level "Corelib.Init.Datatypes.87", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.82", 0)]);
  (mk [(Level.lzero, 1)], mk [(Level.level "MetaRocq.Utils.MROption.137", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Utils.MROption.136", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Common.BasicAst.812", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.Common.BasicAst.811", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Common.BasicAst.533", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.Common.BasicAst.532", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.811", 0)]);
  (mk [(Level.lzero, 0)], mk [(Level.level "MetaRocq.Common.BasicAst.191", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.812", 0)]);
  (mk [(Level.lzero, 0)], mk [(Level.level "MetaRocq.Utils.MROption.136", 0)]);
  (mk [(Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.level "MetaRocq.Common.Universes.2336", 0)]);
  (mk [(Level.level "MetaRocq.Common.Universes.2336", 0)], mk [(Level.level "MetaRocq.Common.Universes.2081", 0)]);
  (mk [(Level.lzero, 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.MROption.136", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0)]);
  (mk [(Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.level "MetaRocq.Common.Universes.2081", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.439", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.440", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.84", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.84", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.222", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.223", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICAst.210", 0)], mk [(Level.level "MetaRocq.Common.BasicAst.821", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.439", 0); (Level.level "MetaRocq.Utils.All_Forall.440", 0); (Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.439", 0); (Level.level "MetaRocq.Utils.All_Forall.440", 0); (Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.439", 0); (Level.level "MetaRocq.Utils.All_Forall.440", 0); (Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.439", 0); (Level.level "MetaRocq.Utils.All_Forall.440", 0); (Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.439", 0); (Level.level "MetaRocq.Utils.All_Forall.440", 0); (Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.84", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.439", 0); (Level.level "MetaRocq.Utils.All_Forall.440", 0); (Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.84", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.439", 0); (Level.level "MetaRocq.Utils.All_Forall.440", 0); (Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.82", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.534", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.535", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.536", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.82", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.82", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.82", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.82", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.222", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.223", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.920", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.927", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.920", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.927", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.920", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.927", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.920", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.927", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.911", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.918", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.911", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.918", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.911", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.918", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.911", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.918", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.920", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.927", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.920", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.927", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.911", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.918", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.911", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.918", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.82", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.82", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.82", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.82", 0); (Level.level "MetaRocq.Utils.All_Forall.83", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.82", 0); (Level.level "MetaRocq.Utils.All_Forall.83", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.82", 0); (Level.level "MetaRocq.Utils.All_Forall.83", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.82", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.82", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.82", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.478", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.478", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.478", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.478", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.82", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.470", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.470", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.470", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.536", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.616", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.535", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.616", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.534", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.616", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.616", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.616", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.616", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.84", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.439", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.440", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.1246", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "Corelib.Init.Datatypes.201", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.PCUICAst.136", 0)], mk [(Level.lzero, 0); (Level.level "Corelib.Init.Datatypes.201", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICAst.136", 0)], mk [(Level.level "Corelib.Init.Datatypes.201", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "Corelib.Init.Datatypes.201", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "Stdlib.Lists.List.970", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "Stdlib.Lists.List.970", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.1931", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.1931", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.505", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.505", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.505", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.505", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.505", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "MetaRocq.Common.BasicAst.1009", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.1009", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.EnvironmentTyping.1931", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1232", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.EnvironmentTyping.1931", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1232", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.EnvironmentTyping.1931", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1232", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.EnvironmentTyping.1931", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1232", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.84", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.EnvironmentTyping.1931", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1232", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.84", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.EnvironmentTyping.1931", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1232", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.EnvironmentTyping.1931", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1232", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.554", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.564", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.82", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.84", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.554", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.564", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.82", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.84", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.554", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.564", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.82", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.554", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.564", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.82", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.554", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.564", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.82", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.554", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.564", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.82", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.534", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.535", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.536", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.534", 0); (Level.level "MetaRocq.Utils.All_Forall.535", 0); (Level.level "MetaRocq.Utils.All_Forall.536", 0); (Level.level "MetaRocq.Utils.All_Forall.537", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.534", 0); (Level.level "MetaRocq.Utils.All_Forall.535", 0); (Level.level "MetaRocq.Utils.All_Forall.536", 0); (Level.level "MetaRocq.Utils.All_Forall.537", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.534", 0); (Level.level "MetaRocq.Utils.All_Forall.535", 0); (Level.level "MetaRocq.Utils.All_Forall.536", 0); (Level.level "MetaRocq.Utils.All_Forall.537", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.82", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.82", 0); (Level.level "MetaRocq.Utils.All_Forall.83", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Common.BasicAst.643", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.1246", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.1246", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.1246", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.1246", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.1246", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.126", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.137", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.345", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.117", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.117", 0)], mk [(Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.345", 0)], mk [(Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.117", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Common.Universes.3008", 0)]);
  (mk [(Level.level "MetaRocq.Common.EnvironmentTyping.530", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.517", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1506", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.532", 0); (Level.level "MetaRocq.Common.BasicAst.533", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1254", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.1246", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1254", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1506", 1)], mk [(Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.530", 1)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.530", 1)], mk [(Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1506", 1)]);
  (mk [(Level.level "MetaRocq.Common.EnvironmentTyping.505", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.1246", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1262", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1506", 1)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1262", 1)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1262", 1)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1506", 1)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1506", 1)], mk [(Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1262", 1)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1262", 1)], mk [(Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1506", 1)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1506", 1)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1262", 1)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1262", 1)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1506", 1)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.126", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.137", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1254", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1262", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1506", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.920", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1506", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.911", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1506", 1)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1236", 1)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1236", 1)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1506", 1)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1506", 1)], mk [(Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1236", 1)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1236", 1)], mk [(Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1506", 1)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1506", 1)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1236", 1)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1236", 1)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1506", 1)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1236", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.1931", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1236", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1254", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1262", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1254", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1262", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.level "MetaRocq.Common.EnvironmentTyping.505", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.478", 0)]);
  (mk [(Level.level "MetaRocq.Common.EnvironmentTyping.513", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.505", 0)]);
  (mk [(Level.level "MetaRocq.Common.EnvironmentTyping.530", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.513", 0)]);
  (mk [(Level.level "MetaRocq.Common.EnvironmentTyping.505", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.470", 0)]);
  (mk [(Level.lzero, 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.513", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.505", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.806", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.83", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1506", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.806", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.806", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.631", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.616", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.82", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.631", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.843", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.82", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.843", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.222", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.222", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.222", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0)]);
  (mk [(Level.lzero, 1); (Level.level "MetaRocq.Common.BasicAst.191", 1); (Level.level "MetaRocq.Utils.All_Forall.222", 1)], mk [(Level.level "MetaRocq.Utils.All_Forall.222", 1)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.222", 1)], mk [(Level.lzero, 1); (Level.level "MetaRocq.Common.BasicAst.191", 1); (Level.level "MetaRocq.Utils.All_Forall.222", 1)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.223", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.223", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.223", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0)]);
  (mk [(Level.lzero, 1); (Level.level "MetaRocq.Common.BasicAst.191", 1); (Level.level "MetaRocq.Utils.All_Forall.223", 1)], mk [(Level.level "MetaRocq.Utils.All_Forall.223", 1)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.223", 1)], mk [(Level.lzero, 1); (Level.level "MetaRocq.Common.BasicAst.191", 1); (Level.level "MetaRocq.Utils.All_Forall.223", 1)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1506", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.1931", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1506", 1)], mk [(Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 1)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 1)], mk [(Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1506", 1)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1506", 1)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 1)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 1)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1506", 1)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 1)], mk [(Level.level "MetaRocq.Utils.All_Forall.82", 0); (Level.level "MetaRocq.Utils.All_Forall.83", 1)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.82", 0); (Level.level "MetaRocq.Utils.All_Forall.83", 1)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 1)]);
  (mk [(Level.lzero, 0); (Level.lzero, 1); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.616", 1); (Level.level "MetaRocq.Utils.All_Forall.222", 1); (Level.level "MetaRocq.Utils.All_Forall.223", 1); (Level.level "MetaRocq.Utils.All_Forall.224", 1)], mk [(Level.level "MetaRocq.Utils.All_Forall.535", 0); (Level.level "MetaRocq.Utils.All_Forall.536", 0); (Level.level "MetaRocq.Utils.All_Forall.537", 1)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.535", 0); (Level.level "MetaRocq.Utils.All_Forall.536", 0); (Level.level "MetaRocq.Utils.All_Forall.537", 1)], mk [(Level.lzero, 0); (Level.lzero, 1); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.616", 1); (Level.level "MetaRocq.Utils.All_Forall.222", 1); (Level.level "MetaRocq.Utils.All_Forall.223", 1); (Level.level "MetaRocq.Utils.All_Forall.224", 1)]);
  (mk [(Level.lzero, 0); (Level.lzero, 1); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.616", 1); (Level.level "MetaRocq.Utils.All_Forall.222", 1); (Level.level "MetaRocq.Utils.All_Forall.223", 1); (Level.level "MetaRocq.Utils.All_Forall.224", 1)], mk [(Level.level "MetaRocq.Utils.All_Forall.534", 0); (Level.level "MetaRocq.Utils.All_Forall.535", 0); (Level.level "MetaRocq.Utils.All_Forall.536", 0); (Level.level "MetaRocq.Utils.All_Forall.537", 1)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.534", 0); (Level.level "MetaRocq.Utils.All_Forall.535", 0); (Level.level "MetaRocq.Utils.All_Forall.536", 0); (Level.level "MetaRocq.Utils.All_Forall.537", 1)], mk [(Level.lzero, 0); (Level.lzero, 1); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.616", 1); (Level.level "MetaRocq.Utils.All_Forall.222", 1); (Level.level "MetaRocq.Utils.All_Forall.223", 1); (Level.level "MetaRocq.Utils.All_Forall.224", 1)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICAst.136", 0)], mk [(Level.level "MetaRocq.Common.BasicAst.821", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.82", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.554", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.554", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.82", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.1246", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1232", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.Common.Universes.3008", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "MetaRocq.Common.Universes.3008", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICTyping.244", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICTyping.227", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.126", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.137", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1232", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.1931", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.530", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.505", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.222", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.223", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.82", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.746", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.746", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.755", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.759", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.763", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.766", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.82", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.632", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.632", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.470", 1); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.82", 0); (Level.level "MetaRocq.Utils.All_Forall.83", 1)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.82", 0); (Level.level "MetaRocq.Utils.All_Forall.83", 1)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.470", 1); (Level.level "MetaRocq.Common.Universes.2081", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.441", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.84", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.Utils.All_Forall.439", 0); (Level.level "MetaRocq.Utils.All_Forall.440", 0); (Level.level "MetaRocq.Utils.All_Forall.441", 0); (Level.level "MetaRocq.Utils.All_Forall.441", 1); (Level.level "Stdlib.MSets.MSetInterface.28", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.441", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.84", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.Utils.All_Forall.439", 0); (Level.level "MetaRocq.Utils.All_Forall.440", 0); (Level.level "MetaRocq.Utils.All_Forall.441", 0); (Level.level "MetaRocq.Utils.All_Forall.441", 1); (Level.level "Stdlib.MSets.MSetInterface.28", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.920", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.927", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.920", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.927", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.927", 1)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.911", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.918", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.911", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.918", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.918", 1)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.920", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.927", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.920", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.927", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.927", 1); (Level.level "Stdlib.MSets.MSetInterface.28", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.911", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.918", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.911", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.918", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.918", 1); (Level.level "Stdlib.MSets.MSetInterface.28", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.537", 0)], mk [(Level.lzero, 0); (Level.lzero, 1); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.616", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 1); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 1); (Level.level "MetaRocq.Utils.All_Forall.224", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 1); (Level.level "MetaRocq.Utils.All_Forall.534", 0); (Level.level "MetaRocq.Utils.All_Forall.535", 0); (Level.level "MetaRocq.Utils.All_Forall.536", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.MROption.136", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.643", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0)], mk [(Level.level "MetaRocq.Common.BasicAst.230", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.230", 0)], mk [(Level.level "MetaRocq.Common.BasicAst.191", 0)]);
  (mk [(Level.lzero, 0)], mk [(Level.level "MetaRocq.Common.BasicAst.229", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.229", 0)], mk [(Level.level "MetaRocq.Common.BasicAst.191", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.647", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.649", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.223", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.222", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.643", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "Corelib.Init.Datatypes.197", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "Corelib.Init.Datatypes.197", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.478", 1); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.82", 0); (Level.level "MetaRocq.Utils.All_Forall.83", 1)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.82", 0); (Level.level "MetaRocq.Utils.All_Forall.83", 1)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.478", 1); (Level.level "MetaRocq.Common.Universes.2081", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.537", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.83", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.616", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.537", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.534", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.537", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.535", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.537", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.536", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.537", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.82", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.83", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.83", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.537", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.537", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.83", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.537", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.537", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.Utils.All_Forall.534", 0); (Level.level "MetaRocq.Utils.All_Forall.535", 0); (Level.level "MetaRocq.Utils.All_Forall.536", 0); (Level.level "MetaRocq.Utils.All_Forall.537", 0); (Level.level "MetaRocq.Utils.All_Forall.537", 1); (Level.level "Stdlib.MSets.MSetInterface.28", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "Stdlib.Lists.List.970", 0)]);
  (mk [(Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 1); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.Utils.All_Forall.82", 0)]);
  (mk [(Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 1); (Level.level "MetaRocq.Common.Universes.2081", 0)]);
  (mk [(Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 1); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.Utils.All_Forall.82", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.224", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 1)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.82", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.643", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.643", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.82", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.643", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.82", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "Stdlib.Lists.List.970", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICAst.89", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.911", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.918", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.920", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.927", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.911", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.918", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.920", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.927", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "MetaRocq.Utils.All_Forall.82", 0); (Level.level "MetaRocq.Utils.All_Forall.83", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.222", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.223", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.643", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.643", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.82", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.911", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.918", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.920", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.927", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.911", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.918", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.920", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.927", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "MetaRocq.Utils.All_Forall.82", 0); (Level.level "MetaRocq.Utils.All_Forall.83", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.911", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.918", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.920", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.927", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.PCUICAst.136", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.84", 0)], mk [(Level.level "Stdlib.Lists.List.400", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.84", 0)], mk [(Level.lzero, 0); (Level.level "Stdlib.Lists.List.400", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "Stdlib.Lists.List.400", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "Stdlib.Lists.List.400", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "Corelib.Init.Datatypes.197", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "Corelib.Init.Datatypes.197", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICAst.89", 0)], mk [(Level.level "Corelib.Lists.ListDef.21", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "Corelib.Lists.ListDef.22", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICAst.89", 0)], mk [(Level.lzero, 0); (Level.level "Corelib.Lists.ListDef.21", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "Corelib.Lists.ListDef.22", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICAst.89", 0)], mk [(Level.level "Stdlib.Lists.List.400", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICAst.89", 0)], mk [(Level.lzero, 0); (Level.level "Stdlib.Lists.List.400", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "Stdlib.Lists.List.400", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "Stdlib.Lists.List.400", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.347", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.347", 0)], mk [(Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.345", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.643", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.643", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.643", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.223", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.643", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.223", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.643", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.222", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.643", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.222", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.643", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.227", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.233", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.643", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.227", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.233", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.643", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.244", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.250", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.643", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.643", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.244", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.250", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.643", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.244", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.250", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.554", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.554", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.554", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.554", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.554", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.564", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.554", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.564", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.554", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.564", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.554", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.564", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)])
].
Definition uo (s s' : sort) : bool := (s == s') || existsb (fun p => (p.1 == s) && (p.2 == s')) NEW.
From MetaRocq.SetModel Require Import NestedMvpNormGen4 NestedMvpConvRup2.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpNormGen4.NestedMvpBornKb.
From MetaRocq.SetModel Require Import NestedMvpXOracle NestedMvpBetaX NestedMvpXOracleS NestedMvpBornFields NestedMvpBornLeadGx2 NestedMvpBornL12 NestedMvpBornL15.

From MetaRocq.SetModel Require Import NestedMvpBornFinal NestedMvpBornFinalStep ModelNestedKKBornFold.

(** The translated environment in the KK layout and the renamed block
    (closed constants: the VM evaluates each of them once). *)
Definition typing_mk := mvp_mutualize_kk cs rest.
Definition typing_d' : global_declarations := typing_mk.1.
Definition typing_md' : mutual_inductive_body := mvp_kk_ren typing_mk.2 kn md.

(** The per-step tables of the test as functions of the step (the arguments
    [ftf], [ft2f], [Lff] of the born fold); [o0] is the oracle under which
    the second table is built (the first one uses no oracle). *)
Definition typing_ftf (d' : global_declarations) (kn0 tg : kername) (md2 : mutual_inductive_body) : mvp_ftab :=
  mvp_ngen_copy_ft_wln_ks_k true true mvp_wl_default (mvp_env_consts d') d' kn0 tg md2.
Definition typing_ft2f (o0 : mvp_orc) (d' : global_declarations) (kn0 tg : kername) (md2 : mutual_inductive_body) : mvp_ftab2 :=
  mvp_ngen_copy_ft2nfr4_ks_k (orc := o0) (ft := typing_ftf d' kn0 tg md2) true 8 true mvp_wl_default (mvp_env_consts d') d' kn0 tg md2.
Definition typing_Lff (d' : global_declarations) (kn0 : kername) (md' md2 : mutual_inductive_body) (T : mvp_btab) : LevelSet.t :=
  mvp_tab_levels_e d' md' md2 T.

(** The born table in mode kb over a translated environment [d'] and a
    renamed block [md'] (the pre-normalised block, the two field tables and
    the shared born data), computed once: [ks], [ft], [ft2] are let-bound
    so that the VM shares them ([ft] is [typing_ftf d' kn tg md2] and [ft2]
    is [typing_ft2f o0 d' kn tg md2], by conversion). *)
Definition PT := (global_declarations * kername * mutual_inductive_body * mvp_ftab * mvp_ftab2 * mvp_bshared * mutual_inductive_body)%type.

Definition prep_at (o0 : mvp_orc) (d' : global_declarations) (md' : mutual_inductive_body) : option PT :=
  let tg := mvp_target_name d' kn in
  match mvp_born_pre_env d' kn md' with
  | Some md2 =>
    let ks := mvp_env_consts d' in
    let ft := mvp_ngen_copy_ft_wln_ks_k true true mvp_wl_default ks d' kn tg md2 in
    let ft2 := mvp_ngen_copy_ft2nfr4_ks_k (orc := o0) (ft := ft) true 8 true mvp_wl_default ks d' kn tg md2 in
    let b := mvp_bshare_bixk_n3 (orc := o0) (ft := ft) (ft2 := ft2) true d' kn tg md2 in
    Some (d', tg, md2, ft, ft2, b, md')
  | None => None end.

(** An acceptance [acc] of the family [mvp_born_okb_gul..]
    (NestedMvpBornL12.v, NestedMvpBornL15.v) read on prepared data: the
    checks run under the certified table [orcu uo]. *)
Definition acc_ty := forall (orc : mvp_orc) (ft : mvp_ftab) (ft2 : mvp_ftab2) (d' : global_declarations) (tg : kername)
  (md2 md' : mutual_inductive_body) (b : mvp_bshared), bool.

Definition acc_of (acc : acc_ty) (P : option PT) : bool :=
  match P with
  | Some (d', tg, md2, ft, ft2, b, md') => acc (orcu uo) ft ft2 d' tg md2 md' b
  | None => false
  end.

Definition acc15b : acc_ty := fun o ft ft2 d' tg md2 md' b =>
  @mvp_born_okb_gul15b _ o ft ft2 _ true d' kn tg md2 (@acb15 o ft d' kn tg md2)
    (fun T => mvp_tab_levels_e d' md' md2 T) b.

Definition acc15 : acc_ty := fun o ft ft2 d' tg md2 md' b =>
  @mvp_born_okb_gul15 _ o ft ft2 _ true d' kn tg md2 (@acb15 o ft d' kn tg md2)
    (fun T => mvp_tab_levels_e d' md' md2 T) b.

(** The two other decidable hypotheses of the born step. *)
Definition side_of (P : option PT) : bool :=
  match P with
  | Some (d', tg, md2, ft, ft2, b, md') =>
    forallb is_assumption md2.(ind_params) && mvp_born_origs_itargetb d' kn tg md2
  | None => false
  end.

(** The boolean of the test. *)
Definition full_of (P : option PT) : bool := side_of P && acc_of acc15b P.

(** Generic consequences (no evaluation: [P], [d'], [md'] are variables). *)
Lemma full_side P : full_of P = true -> side_of P = true.
Proof. unfold full_of. intros h. apply andb_prop in h. exact (proj1 h). Qed.

Lemma full_acc15b P : full_of P = true -> acc_of acc15b P = true.
Proof. unfold full_of. intros h. apply andb_prop in h. exact (proj2 h). Qed.

(** The arm implies the acceptance. *)
Lemma acc15_of_15b P : acc_of acc15b P = true -> acc_of acc15 P = true.
Proof.
  destruct P as [[[[[[[d' tg] md2] ft] ft2] b] md']|]; [|discriminate].
  unfold acc_of, acc15b, acc15. intros h.
  exact (mvp_born_okb_gul15_of_gul15b _ _ _ _ _ _ _ _ h).
Qed.

(** The arm is the named predicate of NestedMvpBornFinal.v. *)
Definition final_of (P : option PT) : Prop :=
  match P with
  | Some (d', tg, md2, ft, ft2, b, md') =>
    @mvp_born_okb_final _ (orcu uo) ft ft2 _ true d' kn tg md2 (fun T => mvp_tab_levels_e d' md' md2 T) b = true
  | None => False
  end.

Lemma final_of_acc15b P : acc_of acc15b P = true -> final_of P.
Proof.
  destruct P as [[[[[[[d' tg] md2] ft] ft2] b] md']|]; [|discriminate].
  intros h. apply mvp_born_okb_final_of_gul15b. exact h.
Qed.

(** The check of a replaced step of the born fold, on prepared data. *)
Lemma kkb_born_okb_of (o0 : mvp_orc) (d' : global_declarations) (md' : mutual_inductive_body) :
  full_of (prep_at o0 d' md') = true ->
  mvp_kkb_born_okb o0 (orc := orcu uo) true typing_ftf (typing_ft2f o0) typing_Lff d' kn md' = true.
Proof.
  unfold full_of, prep_at, mvp_kkb_born_okb.
  destruct (mvp_born_pre_env d' kn md') as [md2|]; [|discriminate].
  intros h. apply andb_prop in h. destruct h as [hs ha]. apply andb_true_intro. split; [exact hs|].
  apply mvp_born_okb_final_of_gul15b. exact ha.
Qed.

(** ** The same boolean in three parts

    [full_of P] is the conjunction of [part_of 0 P], [part_of 1 P] and
    [part_of 2 P] ([full_of_parts]), so that the three parts can be
    evaluated in three files compiled in parallel
    ([TypingAcceptanceP0.v] .. [P2.v], [TypingAcceptancePar.v]).  Part 0:
    the two side conditions and the conjuncts of the acceptance other than
    the key check and the capture check; part 1: the key check
    [mvp_born_keyb_bgb]; part 2: the capture check [mvp_copy_capb_lb_l]. *)
From MetaRocq.SetModel Require Import NestedMvpBornChecks NestedMvpBornLevels NestedMvpBornUp NestedMvpBornNu NestedMvpBornLp NestedMvpBornL11.
Section Parts.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Variables (Σ : global_declarations) (tg : kername) (md2 md' : mutual_inductive_body) (b : mvp_bshared).

Definition part (i : nat) : bool :=
  let T := bsh_T b in
  let Lf := fun T => mvp_tab_levels_e Σ md' md2 T in
  let lic := mvp_lic_p (mvp_copy_cvy10 Σ) Σ in
  let lsc := mvp_lsc_p (mvp_copy_cvy10 Σ) Σ in
  match i with
  | 0 =>
    forallb is_assumption md2.(ind_params) && mvp_born_origs_itargetb Σ kn tg md2 &&
    mvp_bixk_closedb_n2 true Σ tg md2 T &&
    mvp_born_allb_n3u true Σ tg md2 (lookup_global Σ) mvp_poly_inst (mvp_copy_cvy10 Σ) (Some (Lf T)) b &&
    mvp_born_ctorsb_n3x2 true lic lsc Σ tg md2 b.(bsh_sh).(msh_keys) T &&
    mvp_born_consb_t Σ md2 b.(bsh_sh).(msh_keys) T &&
    mvp_copies_validb_bsh Σ kn tg md2 b &&
    mvp_origs_validb_bsh kn tg md2 b
  | 1 => mvp_born_keyb_bgb true Σ tg md2 lic lsc (mvp_xoko_x Σ) b
  | _ => mvp_copy_capb_lb_l true Σ kn tg md2 (acb15 Σ kn tg md2) (mvp_copy_dv10 Σ) lic lsc (mvp_xoko_x Σ) (Lf T) b
  end.

Lemma part_full : part 0 = true -> part 1 = true -> part 2 = true ->
  (forallb is_assumption md2.(ind_params) && mvp_born_origs_itargetb Σ kn tg md2) &&
  mvp_born_okb_gul15b true Σ kn tg md2 (acb15 Σ kn tg md2) (fun T => mvp_tab_levels_e Σ md' md2 T) b = true.
Proof.
  intros h0 h5 h7. unfold part in h0, h5, h7.
  apply andb_prop in h0. destruct h0 as [h0 h8].
  apply andb_prop in h0. destruct h0 as [h0 h6].
  apply andb_prop in h0. destruct h0 as [h0 h4].
  apply andb_prop in h0. destruct h0 as [h0 h3].
  apply andb_prop in h0. destruct h0 as [h0 h2].
  apply andb_prop in h0. destruct h0 as [hs h1].
  apply andb_true_intro. split; [exact hs|].
  unfold mvp_born_okb_gul15b, mvp_born_okb_gul15k, mvp_born_okb_gulb.
  rewrite h1, h2, h3, h4, h5, h6, h7, h8. reflexivity.
Qed.
End Parts.

Definition part_of (i : nat) (P : option PT) : bool :=
  match P with
  | Some (d', tg, md2, ft, ft2, b, md') => @part (orcu uo) ft ft2 d' tg md2 md' b i
  | None => false
  end.

Lemma full_of_parts P : part_of 0 P = true -> part_of 1 P = true -> part_of 2 P = true -> full_of P = true.
Proof.
  destruct P as [[[[[[[d' tg] md2] ft] ft2] b] md']|]; [|discriminate].
  exact (@part_full (orcu uo) ft ft2 d' tg md2 md' b).
Qed.

(** ** Run 127: the bundle of the added decidable checks of the born step

    [mvp_born_final_extrab] (NestedMvpBornFinalStepU.v) is what
    [nested_target_step_born_final_u] needs beyond the acceptance.
    [extra_of] reads it on the prepared born data (one oracle);
    [extra_u_of] states it at the step (no evaluation). *)
From MetaRocq.SetModel Require Import NestedMvpBornFinalStepU.

Definition extra_of (P : option PT) : bool :=
  match P with
  | Some (d', tg, md2, ft, ft2, b, md') => @mvp_born_final_extrab_at _ (orcu uo) ft ft2 _ true d' kn tg md2 b
  | None => false
  end.

Lemma extra_u_of (d' : global_declarations) (md' : mutual_inductive_body) :
  extra_of (prep_at (orcu uo) d' md') = true ->
  match mvp_born_pre_env d' kn md' with
  | Some md2 =>
    let tg := mvp_target_name d' kn in
    @mvp_born_final_extrab _ (orcu uo) (typing_ftf d' kn tg md2) (typing_ft2f (orcu uo) d' kn tg md2) _
      true d' kn tg md2 = true
  | None => False
  end.
Proof.
  unfold extra_of, prep_at.
  destruct (mvp_born_pre_env d' kn md') as [md2|]; [|discriminate].
  exact (fun h => h).
Qed.
