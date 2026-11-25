(* Distributed under the terms of the MIT license. *)
(** * Run 122 (D121-4): the born acceptance [mvp_born_okb_gul15] holds on
    [PCUICTyping.typing]

    DRAFT, ARCHIVED, NEVER COMPILED TO THE END: one attempt was stopped after
    37 minutes (3.1 GB) at the end of run 122.  Its statement is the one the
    probe P26 verified through a different term (P26.out, [gul15b = true]).
    Intended as a long test outside the default build (never in
    _RocqProject.in nor in ModelNestedEnvTests.v).  Compile by hand from
    setmodel/, after [make]:

      rocq c $(grep -v '^#' metarocq-config) -R theories MetaRocq.SetModel \
        design/upb-recorder/r122/acc/TypingAcceptance.v -o /tmp/TypingAcceptance.vo

    What is checked.  On the elaborated environment of the real [typing]
    block ([el_kn], [el_rest_b], [typing_block]), after the KK mutualisation
    of its containers and with the born table of mode kb, the last arm
    [mvp_born_okb_gul15b] of the acceptance [mvp_born_okb_gul15]
    (NestedMvpBornL15.v) evaluates to [true]; [mvp_born_okb_gul15] follows by
    [mvp_born_okb_gul15_of_gul15b].  Only the last arm is evaluated: the lazy
    tower [gul15 = if gul14 then true else ...] would first evaluate every
    older, failing arm in full (the probe P26 of run 122 did that: 14250 s).

    Universe oracle.  The born table is built under the all-true oracle
    ([orc_f]); the checks run under the oracle [orcu uo], where [uo] accepts
    exactly the 384 pairs of sorts of the list [NEW] (and equal sorts).  The
    pairs are the table certified in Rocq in runs 117-122
    (design/upb-recorder/r122/cert/cert.txt); this file does NOT re-certify
    them, it takes them as the oracle of the test.  The definitions
    [acc_prep], [orcu], [acb15], [idx] are those of the probes of runs
    117-122 (design/upb-recorder/, head3.v and body3.v).

    The result is a boolean; the elaborated environment is never printed nor
    normalised on its own. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SafeChecker Require Import PCUICNativeTypingData.
From MetaRocq.PCUIC Require PCUICCumulativitySpec.
From MetaRocq.SetModel Require Import SetTheory NestedMvpElab NestedMvpElabTests NestedMvpInfer NestedMvpTarget NestedMvpMutualize NestedMvpMutualizeK NestedMvpMutualizeKK NestedMvpMutualizeKLast NestedMvpIContainer NestedMvpCompile SupportedNestedSpec NestedMutualSyntax NestedMutualDeclarations ModelNestedGenv ModelNestedEnv NestedMvpMutualizeKKEnv NestedMvpBornChecks NestedMvpBorn NestedMvpZeta NestedMvpShare NestedMvpShareChecks NestedMvpBornIx NestedMvpBornIxK NestedMvpBornIxC NestedMvpBornIxW NestedMvpConvD NestedMvpConv NestedMvpNorm NestedMvpNormPass NestedMvpZeta NestedMvpNormGen NestedMvpBornChecks NestedMvpBornStrip NestedMvpBornStripC NestedMvpNormGenCopy NestedMvpNormGenWl NestedMvpBornFix NestedMvpBetaChain NestedMvpNorm2 NestedMvpBornBeta2 NestedMvpNormGen2 NestedMvpBornNu NestedMvpNormGen3 NestedMvpCvLead NestedMvpBornChecksN3 NestedMvpBornLevels NestedMvpBornIxAll NestedMvpArgUp NestedMvpBornSortEq NestedMvpBornLevelsSrc NestedMvpBornUp.
From MetaRocq.SetModel Require Import NestedMvpArgSOpenZ10 NestedMvpArgSOpenZ11 NestedMvpOrcTab.
From Stdlib Require Import ssrbool.
Local Open Scope bs_scope.
#[local] Existing Instance config.prop_checker_flags.
#[local] Instance r83_hxf : mvp_hxf := @mvp_hkcusxwnoplcitbdergyaf_on config.prop_checker_flags.
#[local] Instance r83_ft : mvp_ftab := mvp_ft_nil.
Definition orc_all : mvp_orc := {| mvp_upb := fun _ _ => true; mvp_tbl := []; mvp_extb := true; NestedMvpInfer.mvp_fasb := false |}.
Definition orc_f : mvp_orc := mvp_orc_fas orc_all.
Definition kn := el_kn.
Definition rest := el_rest_b.
Definition md := mvp_elab_block (lookup_global el_rest_b) el_kn typing_block.
Definition cs := mvp_k_conts ((kn, InductiveDecl md) :: rest).
Definition idx {A} (l : list A) := combine (seq 0 #|l|) l.
From MetaRocq.SetModel Require Import NestedMvpArgUp NestedMvpArgSOpen NestedMvpInferZ NestedMvpArgSOpenZ NestedMvpBornN5.
From MetaRocq.SetModel Require Import NestedMvpConvZ NestedMvpArgSOpenZ7 NestedMvpRechain NestedMvpRechainD.
From MetaRocq.SetModel Require Import NestedMvpInferS NestedMvpArgSOpenZ8.
From MetaRocq.SetModel Require Import NestedMvpConvZT NestedMvpArgSOpenZ9 NestedMvpConvTmpl NestedMvpArgSOpenZ10.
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
From MetaRocq.SetModel Require Import NestedMvpEnvLevels NestedMvpCopyArity NestedMvpSrcArity NestedMvpArgSOpenZ12 NestedMvpBornN12.
Definition orcu (u : sort -> sort -> bool) : mvp_orc :=
  mvp_orc_fas {| mvp_upb := u; mvp_tbl := []; mvp_extb := true; NestedMvpInfer.mvp_fasb := false |}.
From MetaRocq.SetModel Require Import NestedMvpNormGen4 NestedMvpConvCert NestedMvpArgSOpenZ13.
Definition acb13 {orc : mvp_orc} {ft : mvp_ftab} (Σ : global_declarations) (kn tg : kername) (md : mutual_inductive_body)
  (ue : option LevelSet.t) (mt : mutual_inductive_body) (caps : list nested_binder) (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  mvp_args_capb_n13 ue Σ kn tg md mt caps k cmd.
From MetaRocq.SetModel Require Import NestedMvpConvRup NestedMvpArgSOpenZ14 NestedMvpBornN14 NestedMvpArgSOpenD15 NestedMvpBornN15.
Definition acb15 {orc : mvp_orc} {ft : mvp_ftab} (Σ : global_declarations) (kn tg : kername) (md : mutual_inductive_body)
  (ue : option LevelSet.t) (mt : mutual_inductive_body) (caps : list nested_binder) (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  mvp_args_capb_n15 ue Σ kn tg md mt caps k cmd.
Definition NEW : list (sort * sort) := [
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.530", 0)]);
  (mk [(Level.level "MetaRocq.Common.EnvironmentTyping.530", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.530", 1)]);
  (mk [(Level.level "MetaRocq.Common.EnvironmentTyping.530", 1)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)]);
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
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)], mk [(Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 1)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 1)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.83", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.83", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 1)], mk [(Level.level "MetaRocq.Utils.All_Forall.83", 1)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.83", 1)], mk [(Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 1)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1231", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1231", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1231", 1)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1231", 1)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1257", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1257", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1257", 1)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1257", 1)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)]);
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
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.EnvironmentTyping.1931", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1227", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.EnvironmentTyping.1931", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1227", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.EnvironmentTyping.1931", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1227", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.EnvironmentTyping.1931", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1227", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.84", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.EnvironmentTyping.1931", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1227", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.84", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.EnvironmentTyping.1931", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1227", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.EnvironmentTyping.1931", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1227", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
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
  (mk [(Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.532", 0); (Level.level "MetaRocq.Common.BasicAst.533", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1249", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.1246", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1249", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)], mk [(Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.530", 1)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.530", 1)], mk [(Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)]);
  (mk [(Level.level "MetaRocq.Common.EnvironmentTyping.505", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.1246", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1257", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1257", 1)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1257", 1)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)], mk [(Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1257", 1)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1257", 1)], mk [(Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1257", 1)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1257", 1)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.126", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.137", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1249", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1257", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.920", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.911", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1231", 1)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1231", 1)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)], mk [(Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1231", 1)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1231", 1)], mk [(Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1231", 1)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1231", 1)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1231", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.1931", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1231", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1249", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1257", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1249", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1257", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.level "MetaRocq.Common.EnvironmentTyping.505", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.478", 0)]);
  (mk [(Level.level "MetaRocq.Common.EnvironmentTyping.513", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.505", 0)]);
  (mk [(Level.level "MetaRocq.Common.EnvironmentTyping.530", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.513", 0)]);
  (mk [(Level.level "MetaRocq.Common.EnvironmentTyping.505", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.470", 0)]);
  (mk [(Level.lzero, 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.513", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.505", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.806", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.83", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.806", 0)]);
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
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.1931", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)], mk [(Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 1)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 1)], mk [(Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 1)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 1)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 1)], mk [(Level.level "MetaRocq.Utils.All_Forall.82", 0); (Level.level "MetaRocq.Utils.All_Forall.83", 1)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.82", 0); (Level.level "MetaRocq.Utils.All_Forall.83", 1)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 1)]);
  (mk [(Level.lzero, 0); (Level.lzero, 1); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.616", 1); (Level.level "MetaRocq.Utils.All_Forall.222", 1); (Level.level "MetaRocq.Utils.All_Forall.223", 1); (Level.level "MetaRocq.Utils.All_Forall.224", 1)], mk [(Level.level "MetaRocq.Utils.All_Forall.535", 0); (Level.level "MetaRocq.Utils.All_Forall.536", 0); (Level.level "MetaRocq.Utils.All_Forall.537", 1)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.535", 0); (Level.level "MetaRocq.Utils.All_Forall.536", 0); (Level.level "MetaRocq.Utils.All_Forall.537", 1)], mk [(Level.lzero, 0); (Level.lzero, 1); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.616", 1); (Level.level "MetaRocq.Utils.All_Forall.222", 1); (Level.level "MetaRocq.Utils.All_Forall.223", 1); (Level.level "MetaRocq.Utils.All_Forall.224", 1)]);
  (mk [(Level.lzero, 0); (Level.lzero, 1); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.616", 1); (Level.level "MetaRocq.Utils.All_Forall.222", 1); (Level.level "MetaRocq.Utils.All_Forall.223", 1); (Level.level "MetaRocq.Utils.All_Forall.224", 1)], mk [(Level.level "MetaRocq.Utils.All_Forall.534", 0); (Level.level "MetaRocq.Utils.All_Forall.535", 0); (Level.level "MetaRocq.Utils.All_Forall.536", 0); (Level.level "MetaRocq.Utils.All_Forall.537", 1)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.534", 0); (Level.level "MetaRocq.Utils.All_Forall.535", 0); (Level.level "MetaRocq.Utils.All_Forall.536", 0); (Level.level "MetaRocq.Utils.All_Forall.537", 1)], mk [(Level.lzero, 0); (Level.lzero, 1); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.616", 1); (Level.level "MetaRocq.Utils.All_Forall.222", 1); (Level.level "MetaRocq.Utils.All_Forall.223", 1); (Level.level "MetaRocq.Utils.All_Forall.224", 1)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICAst.136", 0)], mk [(Level.level "MetaRocq.Common.BasicAst.821", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.82", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.554", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.554", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.82", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.1246", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1227", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.Common.Universes.3008", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "MetaRocq.Common.Universes.3008", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICTyping.244", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICTyping.227", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.126", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.137", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1227", 0)]);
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
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)])
].
Definition uo (s s' : sort) : bool := (s == s') || existsb (fun p => (p.1 == s) && (p.2 == s')) NEW.
From MetaRocq.SetModel Require Import NestedMvpBornKb NestedMvpConvRup2.
From MetaRocq.SetModel Require Import NestedMvpXOracle NestedMvpBetaX NestedMvpXOracleS NestedMvpBornFields NestedMvpBornLeadGx2 NestedMvpBornL12 NestedMvpBornL15.

(** The born table of [typing] in mode kb (the translated environment in the
    KK layout, the pre-normalised block, the two field tables and the shared
    born data), computed once. *)
Definition PT := (global_declarations * kername * mutual_inductive_body * mvp_ftab * mvp_ftab2 * mvp_bshared * mutual_inductive_body)%type.

Definition acc_prep {orc : mvp_orc} (kb : bool) (_ : unit) :=
  let mk := mvp_mutualize_kk cs rest in
  let d' := mk.1 in
  let md' := mvp_kk_ren mk.2 kn md in
  let tg := mvp_target_name d' kn in
  match mvp_born_pre_env d' kn md' with
  | Some md2 =>
    let ks := mvp_env_consts d' in
    let ft := mvp_ngen_copy_ft_wln_ks_k kb true mvp_wl_default ks d' kn tg md2 in
    let ft2 := mvp_ngen_copy_ft2nfr4_ks_k (ft := ft) kb 8 true mvp_wl_default ks d' kn tg md2 in
    let b := mvp_bshare_bixk_n3 (ft := ft) (ft2 := ft2) true d' kn tg md2 in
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

(** The arm implies the acceptance, without evaluating anything. *)
Lemma acc15_of_15b P : acc_of acc15b P = true -> acc_of acc15 P = true.
Proof.
  destruct P as [[[[[[[d' tg] md2] ft] ft2] b] md']|]; [|discriminate].
  unfold acc_of, acc15b, acc15. intros h.
  exact (mvp_born_okb_gul15_of_gul15b _ _ _ _ _ _ _ _ h).
Qed.

(** The table is built under the all-true oracle [orc_f] (it is data: every
    check is run under the certified table). *)
Definition typing_acc15b : bool := acc_of acc15b (@acc_prep orc_f true tt).
Definition typing_acc15 : bool := acc_of acc15 (@acc_prep orc_f true tt).
Lemma typing_acc15b_true : typing_acc15b = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Theorem typing_acc15_true : typing_acc15 = true.
Proof. exact (acc15_of_15b _ typing_acc15b_true). Qed.
