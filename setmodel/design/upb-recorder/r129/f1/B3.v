From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SetModel Require Import NestedMvpInfer NestedMvpCompile NestedMvpTarget NestedMvpIContainer
  NestedMvpBornNu NestedMvpBornChecksN3 NestedMvpBornLp NestedMvpBornL11 NestedMvpLateG NestedMvpCvLead
  NestedMvpBornLeadN2 NestedMvpFixN2 NestedMvpFixLeq NestedMvpBornN2Bridge NestedMvpBornCtorAsm
  NestedMvpBornOrigBx NestedMvpBornTyckAll NestedMvpBornBodiesFinal NestedMvpBornFinalStepU NestedMvpBornOrigCv NestedMvpBornFinalStepU3 NestedMvpShare NestedMvpBornBeta2 NestedMvpBornIxW NestedMvpBornLeadGx2 NestedMvpBornChecks NestedMvpBornFinal NestedMvpBornL12.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax
  NestedMutualTyping NestedMutualChecking NestedStagedTyping
  NestedMvpCompile NestedMvpCvLead NestedMvpTarget NestedMvpInfer NestedMvpIContainer NestedMvpILead
  NestedMvpCtorTyping NestedMvpShare NestedMvpBorn NestedMvpBornChecks NestedMvpBornIxW NestedMvpBornNu
  NestedMvpArgSOpenD15 NestedMvpBornBeta2 NestedMvpBornKey NestedMvpBornGxS NestedMvpBornL11 NestedMvpBornN15
  NestedMvpBornFinal NestedMvpBornArityN2 NestedMvpBornArityFinal NestedMvpBornArity NestedMvpBornLevels
  NestedMvpBodyCheck NestedMvpBornCtorN2 NestedMvpBornFinalStep
  NestedMvpCapT NestedMvpBornOrigBx NestedMvpBornValidN2 NestedMvpBornCtorAsm NestedMvpBornBodyFinal
  NestedMvpBornTyckAll NestedMvpBornFieldCkC NestedMvpUeMono NestedMvpBornCtorN15
  NestedMvpBornLp NestedMvpEnvLevels NestedMvpFixLeq NestedMvpFixN2 NestedMvpBornLeadN2 NestedMvpBornLeadGx2 NestedMvpBornLx
  NestedMvpBornN2Bridge NestedMvpBornOld NestedMvpBornTyping NestedMvpBornChecksN3 NestedMvpLateG NestedMvpBornCtor.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.SetModel Require Import NestedMvpConv NestedMvpBornStripC NestedMvpFixLeq2 NestedMvpBornBodiesFinalU2 NestedMvpBornFinalStepU NestedMvpBornFinalStepU2 NestedMvpBornOrigBx NestedMvpBornTyckAll NestedMvpEnvLevels NestedMvpBornBodiesFinal.
Require Import TypingAcceptanceDefs Cert417.
#[local] Existing Instance config.prop_checker_flags.
Definition EX : list (sort * sort) := [
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.643", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "Stdlib.Lists.List.400", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.643", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "Stdlib.Lists.List.400", 0)])
].
Definition uo5 s s' := if uo4 s s' then true else mem2 EX s s'.

Section D.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Variables (D : global_declarations) (kn0 target : kername) (md : mutual_inductive_body) (b : mvp_bshared).
Let sb := true.
Definition b2all : list bool :=
  [mvp_source_okb md; mvp_block_okb md; mvp_indexed_capb D kn0 target md;
   mvp_orig_orderb3 D kn0 target md; mvp_copy_sorts_okb D kn0 target md;
   mvp_caps_closedb D kn0 target md; mvp_caps_okb D kn0 target md; mvp_deps_gokb true D kn0 target md;
   mvp_born_oldkeyb D kn0 target md b.(bsh_T); mvp_born_cps0b md b.(bsh_cps);
   mvp_born_keys_chkb2 sb D target md b;
   mvp_born_tyck_allb sb D target md (mvp_tab_levels_e D md md b.(bsh_T)) b;
   mvp_born_keys_icontb D b].
End D.

Definition b2_of (P : option PT) :=
  match P with
  | Some (d', tg, md2, ft, ft2, b, md') => Some (@b2all (orcu uo5) ft ft2 d' kn tg md2 b)
  | None => None
  end.

Time Eval vm_compute in b2_of (prep_at (orcu uo5) typing_d' typing_md').
