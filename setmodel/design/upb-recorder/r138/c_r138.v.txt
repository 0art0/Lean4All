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
Definition mk (l : list (Level.t * nat)) : sort :=
  sType (match l with
  | e :: r => fold_left (fun u e => Universe.sup u (Universe.make e)) r (Universe.make e)
  | [] => Universe.of_level Level.lzero end).
Definition phi := global_constraints typing_environment.
Definition hit (W : LevelSet.t) (u : Universe.t) := negb (LevelSet.is_empty (LevelSet.inter (Universe.levels u) W)).
Definition stepc (cs : list UnivConstraint.t) (W : LevelSet.t) :=
  fold_left (fun W c => let lv := LevelSet.union (Universe.levels c.1.1) (Universe.levels c.2) in
    match c.1.2 with
    | UnivConstraintType.ConstraintType.Eq => if hit W c.1.1 || hit W c.2 then LevelSet.union lv W else W
    | _ => if hit W c.2 then LevelSet.union lv W else W end) cs W.
Fixpoint clos n cs W := match n with 0 => W | S n => let W' := stepc cs W in if LevelSet.cardinal W' =? LevelSet.cardinal W then W else clos n cs W' end.
Definition wof (cs : list UnivConstraint.t) (p : Sort.t * Sort.t) := let lv s := match s with sType u => Universe.levels u | _ => LevelSet.empty end in
  clos 300 cs (LevelSet.union (lv p.1) (lv p.2)).
Definition prs : list (sort * sort) := [
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "Stdlib.Lists.List.400", 0)]);
  (mk [(Level.lzero, 0); (Level.level "Stdlib.Lists.List.970", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "Stdlib.Lists.List.970", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "Stdlib.Lists.List.970", 0)]);
  (mk [(Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.level "MetaRocq.Common.Universes.2303", 0)]);
  (mk [(Level.level "MetaRocq.Common.Universes.2303", 0)], mk [(Level.level "MetaRocq.Common.Universes.2081", 0)])
].
Time Definition cres := Eval vm_compute in let cs := UnivConstraintSet.elements phi in map (fun p => mvp_tab_certw phi [(p, wof cs p)]) prs.
Print cres.
