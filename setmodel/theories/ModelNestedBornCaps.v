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
From MetaRocq.SetModel Require Import ModelNestedBornOrc.

(** * Run 143: the capture counts of the born target block

    [born_caps_fn] reads the capture count of a copy body off the key table
    (the born analogue of [mvp_caps_fn]); at that function the decidable
    check [born_kcapsb] of [ModelNestedBornOrc.v] holds for every table.

    Additive.  No axiom, no admitted statement. *)
Set Default Goal Selector "!".
Module ModelNestedBornCaps (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornOrc.ModelNestedBornOrc Z C.
Import FX FX.BX FX.BX.BF FX.BX.BF.KE FX.BX.BF.KE.KM FX.BX.BF.KE.KM.E.

Definition born_caps_fn {hxf : NestedMvpIContainer.mvp_hxf} (rest : global_declarations) (md : mutual_inductive_body)
  (gs : nat) (T : mvp_btab) (j : nat) : nat :=
  if j <? #|md.(ind_bodies)| then gs
  else mvp_caps_in (mvp_width rest) (fun k => #|mvp_bcaps T k|) (mvp_bkeys T) (j - #|md.(ind_bodies)|).

Lemma born_caps_fn_original {hxf : NestedMvpIContainer.mvp_hxf} rest md gs T j :
  j < #|md.(ind_bodies)| -> born_caps_fn rest md gs T j = gs.
Proof. intros h. by rewrite /born_caps_fn (proj2 (Nat.ltb_lt _ _) h). Qed.

Lemma born_caps_fn_copies {hxf : NestedMvpIContainer.mvp_hxf} rest md gs T :
  forallb (fun k => match mvp_container rest k with
    | Some cmd => forallb (fun j => born_caps_fn rest md gs T j =? #|mvp_bcaps T k|) (BornDen.mvp_bcopy_idx rest md T k cmd)
    | None => true end) (mvp_bkeys T) = true.
Proof.
  apply forallb_forall => k hk. destruct (mvp_container rest k) as [cmd|] eqn:hc; [|reflexivity].
  apply forallb_forall => j. rewrite /BornDen.mvp_bcopy_idx in_map_iff => -[b [<- /in_seq hb]].
  apply Nat.eqb_eq. rewrite /born_caps_fn.
  have -> : (#|md.(ind_bodies)| + (mvp_base_in rest (mvp_bkeys T) k + b) <? #|md.(ind_bodies)|) = false by apply Nat.ltb_ge; lia.
  replace (_ + _ - _) with (mvp_base_in rest (mvp_bkeys T) k + b) by lia.
  apply mvp_caps_in_base; [exact hk|]. rewrite /mvp_width hc. lia.
Qed.

(** [born_kcapsb] ([hk_caps] of [born_kbx_tau_orc]) at [born_caps_fn]. *)
Lemma born_kcapsb_fn {hxf : NestedMvpIContainer.mvp_hxf} rest X gs T :
  born_kcapsb rest X (born_caps_fn rest (mvp_np_md X) gs T) T = true.
Proof. exact (born_caps_fn_copies rest (mvp_np_md X) gs T). Qed.
End ModelNestedBornCaps.
