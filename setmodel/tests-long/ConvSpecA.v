(* Distributed under the terms of the MIT license. *)
(** * Long test of the run 151 wrapper gate on [(convSpec0, md) :: rest0]: part A

    NOT part of the default build ([make long-test-cs]).  Old step on the 597 declarations (593 before run 153) of [cs_rest0] above [term].
    Kernel-checked: [vm_cast_no_check] defers the whole check to [Qed]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SafeChecker Require Import PCUICNativeTypingData.
From MetaRocq.SetModel Require Import SetTheory NestedMvpInfer NestedMvpTarget NestedMvpIContainer.
Import MetaRocq.SetModel.Nested.NestedMvpInfer.NestedMvpOrcTab.
From MetaRocq.SetModel Require Import ModelNestedBornFold.
Require Import TypingAcceptanceDefs TypingAcceptanceDefs3 ConvSpecDefs.
Local Open Scope bs_scope.

Module Part (Import Z : IZFU) (Import C : ChoiceOp Z) (F : FoldT Z C).
Import F F.FX F.FX.BX F.FX.BX.BF F.FX.BX.BF.KE F.FX.BX.BF.KE.KM F.FX.BX.BF.KE.KM.E F.FX.BX.BF.KE.KM.E.L.
#[local] Existing Instance orc169 | 0.
#[local] Existing Instance config.prop_checker_flags | 0.
Definition hf : mvp_hxf := mvp_hkcusxwnoplcitbdergyaf_on.
#[local] Existing Instance hf | 0.
Lemma la : mvp_env_okb_nbf_seg [] cs_U Retroknowledge.empty cs_tpos cs_rest0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
End Part.
