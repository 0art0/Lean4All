(* Distributed under the terms of the MIT license. *)
(** * Long test of the run 151 wrapper gate on [(convSpec0, md) :: rest0]: part C2

    NOT part of the default build ([make long-test-cs]).  The born certificate (r tables) on convSpec0 over [cs_rest0].
    Kernel-checked: [vm_cast_no_check] defers the whole check to [Qed].
    Run 154: computed through the shared form [born_arm_certb_s] (the copy tables
    [ftf]/[ft2f] and the shared block are computed once instead of once per key:
    about 3 h before, about 11 min after); [born_arm_certb_s_eq] rewrites it back. *)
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
Lemma lc_c : born_arm_certb (orc := orc169) (hxf := hf) (cf := config.prop_checker_flags) true born_ftf born_ft2r born_Lff born_tur cs_U Retroknowledge.empty cs_rest0 cs_kn cs_md = true.
Proof. rewrite born_arm_certb_s_eq. vm_cast_no_check (@eq_refl bool true). Qed.
End Part.
