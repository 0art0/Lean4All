(* Distributed under the terms of the MIT license. *)
(** * Long test of the run 151 wrapper gate on [(convSpec0, md) :: rest0]: part C3

    NOT part of the default build ([make long-test-cs]).  The scope check on convSpec0 (the run 150 pair check was dropped in run 158).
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
Lemma lc_s : born_scopeb cs_U Retroknowledge.empty cs_rest0 cs_kn cs_md = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
End Part.

(* Run 158: [P150_certb] (the two run 150 pairs) no longer holds after the upstream rebase of
   11-30 renumbered the universe levels; the table is now [P158] (ConvSpecDefs.v), certified by
   the vm chunk probes of design/upb-recorder/r158/cert/. *)
