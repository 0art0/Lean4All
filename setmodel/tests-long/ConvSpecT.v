(* Distributed under the terms of the MIT license. *)
(** * Long test of the run 151 wrapper gate on [(convSpec0, md) :: rest0]: part T

    NOT part of the default build ([make long-test-cs]).  The born step (f tables) on [term] over [t_rest].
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
Lemma lt_s : born_scopeb cs_U Retroknowledge.empty t_rest t_kn t_md = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma lt_k : mvp_kkbx_born_okb (orc := orc169) (hxf := hf) (cf := config.prop_checker_flags) true true born_ftf born_ft2f born_Lff cs_U Retroknowledge.empty t_rest t_kn t_md = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma lt_c : born_arm_certb (orc := orc169) (hxf := hf) (cf := config.prop_checker_flags) true born_ftf born_ft2f born_Lff born_tu cs_U Retroknowledge.empty t_rest t_kn t_md = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
End Part.

Lemma lt_e : skipn cs_tpos cs_rest0 = (t_kn, InductiveDecl t_md) :: t_rest.
Proof. vm_compute. reflexivity. Qed.
