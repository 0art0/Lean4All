(* Distributed under the terms of the MIT license. *)
(** * Long test of the run 151 wrapper gate on [(convSpec0, md) :: rest0]

    NOT part of the default build ([make long-test-cs], parts in parallel).
    The wrapper gate [mvp_env_okb_nb] of [ModelNestedBornFold] accepts the
    environment [cs_Σ] ending in convSpec0, [(cs_kn, cs_md) :: cs_rest0]
    ([ConvSpecDefs.v]), with the certified oracle [orc169] (run 169; [orc161] before the upstream rebase of 12-02, [orc158] before the upstream rebase of 12-01, [orc421] before that of 11-30): through the born
    fold, with TWO born blocks (convSpec0 at the top with the r tables, [term]
    inside [cs_rest0] with the f tables) and the old step on every other block.
    Kernel-checked parts: [ConvSpecA] (old step above [term]), [ConvSpecB] (the
    fold below [term]), [ConvSpecT] ([term]), [ConvSpecC1/C2/C3] (convSpec0).
    [cs_consistency]: the consistency of [cs_Σ] from [checked_consistency_gen_nb],
    given the soundness of [orc169] on its constraints and the side conditions
    of the theorem (well-formedness, axiom freeness). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICPositivityDefault.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard.
From MetaRocq.SetModel Require Import ConsistencySpec.
From MetaRocq.SafeChecker Require Import PCUICNativeTypingData.
From MetaRocq.SetModel Require Import SetTheory NestedMvpInfer NestedMvpTarget NestedMvpIContainer.
Import MetaRocq.SetModel.Nested.NestedMvpInfer.NestedMvpOrcTab.
From MetaRocq.SetModel Require Import ModelNestedBornFold.
Require Import TypingAcceptanceDefs TypingAcceptanceDefs3 ConvSpecDefs.
Require ConvSpecA ConvSpecB ConvSpecT ConvSpecC1 ConvSpecC2 ConvSpecC3.
Local Open Scope bs_scope.

Module Test (Import Z : IZFU) (Import C : ChoiceOp Z).
Module F := ModelNestedBornFold.ModelNestedBornFold Z C.
Module A := ConvSpecA.Part Z C F.
Module B := ConvSpecB.Part Z C F.
Module T := ConvSpecT.Part Z C F.
Module C1 := ConvSpecC1.Part Z C F.
Module C2 := ConvSpecC2.Part Z C F.
Module C3 := ConvSpecC3.Part Z C F.
Import F F.FX F.FX.BX F.FX.BX.BF F.FX.BX.BF.KE F.FX.BX.BF.KE.KM F.FX.BX.BF.KE.KM.E F.FX.BX.BF.KE.KM.E.L.
#[local] Existing Instance orc169 | 0.
#[local] Existing Instance config.prop_checker_flags | 0.

Lemma cs_rest0_ok : mvp_env_okb_nbf_d [] cs_U Retroknowledge.empty cs_rest0 = true.
Proof.
  apply (mvp_env_okb_nbf_d_seg [] cs_U Retroknowledge.empty cs_tpos cs_rest0 A.la).
  rewrite ConvSpecT.lt_e.
  apply (mvp_env_okb_nbf_d_born [] cs_U Retroknowledge.empty t_kn t_md t_rest); [|exact B.lb].
  exact (born_fold_stepb_of_f cs_U Retroknowledge.empty t_rest t_kn t_md T.lt_s
    (born_step_b_of _ _ _ _ _ _ _ _ _ _ _ T.lt_k T.lt_c)).
Qed.

Theorem cs_accept : mvp_env_okb_nb [] cs_Σ = true.
Proof.
  apply mvp_env_okb_nb_of_f.
  exact (mvp_env_okb_nbf_d_born [] cs_U Retroknowledge.empty cs_kn cs_md cs_rest0
    (born_fold_stepb_of_r cs_U Retroknowledge.empty cs_rest0 cs_kn cs_md C3.lc_s
      (born_step_b_of _ _ _ _ _ _ _ _ _ _ _ C1.lc_k C2.lc_c)) cs_rest0_ok).
Qed.

Corollary cs_consistency φ na s t {hup : mvp_up_sound (global_constraints cs_Σ)} :
  @wf_ext (@pcuic_positivity_criterion config.prop_checker_flags structural_guard_checker) config.prop_checker_flags
    structural_guard_checker (cs_Σ, φ) ->
  axiom_free cs_Σ ->
  Sort.is_propositional s = true ->
  @typing config.prop_checker_flags structural_guard_checker (cs_Σ, φ) [] t (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False.
Proof.
  intros hwf haf hs ht.
  exact (checked_consistency_gen_nb [] (cs_Σ, φ) na s t (hup := hup) eq_refl hwf haf cs_accept hs ht).
Qed.
End Test.
