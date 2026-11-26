(* Distributed under the terms of the MIT license. *)
(** * Long test, parallel variant, part 3: the bundle of the added decidable checks of the born step

    Run 129: kernel check of [mvp_born_final_extrab3]
    (NestedMvpBornFinalStepU3.v: the run 128 bundle [mvp_born_final_extrab2]
    with [mvp_orig_orderb3], whose late check also uses the conversion
    oracle [mvp_cv_d11] of NestedMvpConvRup3.v) on [typing], with one oracle
    [orcu uo419] (the 419-pair table of [TypingAcceptanceDefs3.v]).
    Built by [make long-test-par] (in parallel with P0-P2) or alone by
    [make tests-long/TypingAcceptanceP3.vo]; cost in the run 129 block of
    [NESTED_MODEL_HANDOFF.md].  The separate premise
    [mvp_born_final_icontb] is NOT part of the bundle and is false on
    [typing] (2 keys, option A'). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SetModel Require Import NestedMvpInfer.
Require Import TypingAcceptanceDefs TypingAcceptanceDefs3.
#[local] Existing Instance config.prop_checker_flags.

Lemma typing_part3 : extra3_of (prep_at (orcu uo419) typing_d' typing_md') = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
