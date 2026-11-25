(* Distributed under the terms of the MIT license. *)
(** * Long test, parallel variant: the final born acceptance on
    [PCUICTyping.typing] with one oracle, from three parts

    NOT part of the default build.  [make -j3 long-test-par] (in
    [setmodel/]) compiles [TypingAcceptanceP0.v], [P1.v], [P2.v] in
    parallel and then this file.  Each part repeats the preparation (the
    translated environment and the born table), so the wall time is the
    preparation plus the slowest part, and the CPU time is three
    preparations plus the checks; cost in the run 123 block of
    [NESTED_MODEL_HANDOFF.md].

    The statements are those of [TypingAcceptanceOne.v] (which evaluates
    the same boolean in one piece); nothing is evaluated here. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SetModel Require Import NestedMvpInfer NestedMvpBornFinal NestedMvpBornFinalStep ModelNestedKKBornFold.
Require Import TypingAcceptanceDefs TypingAcceptanceP0 TypingAcceptanceP1 TypingAcceptanceP2.
#[local] Existing Instance config.prop_checker_flags.

Theorem typing_full_true_par : full_of (prep_at (orcu uo) typing_d' typing_md') = true.
Proof.
  exact (full_of_parts (prep_at (orcu uo) typing_d' typing_md') typing_part0 typing_part1 typing_part2).
Qed.

Theorem typing_final_acceptance_par : final_of (prep_at (orcu uo) typing_d' typing_md').
Proof.
  exact (final_of_acc15b (prep_at (orcu uo) typing_d' typing_md')
           (full_acc15b (prep_at (orcu uo) typing_d' typing_md') typing_full_true_par)).
Qed.

Theorem typing_kkb_born_okb_par :
  mvp_kkb_born_okb (orcu uo) (orc := orcu uo) true typing_ftf (typing_ft2f (orcu uo)) typing_Lff
    typing_d' kn typing_md' = true.
Proof. exact (kkb_born_okb_of (orcu uo) typing_d' typing_md' typing_full_true_par). Qed.
