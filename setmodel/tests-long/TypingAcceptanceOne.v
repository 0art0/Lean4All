(* Distributed under the terms of the MIT license. *)
(** * Long test (run 123): the final born acceptance on [PCUICTyping.typing]
    with ONE oracle.

    NOT part of the default build.  It requires the compiled
    [TypingAcceptanceDefs.vo] of this directory; [make long-test] (in
    [setmodel/]) compiles it.  Cost: see the run 123 block of
    [NESTED_MODEL_HANDOFF.md].

    ** What is checked

    [TypingAcceptance.v] builds the born table and the born block of
    [typing] under the all-true oracle [orc_f] and runs the checks under the
    certified table [orcu uo] (as every probe up to run 122 did).  Under
    [orc_f] the sort test of the copies ([mvp_cap_sorts_okb_u],
    NestedMvpBornIxW.v) is trivially true, so the copies carry the unlifted
    sort without any certified comparison, and the acceptance does not ask
    for one.

    Here the SAME oracle [orcu uo] is used to build the table and the block
    and to run the checks: a copy carries the unlifted sort exactly when
    the certified table says that its capture sorts are below the sort of
    its body.  This is the instance [orc0 := orc] of the theorems of
    NestedMvpBornFinalStep.v, ModelNestedKKBornFinal.v and
    ModelNestedKKBornFold.v, and the one a body-level typing theorem (link
    L2) can be stated at.  The untrusted recorder says that with the 397
    pairs the block built under [orcu uo] is the block built under [orc_f]
    (and that with the 384 pairs of run 121 it is not, and is refused).

    Same writing rule as in [TypingAcceptance.v]: one evaluation, every
    other statement is a syntactic application. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SetModel Require Import NestedMvpInfer NestedMvpBornFinal NestedMvpBornFinalStep ModelNestedKKBornFold.
Require Import TypingAcceptanceDefs.
#[local] Existing Instance config.prop_checker_flags.

(** ** The evaluation: the table is built and checked under [orcu uo]. *)
Lemma typing_full_true_one : full_of (prep_at (orcu uo) typing_d' typing_md') = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.

(** ** Its consequences (syntactic applications, no evaluation) *)
Theorem typing_final_acceptance_one : final_of (prep_at (orcu uo) typing_d' typing_md').
Proof.
  exact (final_of_acc15b (prep_at (orcu uo) typing_d' typing_md')
           (full_acc15b (prep_at (orcu uo) typing_d' typing_md') typing_full_true_one)).
Qed.

Theorem typing_kkb_born_okb_one :
  mvp_kkb_born_okb (orcu uo) (orc := orcu uo) true typing_ftf (typing_ft2f (orcu uo)) typing_Lff
    typing_d' kn typing_md' = true.
Proof. exact (kkb_born_okb_of (orcu uo) typing_d' typing_md' typing_full_true_one). Qed.
