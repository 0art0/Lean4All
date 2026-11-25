(* Distributed under the terms of the MIT license. *)
(** * Long test (runs 122-123, D121-4, D122-4): the born acceptance
    [mvp_born_okb_gul15] holds on [PCUICTyping.typing]

    NOT part of the default build: this file is outside _RocqProject.in and
    must never be added to it nor to ModelNestedEnvTests.v.  Its evaluation
    takes hours (wall time and peak memory of the last complete run are in
    NESTED_MODEL_HANDOFF.md, run 123 block).  Compile from setmodel/, after
    [make]:

      make long-test          (see Makefile; output in tests-long/)

    which compiles [TypingAcceptanceDefs.v] (the definitions, seconds),
    this file and [TypingAcceptanceOne.v] (the same with one oracle), or
    by hand, for each file F in that order:

      rocq c $(grep -v '^#' metarocq-config) -R theories MetaRocq.SetModel \
        -Q tests-long "" tests-long/F.v

    [make -j3 long-test-par] checks the one-oracle statement in three
    parts compiled in parallel ([TypingAcceptanceP0.v] .. [P2.v], then
    [TypingAcceptancePar.v]): less wall time, more CPU time.

    What is checked.  On the elaborated environment of the real [typing]
    block ([el_kn], [el_rest_b], [typing_block]), after the KK mutualisation
    of its containers ([typing_d'], [typing_md']) and with the born table of
    mode kb ([prep_at]), ONE boolean is evaluated ([typing_full_true],
    closed by a kernel-checked [vm_compute] equality at [Qed]): the
    conjunction [full_of] of
    - the parameters of the pre-environment block are assumptions,
    - [mvp_born_origs_itargetb] (NestedMvpBornFinalStep.v),
    - the accepting arm [mvp_born_okb_gul15b] of the acceptance
      [mvp_born_okb_gul15] (NestedMvpBornL15.v).
    Everything else is derived without evaluation:
    - [typing_acc15b_true], [typing_acc15_true]: the arm and the acceptance
      ([mvp_born_okb_gul15_of_gul15b]);
    - [typing_final_acceptance]: the named predicate [mvp_born_okb_final]
      (NestedMvpBornFinal.v), which is the arm by conversion;
    - [typing_kkb_born_okb]: the check [mvp_kkb_born_okb] of a replaced
      step of the born fold (ModelNestedKKBornFold.v), i.e. every DECIDABLE
      hypothesis of the born step on [typing].
    Only the accepting arm is evaluated: the lazy tower
    [gul15 = if gul14 then true else ...] would first evaluate every older,
    failing arm in full (the probe P26 of run 122 did that: 14250 s).

    What this does NOT give: the body check of the emitted block
    ([mvp_born_final_bodies], link L2) and the model of the source block
    over its target (link L6) are not decidable hypotheses; they are the
    two fields of the certificate [mvp_kkb_cert] and are open.

    Universe oracle.  The born table is built under the all-true oracle
    ([orc_f]); the checks run under the oracle [orcu uo], where [uo] accepts
    exactly the 397 pairs of sorts of the list [NEW] (and equal sorts).  The
    pairs are the table certified in Rocq in runs 117-122 (decision D122-3:
    design/upb-recorder/r122/cert/cert397.txt, archived as the adopted table
    in design/upb-recorder/r123/cert/cert397.txt); this file does NOT
    re-certify them, it takes them as the oracle of the test.  The
    definitions [prep_at] (the [acc_prep] of the probes, as a function of
    the translated environment), [orcu], [acb15], [idx] are those of the
    probes of runs 117-122 (design/upb-recorder/, head3.v and body3.v);
    they are in [TypingAcceptanceDefs.v].  With two oracles the capture
    sorts of the copies are not compared by any check: see
    [TypingAcceptanceOne.v].

    Writing rule for the files of this directory.  The closed terms [typing_d'],
    [typing_md'] and [prep_at ... typing_d' typing_md'] must never be
    unfolded by the unifier or by the kernel outside the one [vm_compute]:
    every statement about them is written so that the conversions needed
    at [Qed] are syntactic (the lemmas are generic in the prepared data and
    are applied with explicit arguments).  A statement through an
    intermediate constant (as [typing_acc15b := acc_of ...]) makes the
    kernel evaluate the preparation with its lazy machine and never ends.

    The result is a boolean; the elaborated environment is never printed nor
    normalised on its own. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SetModel Require Import NestedMvpInfer NestedMvpBornL15 NestedMvpBornFinal NestedMvpBornFinalStep ModelNestedKKBornFold.
Require Import TypingAcceptanceDefs.
#[local] Existing Instance config.prop_checker_flags.

(** ** The evaluation

    The table is built under the all-true oracle [orc_f] (it is data: every
    check is run under the certified table). *)
Lemma typing_full_true : full_of (prep_at orc_f typing_d' typing_md') = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.

(** ** Its consequences (syntactic applications, no evaluation) *)
Theorem typing_acc15b_true : acc_of acc15b (prep_at orc_f typing_d' typing_md') = true.
Proof. exact (full_acc15b (prep_at orc_f typing_d' typing_md') typing_full_true). Qed.

Theorem typing_acc15_true : acc_of acc15 (prep_at orc_f typing_d' typing_md') = true.
Proof. exact (acc15_of_15b (prep_at orc_f typing_d' typing_md') typing_acc15b_true). Qed.

Theorem typing_final_acceptance : final_of (prep_at orc_f typing_d' typing_md').
Proof. exact (final_of_acc15b (prep_at orc_f typing_d' typing_md') typing_acc15b_true). Qed.

Theorem typing_kkb_born_okb :
  mvp_kkb_born_okb orc_f (orc := orcu uo) true typing_ftf (typing_ft2f orc_f) typing_Lff typing_d' kn typing_md' = true.
Proof. exact (kkb_born_okb_of orc_f typing_d' typing_md' typing_full_true). Qed.
