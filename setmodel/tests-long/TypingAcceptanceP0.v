(* Distributed under the terms of the MIT license. *)
(** * Long test, parallel variant, part 0 of 3: the side conditions and the conjuncts other than the key check and the capture check

    NOT part of the default build; see [TypingAcceptancePar.v].  One oracle
    (the table is built and checked under [orcu uo]). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SetModel Require Import NestedMvpInfer.
Require Import TypingAcceptanceDefs.
#[local] Existing Instance config.prop_checker_flags.

Lemma typing_part0 : part_of 0 (prep_at (orcu uo) typing_d' typing_md') = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
