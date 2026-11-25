(* Distributed under the terms of the MIT license. *)
(** * Long test, parallel variant, part 3: the bundle of the added decidable checks of the born step (run 127)

    NOT built by any target: on [typing] the bundle is FALSE (run 127,
    [vm_compute] probe: [mvp_orig_orderb] false; in [mvp_born_keys_chkb]
    [mvp_icontainer] false on 2 keys, [mvp_copy_orderb] on 3 keys,
    [mvp_fix_leqb] on 20 constructors; all other conjuncts true).  Kept as
    the statement to re-enable in [LONGPARTS] / [TypingAcceptancePar.v]
    once the bundle holds.  One oracle ([orcu uo]). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SetModel Require Import NestedMvpInfer.
Require Import TypingAcceptanceDefs.
#[local] Existing Instance config.prop_checker_flags.

Lemma typing_part3 : extra_of (prep_at (orcu uo) typing_d' typing_md') = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
