(* Distributed under the terms of the MIT license. *)
(** * Tests of the run 79 elaborator variant [NestedMvpElabD]

    - On the toy blocks of [NestedMvpElabTests] the variant is the original
      elaborator (no binder domain unfolds).
    - On the real block [typing] over [el_rest_b], with the permissive lift
      oracle of the run 78 probes ([mvp_upb := true]; not a sound oracle, see
      the handoff, run 79), the 19 constructors pass the check
      [mvp_k_ctorb] of [NestedMvpMutualizeKCheck] (18 with the original
      elaborator: [type_Case] fails), and the variant differs from the
      original by the pin (a binder domain changes). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SafeChecker Require Import PCUICNativeTypingData.
From MetaRocq.SetModel Require Import NestedMutualSyntaxTests NestedMvpReannot NestedMvpElab NestedMvpElabD NestedMvpElabTests
  NestedMvpInfer NestedMvpConv NestedMvpConvD NestedMvpTarget NestedMvpMutualizeKCheck NestedMvpMutualizeKKept.
Import PCUICAst PCUICEnvironment.

Module NestedMvpElabDTests.
#[local] Existing Instance config.default_checker_flags.

Example eld_toys :
  (mvp_elabd_block (lookup_global el_k1e) nm_source el_k1_single0 == el_block el_k1e el_k1_single0,
   mvp_elabd_block (lookup_global el_k1e) nm_source el_k1_multi0 == el_block el_k1e el_k1_multi0,
   mvp_elabd_block (lookup_global el_k1e) nm_source el_k1_single == el_block el_k1e el_k1_single) = (true, true, true).
Proof. vm_compute. reflexivity. Qed.

Definition eld_orc_all : mvp_orc :=
  {| mvp_upb := fun _ _ => true; mvp_tbl := []; mvp_extb := true; mvp_fasb := false |}.

Section Real.
#[local] Instance eld_orc : mvp_orc := mvp_orc_fas eld_orc_all.

Definition eld_ctors (md : mutual_inductive_body) : list bool :=
  let lka := mvp_ext_lookup el_rest_b el_kn md in
  let cva := mvp_k_cv lka el_rest_b in
  match md.(ind_bodies) with
  | b0 :: _ => map (mvp_k_ctorb lka cva (fun _ => true) el_kn md 0 b0) b0.(ind_ctors)
  | [] => []
  end.

Definition eld_md := mvp_elabd_block (lookup_global el_rest_b) el_kn typing_block.
Definition eld_md0 := mvp_elab_block (lookup_global el_rest_b) el_kn typing_block.

Example eld_typing_ctors :
  (#|filter id (eld_ctors eld_md)|, #|eld_ctors eld_md|, mvp_pin_blockb eld_md eld_md0) = (21, 21, false).
(* (20, 20, false) before the string literal node, which adds the 21st constructor [type_Str]; it is accepted. *)
(* (19, 20, false) before run 157: [type_Nat] was refused at its argument [lookup_env Σ.1 key = ...], where [Σ.1 : global_env_ext] must convert to the domain of [fst] at its template instance; run 157 adds the entry [mvp_cv_d2ul] (unfolding, then [mvp_cv_d2u]) to [mvp_k_cv] (design/R157-typeNat.md). The third component compares with the original elaborator and stays [false]. *)
(* (19, 19, false) before the merge of fully-annotated-syntax in run 152, which adds the 20th constructor [type_Nat]; it is the one refused here (probe r153/ProbeD.v). *)
(* (17, 19, false) with template [BasicAst.def] before the nested lifted-argument step [mvp_cv_upnd] of [mvp_k_cv]. *)
Proof. vm_compute. reflexivity. Qed.
End Real.
End NestedMvpElabDTests.
