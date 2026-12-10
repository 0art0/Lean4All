(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import List ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SetModel Require Import NestedMvpIContainer
 NestedMvpCompile NestedMvpInfer NestedMvpCvLead.
From MetaRocq.SetModel Require Import NestedMvpTarget.

(** * Run 35: the flag record and the eighth switch [mvp_ox]

    Two groups of facts about how the checks of NestedMvpTarget.v and
    NestedMvpShareChecks.v depend on the flag record [mvp_hxf].

    - The compiled block reads the record only through the six switches
      [mvp_kx], [mvp_cx], [mvp_ux], [mvp_sx], [mvp_wx], [mvp_nx]
      ([mvp_compile_kx], formerly in ModelNestedEnv.v; its two components
      [mvp_originals_kx], [mvp_copies_kx] and the capture check of the
      fields [mvp_caps_okb_kx] are stated separately).
    - The capture checks are monotone in the eighth switch [mvp_ox]
      (Section [OxMono]).

    This file is not part of the trusted gate text: it only proves facts
    about it. *)

(** ** The compiled block and the flag record *)

(** Run 37: the texts at two flag records agreeing on [mvp_kx] .. [mvp_nx] and
    [mvp_lx], constant by constant (bottom-up rewriting; a single conversion
    of the whole texts at two records unfolds every call site). *)
Section KXR.
Context {orc : mvp_orc} (h1 h2 : mvp_hxf).
Hypotheses (ekx : @mvp_kx h1 = @mvp_kx h2) (ecx : @mvp_cx h1 = @mvp_cx h2) (eux : @mvp_ux h1 = @mvp_ux h2)
  (esx : @mvp_sx h1 = @mvp_sx h2) (ewx : @mvp_wx h1 = @mvp_wx h2) (enx : @mvp_nx h1 = @mvp_nx h2) (elx : @mvp_lx h1 = @mvp_lx h2) (elc : @mvp_lc h1 = @mvp_lc h2) (eli : @mvp_li h1 = @mvp_li h2) (egx : @mvp_gsw h1 = @mvp_gsw h2).
Lemma mvp_key_args_ok_kxr : mvp_key_args_ok (hxf := h1) = mvp_key_args_ok (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. rw /mvp_key_args_ok  ?ekx ?ecx ?eux ?esx ?ewx ?enx ?elx ?elc ?eli ?egx. reflexivity. Qed.
Lemma mvp_iocc_kxr : mvp_iocc (hxf := h1) = mvp_iocc (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. unfold mvp_iocc. rw ?mvp_key_args_ok_kxr ?ekx ?ecx ?eux ?esx ?ewx ?enx ?elx ?elc ?eli ?egx. reflexivity. Qed.
Lemma mvp_genuine_kxr : mvp_genuine (hxf := h1) = mvp_genuine (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. unfold mvp_genuine. rw ?mvp_iocc_kxr ?ekx ?ecx ?eux ?esx ?ewx ?enx ?elx ?elc ?eli ?egx. reflexivity. Qed.
Lemma mvp_first_occ_kxr : mvp_first_occ (hxf := h1) = mvp_first_occ (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. unfold mvp_first_occ. rw ?mvp_genuine_kxr ?ekx ?ecx ?eux ?esx ?ewx ?enx ?elx ?elc ?eli ?egx. reflexivity. Qed.
Lemma mvp_lam_capb_kxr : mvp_lam_capb (hxf := h1) = mvp_lam_capb (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. rw /mvp_lam_capb  ?ekx ?ecx ?eux ?esx ?ewx ?enx ?elx ?elc ?eli ?egx. reflexivity. Qed.
Lemma mvp_sw_kxr : mvp_sw (hxf := h1) = mvp_sw (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. rw /mvp_sw  ?ekx ?ecx ?eux ?esx ?ewx ?enx ?elx ?elc ?eli ?egx. reflexivity. Qed.
Lemma mvp_lsw_kxr : mvp_lsw (hxf := h1) = mvp_lsw (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. unfold mvp_lsw. rw ?mvp_sw_kxr ?ekx ?ecx ?eux ?esx ?ewx ?enx ?elx ?elc ?eli ?egx. reflexivity. Qed.
Lemma mvp_occ_k_kxr : mvp_occ_k (hxf := h1) = mvp_occ_k (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. unfold mvp_occ_k. rw ?mvp_iocc_kxr ?mvp_lam_capb_kxr ?mvp_lsw_kxr ?mvp_sw_kxr ?ekx ?ecx ?eux ?esx ?ewx ?enx ?elx ?elc ?eli ?egx. reflexivity. Qed.
Lemma mvp_visit_kxr : mvp_visit (hxf := h1) = mvp_visit (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. unfold mvp_visit. rw ?mvp_iocc_kxr ?mvp_lam_capb_kxr ?mvp_lsw_kxr ?mvp_occ_k_kxr ?mvp_sw_kxr ?ekx ?ecx ?eux ?esx ?ewx ?enx ?elx ?elc ?eli ?egx. reflexivity. Qed.
Lemma mvp_visit_arg_kxr : mvp_visit_arg (hxf := h1) = mvp_visit_arg (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. unfold mvp_visit_arg. rw ?mvp_lam_capb_kxr ?mvp_lsw_kxr ?mvp_sw_kxr ?mvp_visit_kxr ?ekx ?ecx ?eux ?esx ?ewx ?enx ?elx ?elc ?eli ?egx. reflexivity. Qed.
Lemma mvp_visit_args_kxr : mvp_visit_args (hxf := h1) = mvp_visit_args (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. unfold mvp_visit_args. rw ?mvp_iocc_kxr ?mvp_visit_arg_kxr ?ekx ?ecx ?eux ?esx ?ewx ?enx ?elx ?elc ?eli ?egx. reflexivity. Qed.
Lemma mvp_fields_visit_kxr : mvp_fields_visit (hxf := h1) = mvp_fields_visit (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. unfold mvp_fields_visit. rw ?mvp_visit_args_kxr ?ekx ?ecx ?eux ?esx ?ewx ?enx ?elx ?elc ?eli ?egx. reflexivity. Qed.
Lemma mvp_ctor_visit_kxr : mvp_ctor_visit (hxf := h1) = mvp_ctor_visit (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. unfold mvp_ctor_visit. rw ?mvp_fields_visit_kxr ?mvp_first_occ_kxr ?ekx ?ecx ?eux ?esx ?ewx ?enx ?elx ?elc ?eli ?egx. reflexivity. Qed.
Lemma mvp_inner_keys_kxr : mvp_inner_keys (hxf := h1) = mvp_inner_keys (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. unfold mvp_inner_keys. rw ?mvp_ctor_visit_kxr ?ekx ?ecx ?eux ?esx ?ewx ?enx ?elx ?elc ?eli ?egx. reflexivity. Qed.
Lemma mvp_inner_view_kxr : mvp_inner_view (hxf := h1) = mvp_inner_view (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. unfold mvp_inner_view. rw ?mvp_lam_capb_kxr ?mvp_lsw_kxr ?mvp_sw_kxr ?ekx ?ecx ?eux ?esx ?ewx ?enx ?elx ?elc ?eli ?egx. reflexivity. Qed.
Lemma mvp_arg_c_kxr : mvp_arg_c (hxf := h1) = mvp_arg_c (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. unfold mvp_arg_c. rw ?mvp_inner_keys_kxr ?mvp_inner_view_kxr ?mvp_occ_k_kxr ?ekx ?ecx ?eux ?esx ?ewx ?enx ?elx ?elc ?eli ?egx. reflexivity. Qed.
Lemma mvp_occurrence_kxr : mvp_occurrence (hxf := h1) = mvp_occurrence (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. unfold mvp_occurrence. rw ?mvp_arg_c_kxr ?mvp_iocc_kxr ?ekx ?ecx ?eux ?esx ?ewx ?enx ?elx ?elc ?eli ?egx. reflexivity. Qed.
Lemma mvp_fields_caps_kxr : mvp_fields_caps (hxf := h1) = mvp_fields_caps (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. unfold mvp_fields_caps. rw ?mvp_occurrence_kxr ?ekx ?ecx ?eux ?esx ?ewx ?enx ?elx ?elc ?eli ?egx. reflexivity. Qed.
Lemma mvp_ctor_caps_kxr : mvp_ctor_caps (hxf := h1) = mvp_ctor_caps (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. unfold mvp_ctor_caps. rw ?mvp_fields_caps_kxr ?mvp_first_occ_kxr ?ekx ?ecx ?eux ?esx ?ewx ?enx ?elx ?elc ?eli ?egx. reflexivity. Qed.
Lemma mvp_inner_caps_kxr : mvp_inner_caps (hxf := h1) = mvp_inner_caps (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. unfold mvp_inner_caps. rw ?mvp_iocc_kxr ?mvp_lam_capb_kxr ?mvp_lsw_kxr ?mvp_occurrence_kxr ?mvp_sw_kxr ?ekx ?ecx ?eux ?esx ?ewx ?enx ?elx ?elc ?eli ?egx. reflexivity. Qed.
Lemma mvp_fields_inner_caps_kxr : mvp_fields_inner_caps (hxf := h1) = mvp_fields_inner_caps (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. rw /mvp_fields_inner_caps. rw mvp_inner_caps_kxr. reflexivity. Qed.
Lemma mvp_ctor_inner_caps_kxr : mvp_ctor_inner_caps (hxf := h1) = mvp_ctor_inner_caps (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. unfold mvp_ctor_inner_caps. rw ?mvp_fields_inner_caps_kxr ?mvp_first_occ_kxr ?ekx ?ecx ?eux ?esx ?ewx ?enx ?elx ?elc ?eli ?egx. reflexivity. Qed.
Lemma mvp_key_caps_kxr : mvp_key_caps (hxf := h1) = mvp_key_caps (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. unfold mvp_key_caps. rw ?mvp_ctor_caps_kxr ?mvp_ctor_inner_caps_kxr ?ekx ?ecx ?eux ?esx ?ewx ?enx ?elx ?elc ?eli ?egx. reflexivity. Qed.
Lemma mvp_key_sort_kxr : mvp_key_sort (hxf := h1) = mvp_key_sort (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. unfold mvp_key_sort. rw ?mvp_key_caps_kxr ?ekx ?ecx ?eux ?esx ?ewx ?enx ?elx ?elc ?eli ?egx. reflexivity. Qed.
Lemma mvp_orig_sort_kxr : mvp_orig_sort (hxf := h1) = mvp_orig_sort (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. unfold mvp_orig_sort. rw ?mvp_key_sort_kxr ?mvp_occurrence_kxr ?ekx ?ecx ?eux ?esx ?ewx ?enx ?elx ?elc ?eli ?egx. reflexivity. Qed.
Lemma mvp_orig_sorts_kxr : mvp_orig_sorts (hxf := h1) = mvp_orig_sorts (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. unfold mvp_orig_sorts. rw ?mvp_orig_sort_kxr ?ekx ?ecx ?eux ?esx ?ewx ?enx ?elx ?elc ?eli ?egx. reflexivity. Qed.
Lemma mvp_field_keys_kxr : mvp_field_keys (hxf := h1) = mvp_field_keys (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. unfold mvp_field_keys. rw ?mvp_occurrence_kxr ?ekx ?ecx ?eux ?esx ?ewx ?enx ?elx ?elc ?eli ?egx. reflexivity. Qed.
Lemma mvp_ctor_keys_kxr : mvp_ctor_keys (hxf := h1) = mvp_ctor_keys (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. unfold mvp_ctor_keys. rw ?mvp_field_keys_kxr ?mvp_first_occ_kxr ?ekx ?ecx ?eux ?esx ?ewx ?enx ?elx ?elc ?eli ?egx. reflexivity. Qed.
Lemma mvp_keys_kxr : mvp_keys (hxf := h1) = mvp_keys (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. unfold mvp_keys. rw ?mvp_ctor_keys_kxr ?mvp_inner_keys_kxr ?ekx ?ecx ?eux ?esx ?ewx ?enx ?elx ?elc ?eli ?egx. reflexivity. Qed.
Lemma mvp_base_kxr : mvp_base (hxf := h1) = mvp_base (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. unfold mvp_base. rw ?mvp_keys_kxr ?ekx ?ecx ?eux ?esx ?ewx ?enx ?elx ?elc ?eli ?egx. reflexivity. Qed.
Lemma mvp_original_field_kxr : mvp_original_field (hxf := h1) = mvp_original_field (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. unfold mvp_original_field. rw ?mvp_base_kxr ?mvp_occurrence_kxr ?ekx ?ecx ?eux ?esx ?ewx ?enx ?elx ?elc ?eli ?egx. reflexivity. Qed.
Lemma mvp_original_constructor_kxr : mvp_original_constructor (hxf := h1) = mvp_original_constructor (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. unfold mvp_original_constructor. rw ?mvp_first_occ_kxr ?mvp_orig_sorts_kxr ?mvp_original_field_kxr ?ekx ?ecx ?eux ?esx ?ewx ?enx ?elx ?elc ?eli ?egx. reflexivity. Qed.
Lemma mvp_original_body_kxr : mvp_original_body (hxf := h1) = mvp_original_body (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. unfold mvp_original_body. rw ?mvp_original_constructor_kxr ?ekx ?ecx ?eux ?esx ?ewx ?enx ?elx ?elc ?eli ?egx. reflexivity. Qed.
Lemma mvp_originals_kxr : mvp_originals (hxf := h1) = mvp_originals (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. unfold mvp_originals. rw ?mvp_original_body_kxr ?ekx ?ecx ?eux ?esx ?ewx ?enx ?elx ?elc ?eli ?egx. reflexivity. Qed.
Lemma mvp_ssw_kxr : mvp_ssw (hxf := h1) = mvp_ssw (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. unfold mvp_ssw. rw ?mvp_sw_kxr ?ekx ?ecx ?eux ?esx ?ewx ?enx ?elx ?elc ?eli ?egx. reflexivity. Qed.
Lemma mvp_view_cc_kxr : mvp_view_cc (hxf := h1) = mvp_view_cc (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. unfold mvp_view_cc. rw ?mvp_keys_kxr ?ekx ?ecx ?eux ?esx ?ewx ?enx ?elx ?elc ?eli ?egx. reflexivity. Qed.
Lemma mvp_view_c_kxr : mvp_view_c (hxf := h1) = mvp_view_c (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. unfold mvp_view_c. rw ?mvp_inner_keys_kxr ?mvp_view_cc_kxr ?ekx ?ecx ?eux ?esx ?ewx ?enx ?elx ?elc ?eli ?egx. reflexivity. Qed.
Lemma mvp_copy_field_m_kxr : mvp_copy_field_m (hxf := h1) = mvp_copy_field_m (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. unfold mvp_copy_field_m. rw ?mvp_base_kxr ?mvp_key_sort_kxr ?mvp_ssw_kxr ?mvp_view_c_kxr ?ekx ?ecx ?eux ?esx ?ewx ?enx ?elx ?elc ?eli ?egx. reflexivity. Qed.
Lemma mvp_copy_field_kxr : mvp_copy_field (hxf := h1) = mvp_copy_field (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. unfold mvp_copy_field. rw ?mvp_copy_field_m_kxr ?mvp_key_caps_kxr ?ekx ?ecx ?eux ?esx ?ewx ?enx ?elx ?elc ?eli ?egx. reflexivity. Qed.
Lemma mvp_copy_sort_kxr : mvp_copy_sort (hxf := h1) = mvp_copy_sort (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. unfold mvp_copy_sort. rw ?mvp_key_caps_kxr ?mvp_key_sort_kxr ?mvp_ssw_kxr ?ekx ?ecx ?eux ?esx ?ewx ?enx ?elx ?elc ?eli ?egx. reflexivity. Qed.
Lemma mvp_copy_sorts_kxr : mvp_copy_sorts (hxf := h1) = mvp_copy_sorts (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. unfold mvp_copy_sorts. rw ?mvp_copy_sort_kxr ?ekx ?ecx ?eux ?esx ?ewx ?enx ?elx ?elc ?eli ?egx. reflexivity. Qed.
Lemma mvp_copy_constructor_kxr : mvp_copy_constructor (hxf := h1) = mvp_copy_constructor (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. unfold mvp_copy_constructor. rw ?mvp_copy_field_kxr ?mvp_copy_sorts_kxr ?mvp_key_caps_kxr ?ekx ?ecx ?eux ?esx ?ewx ?enx ?elx ?elc ?eli ?egx. reflexivity. Qed.
Lemma mvp_copy_body_kxr : mvp_copy_body (hxf := h1) = mvp_copy_body (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. unfold mvp_copy_body. rw ?mvp_copy_constructor_kxr ?mvp_key_caps_kxr ?mvp_key_sort_kxr ?ekx ?ecx ?eux ?esx ?ewx ?enx ?elx ?elc ?eli ?egx. reflexivity. Qed.
Lemma mvp_copies_of_kxr : mvp_copies_of (hxf := h1) = mvp_copies_of (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. unfold mvp_copies_of. rw ?mvp_copy_body_kxr ?ekx ?ecx ?eux ?esx ?ewx ?enx ?elx ?elc ?eli ?egx. reflexivity. Qed.
Lemma mvp_copies_kxr : mvp_copies (hxf := h1) = mvp_copies (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. unfold mvp_copies. rw ?mvp_copies_of_kxr ?mvp_keys_kxr ?ekx ?ecx ?eux ?esx ?ewx ?enx ?elx ?elc ?eli ?egx. reflexivity. Qed.
Lemma mvp_caps_eqb_kxr : mvp_caps_eqb (hxf := h1) = mvp_caps_eqb (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. rw /mvp_caps_eqb  ?ekx ?ecx ?eux ?esx ?ewx ?enx ?elx ?elc ?eli ?egx. reflexivity. Qed.
Lemma mvp_fields_caps_okb_kxr : mvp_fields_caps_okb (hxf := h1) = mvp_fields_caps_okb (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. rw /mvp_fields_caps_okb. rw ?mvp_caps_eqb_kxr ?mvp_key_caps_kxr ?mvp_occurrence_kxr. reflexivity. Qed.
Lemma mvp_ctor_caps_okb_kxr : mvp_ctor_caps_okb (hxf := h1) = mvp_ctor_caps_okb (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. unfold mvp_ctor_caps_okb. rw ?mvp_fields_caps_okb_kxr ?mvp_first_occ_kxr ?ekx ?ecx ?eux ?esx ?ewx ?enx ?elx ?elc ?eli ?egx. reflexivity. Qed.
Lemma mvp_caps_okb_kxr : mvp_caps_okb (hxf := h1) = mvp_caps_okb (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. unfold mvp_caps_okb. rw ?mvp_ctor_caps_okb_kxr ?ekx ?ecx ?eux ?esx ?ewx ?enx ?elx ?elc ?eli ?egx. reflexivity. Qed.
Lemma mvp_compile_kxr : mvp_compile (hxf := h1) = mvp_compile (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. unfold mvp_compile. rw ?mvp_copies_kxr ?mvp_originals_kxr ?ekx ?ecx ?eux ?esx ?ewx ?enx ?elx ?elc ?eli ?egx. reflexivity. Qed.

Lemma mvp_fields_caps_closedb_kxr : mvp_fields_caps_closedb (hxf := h1) = mvp_fields_caps_closedb (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. unfold mvp_fields_caps_closedb. rw ?mvp_occurrence_kxr. reflexivity. Qed.
Lemma mvp_caps_closedb_kxr : mvp_caps_closedb (hxf := h1) = mvp_caps_closedb (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. unfold mvp_caps_closedb. rw ?mvp_fields_caps_closedb_kxr ?mvp_first_occ_kxr. reflexivity. Qed.
Lemma mvp_s2_keys_okb_kxr : mvp_s2_keys_okb (hxf := h1) = mvp_s2_keys_okb (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. unfold mvp_s2_keys_okb. rw ?mvp_ssw_kxr ?mvp_keys_kxr. reflexivity. Qed.
End KXR.

(** Run 49: replace a check that is [false] at [ue = None] by [false],
    by syntactic abstraction ([destruct]); a [rewrite] would compare the
    instances at the two flag records by conversion. *)
Ltac mvp_none_false e :=
  let E := fresh "E" in let E' := fresh "E" in
  pose proof e as E;
  match type of E with ?t = false =>
    destruct t eqn:E'; [exfalso; exact (Bool.diff_true_false E)|]
  end;
  clear E E'.

Lemma mvp_originals_kx (h1 h2 : mvp_hxf) Σ kn tg md :
  @mvp_kx h1 = @mvp_kx h2 ->
  @mvp_cx h1 = @mvp_cx h2 ->
  @mvp_ux h1 = @mvp_ux h2 ->
  @mvp_sx h1 = @mvp_sx h2 ->
  @mvp_wx h1 = @mvp_wx h2 ->
  @mvp_nx h1 = @mvp_nx h2 ->
  @mvp_lx h1 = @mvp_lx h2 ->
  @mvp_lc h1 = @mvp_lc h2 ->
  @mvp_li h1 = @mvp_li h2 ->
  @mvp_gsw h1 = @mvp_gsw h2 ->
  mvp_originals (hxf := h1) Σ kn tg md = mvp_originals (hxf := h2) Σ kn tg md.
Proof. intros e1 e2 e3 e4 e5 e6 e7 e8 e9 e10. by rw (mvp_originals_kxr h1 h2 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10). Qed.

Lemma mvp_copies_kx {ft : mvp_ftab} (h1 h2 : mvp_hxf) Σ kn tg md :
  @mvp_kx h1 = @mvp_kx h2 ->
  @mvp_cx h1 = @mvp_cx h2 ->
  @mvp_ux h1 = @mvp_ux h2 ->
  @mvp_sx h1 = @mvp_sx h2 ->
  @mvp_wx h1 = @mvp_wx h2 ->
  @mvp_nx h1 = @mvp_nx h2 ->
  @mvp_lx h1 = @mvp_lx h2 ->
  @mvp_lc h1 = @mvp_lc h2 ->
  @mvp_li h1 = @mvp_li h2 ->
  @mvp_gsw h1 = @mvp_gsw h2 ->
  mvp_copies (hxf := h1) Σ kn tg md = mvp_copies (hxf := h2) Σ kn tg md.
Proof. intros e1 e2 e3 e4 e5 e6 e7 e8 e9 e10. by rw (mvp_copies_kxr h1 h2 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10). Qed.

Lemma mvp_caps_okb_kx (h1 h2 : mvp_hxf) Σ kn tg md :
  @mvp_kx h1 = @mvp_kx h2 ->
  @mvp_cx h1 = @mvp_cx h2 ->
  @mvp_ux h1 = @mvp_ux h2 ->
  @mvp_sx h1 = @mvp_sx h2 ->
  @mvp_wx h1 = @mvp_wx h2 ->
  @mvp_nx h1 = @mvp_nx h2 ->
  @mvp_lx h1 = @mvp_lx h2 ->
  @mvp_lc h1 = @mvp_lc h2 ->
  @mvp_li h1 = @mvp_li h2 ->
  @mvp_gsw h1 = @mvp_gsw h2 ->
  mvp_caps_okb (hxf := h1) Σ kn tg md = mvp_caps_okb (hxf := h2) Σ kn tg md.
Proof. intros e1 e2 e3 e4 e5 e6 e7 e8 e9 e10. by rw (mvp_caps_okb_kxr h1 h2 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10). Qed.

Lemma mvp_compile_kx {ft : mvp_ftab} (h1 h2 : mvp_hxf) Σ kn tg md :
  @mvp_kx h1 = @mvp_kx h2 ->
  @mvp_cx h1 = @mvp_cx h2 ->
  @mvp_ux h1 = @mvp_ux h2 ->
  @mvp_sx h1 = @mvp_sx h2 ->
  @mvp_wx h1 = @mvp_wx h2 ->
  @mvp_nx h1 = @mvp_nx h2 ->
  @mvp_lx h1 = @mvp_lx h2 ->
  @mvp_lc h1 = @mvp_lc h2 ->
  @mvp_li h1 = @mvp_li h2 ->
  @mvp_gsw h1 = @mvp_gsw h2 ->
  mvp_compile (hxf := h1) Σ kn tg md = mvp_compile (hxf := h2) Σ kn tg md.
Proof.
  intros e1 e2 e3 e4 e5 e6 e7 e8 e9 e10. rw /mvp_compile.
  rw (mvp_originals_kx h1 h2 _ _ _ _ e1 e2 e3 e4 e5 e6 e7 e8 e9 e10) (mvp_copies_kx h1 h2 _ _ _ _ e1 e2 e3 e4 e5 e6 e7 e8 e9 e10). reflexivity.
Qed.

(** ** The capture checks are monotone in the eighth switch [mvp_ox]
    (read only by [mvp_s2_arg_mb], through [mvp_clam0_wb]).  The checks that
    do not read it depend on the record through the compiled block
    ([mvp_compile_kx]) and through other fields.  With the
    universe-free mode ([ue = None]) the widened leaf is false
    ([mvp_clam0_ib_none]), so the mode of a key ([mvp_key_ue]) does not
    depend on the switch.  The equalities are proved by rewriting with
    [mvp_compile_kx] below the unfolded definitions, not by converting the
    two instances of a whole check (which costs seconds per lemma). *)
Section OxMono.
Context {orc : mvp_orc} {ft : mvp_ftab} (h : mvp_hxf).
Abbreviation h0 := (mvp_ox_set false h).
Abbreviation h1 := (mvp_ox_set true h).

Lemma mvp_clam0_ib_none D target md caps a : forall T, mvp_clam0_ib None D target md caps a T = false.
Proof.
  induction a; intros T; cbn [mvp_clam0_ib]; try reflexivity.
  - destruct T; try reflexivity.
    match goal with |- (if ?c then _ else _) = _ => destruct c; [|reflexivity] end. exact (IHa _).
  - destruct T; try reflexivity.
    match goal with |- (if ?c then _ else _) = _ => destruct c; [|reflexivity] end.
    destruct (nth_error _ _); [|reflexivity]. cbv zeta.
    match goal with |- (if ?c then _ else _) = _ => destruct c; reflexivity end.
Qed.

Lemma mvp_s2_arg_mb_ox ue D target md caps ui a p :
  mvp_s2_arg_mb (hxf := h0) ue D target md caps ui a p = true -> mvp_s2_arg_mb (hxf := h1) ue D target md caps ui a p = true.
Proof.
  rw /mvp_s2_arg_mb. change (@mvp_ssw h1) with (@mvp_ssw h0). destruct (@mvp_ssw h0); [|discriminate].
  destruct (mvp_noup a); [discriminate|]. exact (mvp_clam0_wb_mono _ _ _ _ _ _ _ _).
Qed.

Lemma mvp_s2_arg_mb_ox_none D target md caps ui a p :
  mvp_s2_arg_mb (hxf := h1) None D target md caps ui a p = mvp_s2_arg_mb (hxf := h0) None D target md caps ui a p.
Proof.
  rw /mvp_s2_arg_mb. change (@mvp_ssw h1) with (@mvp_ssw h0). destruct (@mvp_ssw h0); [|reflexivity].
  destruct (mvp_noup a); [reflexivity|]. rw /mvp_clam0_wb.
  destruct (mvp_clam0_mb _ _ _ _ _ _ _); [reflexivity|]. exact (mvp_clam0_ib_none _ _ _ _ _ _).
Qed.

Lemma mvp_arg_r14_capb_ox ue D target md kn caps ui a p :
  mvp_arg_r14_capb (hxf := h1) ue D target md kn caps ui a p = mvp_arg_r14_capb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_arg_r14_capb /mvp_arg_r10_capb /mvp_arg_s5_capb /mvp_copyref_arg_mb /mvp_lamcopyref_arg_mb
    /mvp_ccopyref_arg_mb /mvp_lamccopyref_arg_mb.
  rw (mvp_compile_kx h1 h0 D kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.

Lemma mvp_beta_alt_ox ue Σ target md kn caps k cmd :
  mvp_beta_alt (hxf := h1) ue Σ target md kn caps k cmd = mvp_beta_alt (hxf := h0) ue Σ target md kn caps k cmd.
Proof.
  unfold mvp_beta_alt, mvp_beta_alt_r26, mvp_beta_alt_r10, mvp_beta_copyb, mvp_beta_ccopyb, mvp_beta_lccopyb, mvp_beta_lcupb,
    mvp_beta_redcb, mvp_beta_redccb, mvp_beta_redlcb, mvp_beta_redlc_indb.
  rw (mvp_compile_kx h1 h0 Σ kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.

Lemma mvp_if_ff (b : bool) : (if b then false else false) = false.
Proof. destruct b; reflexivity. Qed.

(** Run 49: monotonicity through the last two arms of [mvp_arg_capb]
    (the telescope arm, then the arm behind [mvp_gx]). *)
Lemma mvp_last_mono (t t' g l : bool) : (t = true -> t' = true) ->
  (if t then true else if g then l else false) = true -> (if t' then true else if g then l else false) = true.
Proof.
  destruct t; [intros ht _; rw (ht eq_refl); reflexivity|].
  intros _. destruct t'; [reflexivity|exact id].
Qed.

Lemma mvp_if_tt (b : bool) : (if b then true else true) = true.
Proof. destruct b; reflexivity. Qed.

Lemma mvp_copies_recb_ox Σ kn target md :
  mvp_copies_recb (hxf := h1) Σ kn target md = mvp_copies_recb (hxf := h0) Σ kn target md.
Proof.
  rw /mvp_copies_recb (mvp_originals_kx h1 h0 Σ kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) (mvp_copies_kx h1 h0 Σ kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  reflexivity.
Qed.

Lemma mvp_upcopy_arg_mb_ox ue D target md kn caps ui a p :
  mvp_upcopy_arg_mb (hxf := h1) ue D target md kn caps ui a p = mvp_upcopy_arg_mb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_upcopy_arg_mb /mvp_ccopyref_arg_mb.
  rw (mvp_compile_kx h1 h0 D kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.

(** Run 49: outside this lemma the class is kept opaque for the tactic
    engine, so that a failed conversion between the two flag records (as in
    [try exact id]) does not unfold it down to the compiled target. *)
#[local] Transparent mvp_lamupc_arg_mb.
Lemma mvp_lamupc_arg_mb_ox ue D target md kn caps ui a p :
  mvp_lamupc_arg_mb (hxf := h1) ue D target md kn caps ui a p = mvp_lamupc_arg_mb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_lamupc_arg_mb /mvp_lamccopyref_arg_mb.
  rw (mvp_compile_kx h1 h0 D kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.
#[local] Opaque mvp_lamupc_arg_mb.
Lemma mvp_lamupx_arg_mb_ox ue D target md kn caps ui a p :
  mvp_lamupx_arg_mb (hxf := h1) ue D target md kn caps ui a p = mvp_lamupx_arg_mb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_lamupx_arg_mb.
  rw (mvp_compile_kx h1 h0 D kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.


Lemma mvp_arg_capb_ox ue D target md kn caps ui a p :
  mvp_arg_capb (hxf := h0) ue D target md kn caps ui a p = true -> mvp_arg_capb (hxf := h1) ue D target md kn caps ui a p = true.
Proof.
  rw /mvp_arg_capb.
  rw mvp_arg_r14_capb_ox.
  destruct (mvp_arg_r14_capb (hxf := h0) ue D target md kn caps ui a p); [reflexivity|].
  change (mvp_hole_x_mb (hxf := h1) D target md caps ui a p) with (mvp_hole_x_mb (hxf := h0) D target md caps ui a p).
  destruct (mvp_hole_x_mb (hxf := h0) D target md caps ui a p); [reflexivity|].
  destruct (mvp_s2_arg_mb (hxf := h0) ue D target md caps ui a p) eqn:hs.
  - intros _. rw (mvp_s2_arg_mb_ox _ _ _ _ _ _ _ _ hs). reflexivity.
  - change (@mvp_lx h1) with (@mvp_lx h0). rw mvp_upcopy_arg_mb_ox.
    destruct (if @mvp_lx h0 then mvp_upcopy_arg_mb (hxf := h0) ue D target md kn caps ui a p else false).
    { intros _. destruct (mvp_s2_arg_mb (hxf := h1) ue D target md caps ui a p); reflexivity. }
    change (@mvp_ox h0) with false. cbv iota. change (@mvp_tx h1) with (@mvp_tx h0).
    change (@mvp_dx h1) with (@mvp_dx h0). change (@mvp_px h1) with (@mvp_px h0).
    change (@mvp_gx h1) with (@mvp_gx h0). rw mvp_lamupc_arg_mb_ox.
  change (@mvp_ax h1) with (@mvp_ax h0). rw mvp_lamupx_arg_mb_ox.
    intros ht.
    destruct (mvp_s2_arg_mb (hxf := h1) ue D target md caps ui a p); [reflexivity|].
    destruct (if @mvp_ox h1 then _ else false); [reflexivity|].
    exact ht.
Qed.

Lemma mvp_arg_capb_ox_none D target md kn caps ui a p :
  mvp_arg_capb (hxf := h1) None D target md kn caps ui a p = mvp_arg_capb (hxf := h0) None D target md kn caps ui a p.
Proof.
  rw /mvp_arg_capb.
  rw mvp_arg_r14_capb_ox.
  destruct (mvp_arg_r14_capb (hxf := h0) None D target md kn caps ui a p); [reflexivity|].
  change (mvp_hole_x_mb (hxf := h1) D target md caps ui a p) with (mvp_hole_x_mb (hxf := h0) D target md caps ui a p).
  destruct (mvp_hole_x_mb (hxf := h0) D target md caps ui a p); [reflexivity|].
  rw (mvp_s2_arg_mb_ox_none _ _ _ _ _ _ _).
  destruct (mvp_s2_arg_mb (hxf := h0) None D target md caps ui a p); [reflexivity|].
  mvp_none_false (mvp_upcopy_arg_mb_none (hxf := h1) None D target md kn caps ui a p eq_refl).
  mvp_none_false (mvp_upcopy_arg_mb_none (hxf := h0) None D target md kn caps ui a p eq_refl).
  mvp_none_false (mvp_lamupc_arg_mb_none (hxf := h1) None D target md kn caps ui a p eq_refl).
  mvp_none_false (mvp_lamupc_arg_mb_none (hxf := h0) None D target md kn caps ui a p eq_refl).
  mvp_none_false (mvp_lamupx_arg_mb_none (hxf := h1) None D target md kn caps ui a p eq_refl).
  mvp_none_false (mvp_lamupx_arg_mb_none (hxf := h0) None D target md kn caps ui a p eq_refl).
  change (@mvp_gx h1) with (@mvp_gx h0).
  change (@mvp_lx h1) with (@mvp_lx h). change (@mvp_lx h0) with (@mvp_lx h). destruct (@mvp_lx h).
  all: change (@mvp_ox h0) with false; change (@mvp_ox h1) with true; cbv iota.
  all: change (@mvp_tx h1) with (@mvp_tx h0).
  all: change (@mvp_dx h1) with (@mvp_dx h0); change (@mvp_px h1) with (@mvp_px h0).
  all: rw (mvp_open_arg_wb_none None D md _ caps ui a p eq_refl).
  all: reflexivity.
Qed.

Lemma forallb2_mono_ox {A B} (p q : A -> B -> bool) : (forall a b, p a b = true -> q a b = true) ->
  forall l l', forallb2 p l l' = true -> forallb2 q l l' = true.
Proof.
  intros hpq. induction l as [|a l IH]; intros [|b l']; cbn [forallb2]; try exact id.
  move=> /andP [h1 h2]. rw (hpq _ _ h1) (IH _ h2). reflexivity.
Qed.

Lemma forallb2_ext_ox {A B} (p q : A -> B -> bool) : (forall a b, p a b = q a b) ->
  forall l l', forallb2 p l l' = forallb2 q l l'.
Proof.
  intros hpq. induction l as [|a l IH]; intros [|b l']; cbn [forallb2]; try reflexivity.
  rw (hpq a b) (IH l'). reflexivity.
Qed.

Lemma mvp_args_r11_capb_ox ue D target md kn caps k cmd :
  mvp_args_r11_capb (hxf := h0) ue D target md kn caps k cmd = true -> mvp_args_r11_capb (hxf := h1) ue D target md kn caps k cmd = true.
Proof.
  rw /mvp_args_r11_capb. change (@mvp_wx h1) with (@mvp_wx h0). change (mvp_cap_tel_wb (hxf := h1)) with (mvp_cap_tel_wb (hxf := h0)). move=> /andP [ha ->].
  rw (forallb2_mono_ox _ _ (mvp_arg_capb_ox ue D target md kn caps k.1.2) _ _ ha). reflexivity.
Qed.

Lemma mvp_args_r11_capb_ox_none D target md kn caps k cmd :
  mvp_args_r11_capb (hxf := h1) None D target md kn caps k cmd = mvp_args_r11_capb (hxf := h0) None D target md kn caps k cmd.
Proof.
  rw /mvp_args_r11_capb. change (@mvp_wx h1) with (@mvp_wx h0). try change (mvp_cap_tel_wb (hxf := h1)) with (mvp_cap_tel_wb (hxf := h0)).
  have e := forallb2_ext_ox (mvp_arg_capb (hxf := h1) None D target md kn caps k.1.2)
    (mvp_arg_capb (hxf := h0) None D target md kn caps k.1.2) (mvp_arg_capb_ox_none D target md kn caps k.1.2)
    k.2 (List.rev cmd.(ind_params)).
  exact (f_equal2 andb e eq_refl).
Qed.

Lemma mvp_dargs_go_ox ue D target md kn caps ui : forall args prev safe ps,
  mvp_dargs_go (hxf := h0) ue D target md kn caps ui prev safe args ps = true ->
  mvp_dargs_go (hxf := h1) ue D target md kn caps ui prev safe args ps = true.
Proof.
  induction args as [|a args IH]; intros prev safe [|p ps]; cbn [mvp_dargs_go]; [exact id|exact id|exact id|].
  change (@mvp_nx h1) with (@mvp_nx h0).
  move=> /andP [/andP [/andP [-> ->] ha] hr]. rw (mvp_arg_capb_ox _ _ _ _ _ _ _ _ _ ha).
  rw (IH _ _ _ hr). reflexivity.
Qed.

Lemma mvp_dargs_go_ox_none D target md kn caps ui : forall args prev safe ps,
  mvp_dargs_go (hxf := h1) None D target md kn caps ui prev safe args ps =
  mvp_dargs_go (hxf := h0) None D target md kn caps ui prev safe args ps.
Proof.
  induction args as [|a args IH]; intros prev safe [|p ps]; cbn [mvp_dargs_go]; [reflexivity|reflexivity|reflexivity|].
  change (@mvp_nx h1) with (@mvp_nx h0). rw mvp_arg_capb_ox_none.
  rw IH. reflexivity.
Qed.

Lemma mvp_args_capb_ox ue D target md kn caps k cmd :
  mvp_args_capb (hxf := h0) ue D target md kn caps k cmd = true -> mvp_args_capb (hxf := h1) ue D target md kn caps k cmd = true.
Proof.
  rw /mvp_args_capb /mvp_dargs_capb. move=> /orP [hr|/andP [hd hw]].
  - rw (mvp_args_r11_capb_ox _ _ _ _ _ _ _ _ hr). reflexivity.
  - rw (mvp_dargs_go_ox _ _ _ _ _ _ _ _ _ _ _ hd). change (@mvp_wx h1) with (@mvp_wx h0). try change (mvp_cap_tel_wb (hxf := h1)) with (mvp_cap_tel_wb (hxf := h0)). rw hw. apply orb_true_r.
Qed.

Lemma mvp_args_capb_ox_none D target md kn caps k cmd :
  mvp_args_capb (hxf := h1) None D target md kn caps k cmd = mvp_args_capb (hxf := h0) None D target md kn caps k cmd.
Proof.
  rw /mvp_args_capb /mvp_dargs_capb mvp_args_r11_capb_ox_none mvp_dargs_go_ox_none. reflexivity.
Qed.

Lemma mvp_container_capb_atl_ox ue Σ kn k cmd target md :
  mvp_container_capb_atl (hxf := h0) ue Σ kn k cmd target md = true ->
  mvp_container_capb_atl (hxf := h1) ue Σ kn k cmd target md = true.
Proof.
  rw /mvp_container_capb_atl. cbv zeta.
  rw (mvp_key_caps_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  rw mvp_beta_alt_ox. change (@mvp_wx h1) with (@mvp_wx h0). try change (mvp_cap_tel_wb (hxf := h1)) with (mvp_cap_tel_wb (hxf := h0)).
  destruct (closedu_instance 0 k.1.2); [|discriminate].
  destruct (mvp_args_capb (hxf := h0) ue Σ target md kn _ k cmd) eqn:ha; [|discriminate].
  rw (mvp_args_capb_ox _ _ _ _ _ _ _ _ ha). exact id.
Qed.

Lemma mvp_container_capb_atl_ox_none Σ kn k cmd target md :
  mvp_container_capb_atl (hxf := h1) None Σ kn k cmd target md = mvp_container_capb_atl (hxf := h0) None Σ kn k cmd target md.
Proof.
  rw /mvp_container_capb_atl. cbv zeta.
  rw (mvp_key_caps_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  rw mvp_beta_alt_ox. change (@mvp_wx h1) with (@mvp_wx h0). try change (mvp_cap_tel_wb (hxf := h1)) with (mvp_cap_tel_wb (hxf := h0)).
  rw mvp_args_capb_ox_none. reflexivity.
Qed.

Lemma mvp_container_capb_ox Σ kn k cmd target md :
  mvp_container_capb (hxf := h0) Σ kn k cmd target md = true -> mvp_container_capb (hxf := h1) Σ kn k cmd target md = true.
Proof.
  rw /mvp_container_capb mvp_container_capb_atl_ox_none.
  destruct (mvp_container_capb_atl (hxf := h0) None Σ kn k cmd target md); [reflexivity|].
  exact (mvp_container_capb_atl_ox _ _ _ _ _ _ _).
Qed.

Lemma mvp_key_ue_ox Σ kn k cmd target md :
  mvp_key_ue (hxf := h1) Σ kn k cmd target md = mvp_key_ue (hxf := h0) Σ kn k cmd target md.
Proof. rw /mvp_key_ue mvp_container_capb_atl_ox_none. reflexivity. Qed.

Lemma mvp_copy_capb_ox Σ kn target md :
  mvp_copy_capb (hxf := h0) Σ kn target md = true -> mvp_copy_capb (hxf := h1) Σ kn target md = true.
Proof.
  rw /mvp_copy_capb.
  rw (mvp_keys_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  rw mvp_copies_recb_ox.
  rw (mvp_caps_closedb_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  move=> /andP [/andP [hk ->] ->]. rw andb_true_r andb_true_r.
  apply forallb_forall. intros k hin. move: (proj1 (forallb_forall _ _) hk k hin).
  destruct (mvp_container Σ k) as [cmd|]; [|exact id]. exact (mvp_container_capb_ox _ _ _ _ _ _).
Qed.

Lemma mvp_s2_keys_okb_ox Σ kn target md :
  mvp_s2_keys_okb (hxf := h1) Σ kn target md = mvp_s2_keys_okb (hxf := h0) Σ kn target md.
Proof. by rw (mvp_s2_keys_okb_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Lemma mvp_tbl_fok_ox Σ target md kn :
  mvp_tbl_fok (hxf := h1) Σ target md kn = mvp_tbl_fok (hxf := h0) Σ target md kn.
Proof. rw /mvp_tbl_fok (mvp_key_caps_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) (mvp_keys_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity. Qed.
End OxMono.

(** Run 175: the capture telescope check is monotone in the switch
    [mvp_px] (its [Prop] branch, cert 23) and reads no other switch. *)
Lemma mvp_cap_tel_wb_px {orc : mvp_orc} (hA hB : mvp_hxf) ue D w caps : (@mvp_px hA -> @mvp_px hB) ->
  mvp_cap_tel_wb (hxf := hA) ue D w caps -> mvp_cap_tel_wb (hxf := hB) ue D w caps.
Proof.
  move=> hp. rw /mvp_cap_tel_wb. case: (mvp_cap_telescope_okb ue D caps) => //. case: w => //.
  rw /mvp_cap_telescope_wb. move=> /forallb_forall hb. apply/forallb_forall => nb hnb. move: (hb nb hnb).
  rw /mvp_cap_binder_wb. case: (mvp_cap_binder_okb ue D nb) => //. case: ue {hb} => [L|] //.
  case: (closedu 0 _) => //. case: (mvp_levels_wb L _) => //.
  destruct (@mvp_px hA); [rw (hp eq_refl); exact id|discriminate].
Qed.

(** ** Run 36 (P): the capture checks are monotone in the ninth switch
    [mvp_px] (read only by [mvp_arg_capb], through [mvp_open_arg_wb]).
    The same chain as Section [OxMono]; with [ue = None] the open class is
    false at both values ([mvp_open_arg_wb_none]). *)
Section PxMono.
Context {orc : mvp_orc} {ft : mvp_ftab} (h : mvp_hxf).
Abbreviation h0 := (mvp_px_set false h).
Abbreviation h1 := (mvp_px_set true h).



Lemma mvp_s2_arg_mb_px ue D target md caps ui a p :
  mvp_s2_arg_mb (hxf := h1) ue D target md caps ui a p = mvp_s2_arg_mb (hxf := h0) ue D target md caps ui a p.
Proof.
  rw /mvp_s2_arg_mb. change (@mvp_ssw h1) with (@mvp_ssw h0). change (@mvp_ox h1) with (@mvp_ox h0). reflexivity.
Qed.

Lemma mvp_arg_r14_capb_px ue D target md kn caps ui a p :
  mvp_arg_r14_capb (hxf := h1) ue D target md kn caps ui a p = mvp_arg_r14_capb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_arg_r14_capb /mvp_arg_r10_capb /mvp_arg_s5_capb /mvp_copyref_arg_mb /mvp_lamcopyref_arg_mb
    /mvp_ccopyref_arg_mb /mvp_lamccopyref_arg_mb.
  rw (mvp_compile_kx h1 h0 D kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.

Lemma mvp_beta_alt_px ue Σ target md kn caps k cmd :
  mvp_beta_alt (hxf := h1) ue Σ target md kn caps k cmd = mvp_beta_alt (hxf := h0) ue Σ target md kn caps k cmd.
Proof.
  unfold mvp_beta_alt, mvp_beta_alt_r26, mvp_beta_alt_r10, mvp_beta_copyb, mvp_beta_ccopyb, mvp_beta_lccopyb, mvp_beta_lcupb,
    mvp_beta_redcb, mvp_beta_redccb, mvp_beta_redlcb, mvp_beta_redlc_indb.
  rw (mvp_compile_kx h1 h0 Σ kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.

Lemma mvp_copies_recb_px Σ kn target md :
  mvp_copies_recb (hxf := h1) Σ kn target md = mvp_copies_recb (hxf := h0) Σ kn target md.
Proof.
  rw /mvp_copies_recb (mvp_originals_kx h1 h0 Σ kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) (mvp_copies_kx h1 h0 Σ kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  reflexivity.
Qed.

Lemma mvp_upcopy_arg_mb_px ue D target md kn caps ui a p :
  mvp_upcopy_arg_mb (hxf := h1) ue D target md kn caps ui a p = mvp_upcopy_arg_mb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_upcopy_arg_mb /mvp_ccopyref_arg_mb.
  rw (mvp_compile_kx h1 h0 D kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.

(** Run 49: outside this lemma the class is kept opaque for the tactic
    engine, so that a failed conversion between the two flag records (as in
    [try exact id]) does not unfold it down to the compiled target. *)
#[local] Transparent mvp_lamupc_arg_mb.
Lemma mvp_lamupc_arg_mb_px ue D target md kn caps ui a p :
  mvp_lamupc_arg_mb (hxf := h1) ue D target md kn caps ui a p = mvp_lamupc_arg_mb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_lamupc_arg_mb /mvp_lamccopyref_arg_mb.
  rw (mvp_compile_kx h1 h0 D kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.
#[local] Opaque mvp_lamupc_arg_mb.
Lemma mvp_lamupx_arg_mb_px ue D target md kn caps ui a p :
  mvp_lamupx_arg_mb (hxf := h1) ue D target md kn caps ui a p = mvp_lamupx_arg_mb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_lamupx_arg_mb.
  rw (mvp_compile_kx h1 h0 D kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.


Lemma mvp_arg_capb_px ue D target md kn caps ui a p :
  mvp_arg_capb (hxf := h0) ue D target md kn caps ui a p = true -> mvp_arg_capb (hxf := h1) ue D target md kn caps ui a p = true.
Proof.
  rw /mvp_arg_capb.
  rw mvp_arg_r14_capb_px.
  destruct (mvp_arg_r14_capb (hxf := h0) ue D target md kn caps ui a p); [reflexivity|].
  change (mvp_hole_x_mb (hxf := h1) D target md caps ui a p) with (mvp_hole_x_mb (hxf := h0) D target md caps ui a p).
  destruct (mvp_hole_x_mb (hxf := h0) D target md caps ui a p); [reflexivity|].
  rw (mvp_s2_arg_mb_px _ _ _ _ _ _ _ _).
  destruct (mvp_s2_arg_mb (hxf := h0) ue D target md caps ui a p); [reflexivity|].
  change (@mvp_lx h1) with (@mvp_lx h0). rw mvp_upcopy_arg_mb_px.
  destruct (if @mvp_lx h0 then mvp_upcopy_arg_mb (hxf := h0) ue D target md kn caps ui a p else false);
    [reflexivity|].
  change (@mvp_ox h1) with (@mvp_ox h0). change (@mvp_tx h1) with (@mvp_tx h0).
  change (@mvp_dx h1) with (@mvp_dx h0).
  change (@mvp_px h0) with false. change (@mvp_px h1) with true.
  change (@mvp_gx h1) with (@mvp_gx h0). rw mvp_lamupc_arg_mb_px.
  change (@mvp_ax h1) with (@mvp_ax h0). rw mvp_lamupx_arg_mb_px.
  have hlast : forall R : bool, (if (if @mvp_tx h0 then mvp_clamn_arg_db ue D target md (@mvp_dx h0) false caps ui a p else false) then true
      else R) = true ->
    (if (if @mvp_tx h0 then mvp_clamn_arg_db ue D target md (@mvp_dx h0) true caps ui a p else false) then true
      else R) = true.
  { intros R. destruct (@mvp_tx h0); [|exact id].
    destruct (mvp_clamn_arg_db ue D target md (@mvp_dx h0) false caps ui a p) eqn:ht.
    - intros _. rw (mvp_clamn_arg_db_mono_p ue D target md _ caps ui a p ht true). reflexivity.
    - intros hr. destruct (mvp_clamn_arg_db ue D target md (@mvp_dx h0) true caps ui a p); [reflexivity|exact hr]. }
  destruct (@mvp_ox h0); [|exact (hlast _)].
  destruct (mvp_open_arg_wb ue D md false caps ui a p) eqn:hw.
  - intros _. rw (mvp_open_arg_wb_mono ue D md caps ui a p hw true). reflexivity.
  - intros ht. rw (hlast _ ht).
    exact (mvp_if_tt _).
Qed.

Lemma mvp_arg_capb_px_none D target md kn caps ui a p :
  mvp_arg_capb (hxf := h1) None D target md kn caps ui a p = mvp_arg_capb (hxf := h0) None D target md kn caps ui a p.
Proof.
  rw /mvp_arg_capb.
  rw mvp_arg_r14_capb_px.
  destruct (mvp_arg_r14_capb (hxf := h0) None D target md kn caps ui a p); [reflexivity|].
  change (mvp_hole_x_mb (hxf := h1) D target md caps ui a p) with (mvp_hole_x_mb (hxf := h0) D target md caps ui a p).
  destruct (mvp_hole_x_mb (hxf := h0) D target md caps ui a p); [reflexivity|].
  rw (mvp_s2_arg_mb_px _ _ _ _ _ _ _ _).
  destruct (mvp_s2_arg_mb (hxf := h0) None D target md caps ui a p); [reflexivity|].
  mvp_none_false (mvp_upcopy_arg_mb_none (hxf := h1) None D target md kn caps ui a p eq_refl).
  mvp_none_false (mvp_upcopy_arg_mb_none (hxf := h0) None D target md kn caps ui a p eq_refl).
  mvp_none_false (mvp_lamupc_arg_mb_none (hxf := h1) None D target md kn caps ui a p eq_refl).
  mvp_none_false (mvp_lamupc_arg_mb_none (hxf := h0) None D target md kn caps ui a p eq_refl).
  all: mvp_none_false (mvp_lamupx_arg_mb_none (hxf := h1) None D target md kn caps ui a p eq_refl).
  all: mvp_none_false (mvp_lamupx_arg_mb_none (hxf := h0) None D target md kn caps ui a p eq_refl).
  all: change (@mvp_gx h1) with (@mvp_gx h0).
  all: rw (mvp_clamn_arg_db_none None D target md _ (@mvp_px h1) caps ui a p eq_refl)
    (mvp_clamn_arg_db_none None D target md _ (@mvp_px h0) caps ui a p eq_refl).
  all: change (@mvp_ox h1) with (@mvp_ox h0); destruct (@mvp_ox h0); [|reflexivity].
  all: rw (mvp_open_arg_wb_none None D md _ caps ui a p eq_refl) (mvp_open_arg_wb_none None D md _ caps ui a p eq_refl).
  all: reflexivity.
Qed.

Lemma forallb2_mono_px {A B} (p q : A -> B -> bool) : (forall a b, p a b = true -> q a b = true) ->
  forall l l', forallb2 p l l' = true -> forallb2 q l l' = true.
Proof.
  intros hpq. induction l as [|a l IH]; intros [|b l']; cbn [forallb2]; try exact id.
  move=> /andP [h1 h2]. rw (hpq _ _ h1) (IH _ h2). reflexivity.
Qed.

Lemma forallb2_ext_px {A B} (p q : A -> B -> bool) : (forall a b, p a b = q a b) ->
  forall l l', forallb2 p l l' = forallb2 q l l'.
Proof.
  intros hpq. induction l as [|a l IH]; intros [|b l']; cbn [forallb2]; try reflexivity.
  rw (hpq a b) (IH l'). reflexivity.
Qed.

Lemma mvp_args_r11_capb_px ue D target md kn caps k cmd :
  mvp_args_r11_capb (hxf := h0) ue D target md kn caps k cmd = true -> mvp_args_r11_capb (hxf := h1) ue D target md kn caps k cmd = true.
Proof.
  rw /mvp_args_r11_capb. change (@mvp_wx h1) with (@mvp_wx h0). move=> /andP [ha hw].
  rw (mvp_cap_tel_wb_px h0 h1 _ _ _ _ (fun _ => eq_refl) hw).
  rw (forallb2_mono_px _ _ (mvp_arg_capb_px ue D target md kn caps k.1.2) _ _ ha). reflexivity.
Qed.

Lemma mvp_args_r11_capb_px_none D target md kn caps k cmd :
  mvp_args_r11_capb (hxf := h1) None D target md kn caps k cmd = mvp_args_r11_capb (hxf := h0) None D target md kn caps k cmd.
Proof.
  rw /mvp_args_r11_capb. change (@mvp_wx h1) with (@mvp_wx h0).
  change (mvp_cap_tel_wb (hxf := h1) None) with (mvp_cap_tel_wb (hxf := h0) None).
  have e := forallb2_ext_px (mvp_arg_capb (hxf := h1) None D target md kn caps k.1.2)
    (mvp_arg_capb (hxf := h0) None D target md kn caps k.1.2) (mvp_arg_capb_px_none D target md kn caps k.1.2)
    k.2 (List.rev cmd.(ind_params)).
  exact (f_equal2 andb e eq_refl).
Qed.

Lemma mvp_dargs_go_px ue D target md kn caps ui : forall args prev safe ps,
  mvp_dargs_go (hxf := h0) ue D target md kn caps ui prev safe args ps = true ->
  mvp_dargs_go (hxf := h1) ue D target md kn caps ui prev safe args ps = true.
Proof.
  induction args as [|a args IH]; intros prev safe [|p ps]; cbn [mvp_dargs_go]; [exact id|exact id|exact id|].
  change (@mvp_nx h1) with (@mvp_nx h0).
  move=> /andP [/andP [/andP [-> ->] ha] hr]. rw (mvp_arg_capb_px _ _ _ _ _ _ _ _ _ ha).
  rw (IH _ _ _ hr). reflexivity.
Qed.

Lemma mvp_dargs_go_px_none D target md kn caps ui : forall args prev safe ps,
  mvp_dargs_go (hxf := h1) None D target md kn caps ui prev safe args ps =
  mvp_dargs_go (hxf := h0) None D target md kn caps ui prev safe args ps.
Proof.
  induction args as [|a args IH]; intros prev safe [|p ps]; cbn [mvp_dargs_go]; [reflexivity|reflexivity|reflexivity|].
  change (@mvp_nx h1) with (@mvp_nx h0). rw mvp_arg_capb_px_none.
  rw IH. reflexivity.
Qed.

Lemma mvp_args_capb_px ue D target md kn caps k cmd :
  mvp_args_capb (hxf := h0) ue D target md kn caps k cmd = true -> mvp_args_capb (hxf := h1) ue D target md kn caps k cmd = true.
Proof.
  rw /mvp_args_capb /mvp_dargs_capb. move=> /orP [hr|/andP [hd hw]].
  - rw (mvp_args_r11_capb_px _ _ _ _ _ _ _ _ hr). reflexivity.
  - rw (mvp_dargs_go_px _ _ _ _ _ _ _ _ _ _ _ hd). change (@mvp_wx h1) with (@mvp_wx h0).
    rw (mvp_cap_tel_wb_px h0 h1 _ _ _ _ (fun _ => eq_refl) hw). apply orb_true_r.
Qed.

Lemma mvp_args_capb_px_none D target md kn caps k cmd :
  mvp_args_capb (hxf := h1) None D target md kn caps k cmd = mvp_args_capb (hxf := h0) None D target md kn caps k cmd.
Proof.
  rw /mvp_args_capb /mvp_dargs_capb mvp_args_r11_capb_px_none mvp_dargs_go_px_none. reflexivity.
Qed.

Lemma mvp_container_capb_atl_px ue Σ kn k cmd target md :
  mvp_container_capb_atl (hxf := h0) ue Σ kn k cmd target md = true ->
  mvp_container_capb_atl (hxf := h1) ue Σ kn k cmd target md = true.
Proof.
  rw /mvp_container_capb_atl. cbv zeta.
  rw (mvp_key_caps_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  rw mvp_beta_alt_px. change (@mvp_wx h1) with (@mvp_wx h0).
  destruct (closedu_instance 0 k.1.2); [|discriminate].
  destruct (mvp_args_capb (hxf := h0) ue Σ target md kn _ k cmd) eqn:ha; [|discriminate].
  rw (mvp_args_capb_px _ _ _ _ _ _ _ _ ha). exact id.
Qed.

Lemma mvp_container_capb_atl_px_none Σ kn k cmd target md :
  mvp_container_capb_atl (hxf := h1) None Σ kn k cmd target md = mvp_container_capb_atl (hxf := h0) None Σ kn k cmd target md.
Proof.
  rw /mvp_container_capb_atl. cbv zeta.
  rw (mvp_key_caps_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  rw mvp_beta_alt_px. change (@mvp_wx h1) with (@mvp_wx h0).
  rw mvp_args_capb_px_none. reflexivity.
Qed.

Lemma mvp_container_capb_px Σ kn k cmd target md :
  mvp_container_capb (hxf := h0) Σ kn k cmd target md = true -> mvp_container_capb (hxf := h1) Σ kn k cmd target md = true.
Proof.
  rw /mvp_container_capb mvp_container_capb_atl_px_none.
  destruct (mvp_container_capb_atl (hxf := h0) None Σ kn k cmd target md); [reflexivity|].
  exact (mvp_container_capb_atl_px _ _ _ _ _ _ _).
Qed.

Lemma mvp_key_ue_px Σ kn k cmd target md :
  mvp_key_ue (hxf := h1) Σ kn k cmd target md = mvp_key_ue (hxf := h0) Σ kn k cmd target md.
Proof. rw /mvp_key_ue mvp_container_capb_atl_px_none. reflexivity. Qed.

Lemma mvp_copy_capb_px Σ kn target md :
  mvp_copy_capb (hxf := h0) Σ kn target md = true -> mvp_copy_capb (hxf := h1) Σ kn target md = true.
Proof.
  rw /mvp_copy_capb.
  rw (mvp_keys_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  rw mvp_copies_recb_px.
  rw (mvp_caps_closedb_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  move=> /andP [/andP [hk ->] ->]. rw andb_true_r andb_true_r.
  apply forallb_forall. intros k hin. move: (proj1 (forallb_forall _ _) hk k hin).
  destruct (mvp_container Σ k) as [cmd|]; [|exact id]. exact (mvp_container_capb_px _ _ _ _ _ _).
Qed.

Lemma mvp_s2_keys_okb_px Σ kn target md :
  mvp_s2_keys_okb (hxf := h1) Σ kn target md = mvp_s2_keys_okb (hxf := h0) Σ kn target md.
Proof. by rw (mvp_s2_keys_okb_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Lemma mvp_tbl_fok_px Σ target md kn :
  mvp_tbl_fok (hxf := h1) Σ target md kn = mvp_tbl_fok (hxf := h0) Σ target md kn.
Proof. rw /mvp_tbl_fok (mvp_key_caps_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) (mvp_keys_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity. Qed.
End PxMono.

(** ** Run 44 (item 1): the capture checks are monotone in the thirteenth
    switch [mvp_tx] (read only by [mvp_arg_capb], last arm
    [mvp_clamn_arg_ib]).  The same chain as Section [PxMono]; with
    [ue = None] the widened telescope check is the plain one
    ([mvp_clamn_ib_none]), which the first arm already contains, so the
    checks at [ue = None] are equal at both values. *)
Section TxNone.
Context {orc : mvp_orc}.

Lemma mvp_clamn_ib_none D target md caps a : forall Δ T,
  mvp_clamn_ib None D target md caps Δ a T = mvp_clamn_mb None D target md caps Δ a T.
Proof.
  induction a; intros Δ T; try reflexivity.
  destruct T; try reflexivity.
  cbn [mvp_clamn_ib mvp_clamn_mb].
  rw IHa3 /mvp_dom_wb /mvp_dom_okb /mvp_dom_ib /mvp_tele_wb /mvp_tele_ib.
  case: (sA0 == sA); [|reflexivity]. case: (sB0 == sB); [|reflexivity]. case: (T1 == a1); [|reflexivity].
  case: (binder_relevance na0 == binder_relevance na); [|reflexivity].
  case: (relevance_of_sort sA == binder_relevance na); [|by rw ?andb_false_r].
  case: (~~ Sort.is_propositional sB); [|by rw ?andb_false_r].
  case: (mvp_tele_eqb a2 T2); [|by rw ?andb_false_r].
  case: (closedu 0 a1); [|reflexivity]. case: (mvp_ufreeb None a1); [|reflexivity].
  case: (closedn 0 a1); [|reflexivity].
  case: (mvp_check (lookup_global D) mvp_mono_inst [] a1 (tSort sA)); [|reflexivity].
  case: (mvp_tele_okb None D a2 sB); [|reflexivity]. case: (mvp_tele_okb None D T2 sB); reflexivity.
Qed.
End TxNone.

Section TxMono.
Context {orc : mvp_orc} {ft : mvp_ftab} (h : mvp_hxf).
Abbreviation h0 := (mvp_tx_set false h).
Abbreviation h1 := (mvp_tx_set true h).

Lemma mvp_s2_arg_mb_tx ue D target md caps ui a p :
  mvp_s2_arg_mb (hxf := h1) ue D target md caps ui a p = mvp_s2_arg_mb (hxf := h0) ue D target md caps ui a p.
Proof.
  rw /mvp_s2_arg_mb. change (@mvp_ssw h1) with (@mvp_ssw h0). change (@mvp_ox h1) with (@mvp_ox h0). reflexivity.
Qed.

Lemma mvp_arg_r14_capb_tx ue D target md kn caps ui a p :
  mvp_arg_r14_capb (hxf := h1) ue D target md kn caps ui a p = mvp_arg_r14_capb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_arg_r14_capb /mvp_arg_r10_capb /mvp_arg_s5_capb /mvp_copyref_arg_mb /mvp_lamcopyref_arg_mb
    /mvp_ccopyref_arg_mb /mvp_lamccopyref_arg_mb.
  rw (mvp_compile_kx h1 h0 D kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.

Lemma mvp_beta_alt_tx ue Σ target md kn caps k cmd :
  mvp_beta_alt (hxf := h1) ue Σ target md kn caps k cmd = mvp_beta_alt (hxf := h0) ue Σ target md kn caps k cmd.
Proof.
  rw /mvp_beta_alt /mvp_beta_alt_r26 /mvp_beta_alt_r10 /mvp_beta_copyb /mvp_beta_ccopyb /mvp_beta_lccopyb /mvp_beta_lcupb
    /mvp_beta_redcb /mvp_beta_redccb /mvp_beta_redlcb /mvp_beta_redlc_indb.
  rw (mvp_compile_kx h1 h0 Σ kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.

Lemma mvp_copies_recb_tx Σ kn target md :
  mvp_copies_recb (hxf := h1) Σ kn target md = mvp_copies_recb (hxf := h0) Σ kn target md.
Proof.
  rw /mvp_copies_recb (mvp_originals_kx h1 h0 Σ kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) (mvp_copies_kx h1 h0 Σ kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  reflexivity.
Qed.

Lemma mvp_upcopy_arg_mb_tx ue D target md kn caps ui a p :
  mvp_upcopy_arg_mb (hxf := h1) ue D target md kn caps ui a p = mvp_upcopy_arg_mb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_upcopy_arg_mb /mvp_ccopyref_arg_mb.
  rw (mvp_compile_kx h1 h0 D kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.

(** Run 49: outside this lemma the class is kept opaque for the tactic
    engine, so that a failed conversion between the two flag records (as in
    [try exact id]) does not unfold it down to the compiled target. *)
#[local] Transparent mvp_lamupc_arg_mb.
Lemma mvp_lamupc_arg_mb_tx ue D target md kn caps ui a p :
  mvp_lamupc_arg_mb (hxf := h1) ue D target md kn caps ui a p = mvp_lamupc_arg_mb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_lamupc_arg_mb /mvp_lamccopyref_arg_mb.
  rw (mvp_compile_kx h1 h0 D kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.
#[local] Opaque mvp_lamupc_arg_mb.
Lemma mvp_lamupx_arg_mb_tx ue D target md kn caps ui a p :
  mvp_lamupx_arg_mb (hxf := h1) ue D target md kn caps ui a p = mvp_lamupx_arg_mb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_lamupx_arg_mb.
  rw (mvp_compile_kx h1 h0 D kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.


Lemma mvp_arg_capb_tx ue D target md kn caps ui a p :
  mvp_arg_capb (hxf := h0) ue D target md kn caps ui a p = true -> mvp_arg_capb (hxf := h1) ue D target md kn caps ui a p = true.
Proof.
  rw /mvp_arg_capb.
  rw mvp_arg_r14_capb_tx.
  destruct (mvp_arg_r14_capb (hxf := h0) ue D target md kn caps ui a p); [reflexivity|].
  change (mvp_hole_x_mb (hxf := h1) D target md caps ui a p) with (mvp_hole_x_mb (hxf := h0) D target md caps ui a p).
  destruct (mvp_hole_x_mb (hxf := h0) D target md caps ui a p); [reflexivity|].
  rw (mvp_s2_arg_mb_tx _ _ _ _ _ _ _ _).
  destruct (mvp_s2_arg_mb (hxf := h0) ue D target md caps ui a p); [reflexivity|].
  change (@mvp_lx h1) with (@mvp_lx h0). rw mvp_upcopy_arg_mb_tx.
  destruct (if @mvp_lx h0 then mvp_upcopy_arg_mb (hxf := h0) ue D target md kn caps ui a p else false);
    [reflexivity|].
  change (@mvp_ox h1) with (@mvp_ox h0). change (@mvp_px h1) with (@mvp_px h0).
  destruct (if @mvp_ox h0 then mvp_open_arg_wb ue D md (@mvp_px h0) caps ui a p else false); [reflexivity|].
  change (@mvp_tx h0) with false. change (@mvp_tx h1) with true. cbv iota.
  change (@mvp_gx h1) with (@mvp_gx h0). rw mvp_lamupc_arg_mb_tx.
  change (@mvp_ax h1) with (@mvp_ax h0). rw mvp_lamupx_arg_mb_tx.
  intros hg. rw hg. exact (mvp_if_tt _).
Qed.

(** With [ue = None] the telescope arm is contained in the first one. *)
Lemma mvp_arg_r14_capb_of_clamn ue D target md kn caps ui a p :
  mvp_clamn_arg_mb ue D target md caps ui a p = true ->
  mvp_arg_r14_capb (hxf := h0) ue D target md kn caps ui a p = true.
Proof.
  intros e. rw /mvp_arg_r14_capb /mvp_arg_r10_capb /mvp_arg_s5_capb /mvp_arg_r9_capb e.
  rw ?orb_true_r. reflexivity.
Qed.

Lemma mvp_arg_capb_tx_none D target md kn caps ui a p :
  mvp_arg_capb (hxf := h1) None D target md kn caps ui a p = mvp_arg_capb (hxf := h0) None D target md kn caps ui a p.
Proof.
  rw /mvp_arg_capb.
  rw mvp_arg_r14_capb_tx.
  destruct (mvp_arg_r14_capb (hxf := h0) None D target md kn caps ui a p) eqn:e14; [reflexivity|].
  change (mvp_hole_x_mb (hxf := h1) D target md caps ui a p) with (mvp_hole_x_mb (hxf := h0) D target md caps ui a p).
  destruct (mvp_hole_x_mb (hxf := h0) D target md caps ui a p); [reflexivity|].
  rw (mvp_s2_arg_mb_tx _ _ _ _ _ _ _ _).
  destruct (mvp_s2_arg_mb (hxf := h0) None D target md caps ui a p); [reflexivity|].
  change (@mvp_lx h1) with (@mvp_lx h0). rw mvp_upcopy_arg_mb_tx.
  destruct (if @mvp_lx h0 then mvp_upcopy_arg_mb (hxf := h0) None D target md kn caps ui a p else false);
    [reflexivity|].
  change (@mvp_ox h1) with (@mvp_ox h0). change (@mvp_px h1) with (@mvp_px h0).
  destruct (if @mvp_ox h0 then mvp_open_arg_wb None D md (@mvp_px h0) caps ui a p else false); [reflexivity|].
  change (@mvp_tx h0) with false. change (@mvp_tx h1) with true. cbv iota.
  mvp_none_false (mvp_lamupc_arg_mb_none (hxf := h1) None D target md kn caps ui a p eq_refl).
  mvp_none_false (mvp_lamupc_arg_mb_none (hxf := h0) None D target md kn caps ui a p eq_refl).
  mvp_none_false (mvp_lamupx_arg_mb_none (hxf := h1) None D target md kn caps ui a p eq_refl).
  mvp_none_false (mvp_lamupx_arg_mb_none (hxf := h0) None D target md kn caps ui a p eq_refl).
  rw !mvp_if_ff.
  rw (mvp_clamn_arg_db_none None D target md _ _ caps ui a p eq_refl).
  rw /mvp_clamn_arg_ib mvp_clamn_ib_none.
  destruct (mvp_clamn_mb None D target md caps [] a (subst_instance ui (decl_type p))) eqn:ec; [|reflexivity].
  rw (mvp_arg_r14_capb_of_clamn None D target md kn caps ui a p ec) in e14. discriminate e14.
Qed.

Lemma mvp_args_r11_capb_tx ue D target md kn caps k cmd :
  mvp_args_r11_capb (hxf := h0) ue D target md kn caps k cmd = true -> mvp_args_r11_capb (hxf := h1) ue D target md kn caps k cmd = true.
Proof.
  rw /mvp_args_r11_capb. change (@mvp_wx h1) with (@mvp_wx h0). try change (mvp_cap_tel_wb (hxf := h1)) with (mvp_cap_tel_wb (hxf := h0)). move=> /andP [ha ->].
  rw (forallb2_mono_px _ _ (mvp_arg_capb_tx ue D target md kn caps k.1.2) _ _ ha). reflexivity.
Qed.

Lemma mvp_args_r11_capb_tx_none D target md kn caps k cmd :
  mvp_args_r11_capb (hxf := h1) None D target md kn caps k cmd = mvp_args_r11_capb (hxf := h0) None D target md kn caps k cmd.
Proof.
  rw /mvp_args_r11_capb. change (@mvp_wx h1) with (@mvp_wx h0). try change (mvp_cap_tel_wb (hxf := h1)) with (mvp_cap_tel_wb (hxf := h0)).
  have e := forallb2_ext_px (mvp_arg_capb (hxf := h1) None D target md kn caps k.1.2)
    (mvp_arg_capb (hxf := h0) None D target md kn caps k.1.2) (mvp_arg_capb_tx_none D target md kn caps k.1.2)
    k.2 (List.rev cmd.(ind_params)).
  exact (f_equal2 andb e eq_refl).
Qed.

Lemma mvp_dargs_go_tx ue D target md kn caps ui : forall args prev safe ps,
  mvp_dargs_go (hxf := h0) ue D target md kn caps ui prev safe args ps = true ->
  mvp_dargs_go (hxf := h1) ue D target md kn caps ui prev safe args ps = true.
Proof.
  induction args as [|a args IH]; intros prev safe [|p ps]; cbn [mvp_dargs_go]; [exact id|exact id|exact id|].
  change (@mvp_nx h1) with (@mvp_nx h0).
  move=> /andP [/andP [/andP [-> ->] ha] hr]. rw (mvp_arg_capb_tx _ _ _ _ _ _ _ _ _ ha).
  rw (IH _ _ _ hr). reflexivity.
Qed.

Lemma mvp_dargs_go_tx_none D target md kn caps ui : forall args prev safe ps,
  mvp_dargs_go (hxf := h1) None D target md kn caps ui prev safe args ps =
  mvp_dargs_go (hxf := h0) None D target md kn caps ui prev safe args ps.
Proof.
  induction args as [|a args IH]; intros prev safe [|p ps]; cbn [mvp_dargs_go]; [reflexivity|reflexivity|reflexivity|].
  change (@mvp_nx h1) with (@mvp_nx h0). rw mvp_arg_capb_tx_none.
  rw IH. reflexivity.
Qed.

Lemma mvp_args_capb_tx ue D target md kn caps k cmd :
  mvp_args_capb (hxf := h0) ue D target md kn caps k cmd = true -> mvp_args_capb (hxf := h1) ue D target md kn caps k cmd = true.
Proof.
  rw /mvp_args_capb /mvp_dargs_capb. move=> /orP [hr|/andP [hd hw]].
  - rw (mvp_args_r11_capb_tx _ _ _ _ _ _ _ _ hr). reflexivity.
  - rw (mvp_dargs_go_tx _ _ _ _ _ _ _ _ _ _ _ hd). change (@mvp_wx h1) with (@mvp_wx h0). try change (mvp_cap_tel_wb (hxf := h1)) with (mvp_cap_tel_wb (hxf := h0)). rw hw. apply orb_true_r.
Qed.

Lemma mvp_args_capb_tx_none D target md kn caps k cmd :
  mvp_args_capb (hxf := h1) None D target md kn caps k cmd = mvp_args_capb (hxf := h0) None D target md kn caps k cmd.
Proof.
  rw /mvp_args_capb /mvp_dargs_capb mvp_args_r11_capb_tx_none mvp_dargs_go_tx_none. reflexivity.
Qed.

Lemma mvp_container_capb_atl_tx ue Σ kn k cmd target md :
  mvp_container_capb_atl (hxf := h0) ue Σ kn k cmd target md = true ->
  mvp_container_capb_atl (hxf := h1) ue Σ kn k cmd target md = true.
Proof.
  rw /mvp_container_capb_atl. cbv zeta.
  rw (mvp_key_caps_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  rw mvp_beta_alt_tx. change (@mvp_wx h1) with (@mvp_wx h0). try change (mvp_cap_tel_wb (hxf := h1)) with (mvp_cap_tel_wb (hxf := h0)).
  destruct (closedu_instance 0 k.1.2); [|discriminate].
  destruct (mvp_args_capb (hxf := h0) ue Σ target md kn _ k cmd) eqn:ha; [|discriminate].
  rw (mvp_args_capb_tx _ _ _ _ _ _ _ _ ha). exact id.
Qed.

Lemma mvp_container_capb_atl_tx_none Σ kn k cmd target md :
  mvp_container_capb_atl (hxf := h1) None Σ kn k cmd target md = mvp_container_capb_atl (hxf := h0) None Σ kn k cmd target md.
Proof.
  rw /mvp_container_capb_atl. cbv zeta.
  rw (mvp_key_caps_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  rw mvp_beta_alt_tx. change (@mvp_wx h1) with (@mvp_wx h0). try change (mvp_cap_tel_wb (hxf := h1)) with (mvp_cap_tel_wb (hxf := h0)).
  rw mvp_args_capb_tx_none. reflexivity.
Qed.

Lemma mvp_container_capb_tx Σ kn k cmd target md :
  mvp_container_capb (hxf := h0) Σ kn k cmd target md = true -> mvp_container_capb (hxf := h1) Σ kn k cmd target md = true.
Proof.
  rw /mvp_container_capb mvp_container_capb_atl_tx_none.
  destruct (mvp_container_capb_atl (hxf := h0) None Σ kn k cmd target md); [reflexivity|].
  exact (mvp_container_capb_atl_tx _ _ _ _ _ _ _).
Qed.

Lemma mvp_key_ue_tx Σ kn k cmd target md :
  mvp_key_ue (hxf := h1) Σ kn k cmd target md = mvp_key_ue (hxf := h0) Σ kn k cmd target md.
Proof. rw /mvp_key_ue mvp_container_capb_atl_tx_none. reflexivity. Qed.

Lemma mvp_copy_capb_tx Σ kn target md :
  mvp_copy_capb (hxf := h0) Σ kn target md = true -> mvp_copy_capb (hxf := h1) Σ kn target md = true.
Proof.
  rw /mvp_copy_capb.
  rw (mvp_keys_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  rw mvp_copies_recb_tx.
  rw (mvp_caps_closedb_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  move=> /andP [/andP [hk ->] ->]. rw andb_true_r andb_true_r.
  apply forallb_forall. intros k hin. move: (proj1 (forallb_forall _ _) hk k hin).
  destruct (mvp_container Σ k) as [cmd|]; [|exact id]. exact (mvp_container_capb_tx _ _ _ _ _ _).
Qed.

Lemma mvp_s2_keys_okb_tx Σ kn target md :
  mvp_s2_keys_okb (hxf := h1) Σ kn target md = mvp_s2_keys_okb (hxf := h0) Σ kn target md.
Proof. by rw (mvp_s2_keys_okb_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Lemma mvp_tbl_fok_tx Σ target md kn :
  mvp_tbl_fok (hxf := h1) Σ target md kn = mvp_tbl_fok (hxf := h0) Σ target md kn.
Proof. rw /mvp_tbl_fok (mvp_key_caps_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) (mvp_keys_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity. Qed.
End TxMono.

(** ** Run 44 (item 2, B'): the capture checks are monotone in the
    fourteenth switch [mvp_bx] (read only by the last conjunct of
    [mvp_container_capb_at] / [mvp_container_capb_atl]: the β-field check
    with open arguments [mvp_beta_key_okb_w], tried after the plain one).
    The argument checks do not read the switch, so they are equal at both
    values; with [ue = None] the open-argument oracle refuses
    ([mvp_beta_key_okb_w_none]), so the checks at [ue = None] are equal at
    both values and [mvp_key_ue] is unchanged. *)
Section BxMono.
Context {orc : mvp_orc} {ft : mvp_ftab} (h : mvp_hxf).
Abbreviation h0 := (mvp_bx_set false h).
Abbreviation h1 := (mvp_bx_set true h).

Lemma mvp_s2_arg_mb_bx ue D target md caps ui a p :
  mvp_s2_arg_mb (hxf := h1) ue D target md caps ui a p = mvp_s2_arg_mb (hxf := h0) ue D target md caps ui a p.
Proof.
  rw /mvp_s2_arg_mb. change (@mvp_ssw h1) with (@mvp_ssw h0). change (@mvp_ox h1) with (@mvp_ox h0). reflexivity.
Qed.

Lemma mvp_arg_r14_capb_bx ue D target md kn caps ui a p :
  mvp_arg_r14_capb (hxf := h1) ue D target md kn caps ui a p = mvp_arg_r14_capb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_arg_r14_capb /mvp_arg_r10_capb /mvp_arg_s5_capb /mvp_copyref_arg_mb /mvp_lamcopyref_arg_mb
    /mvp_ccopyref_arg_mb /mvp_lamccopyref_arg_mb.
  rw (mvp_compile_kx h1 h0 D kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.

Lemma mvp_beta_alt_bx ue Σ target md kn caps k cmd :
  mvp_beta_alt (hxf := h1) ue Σ target md kn caps k cmd = mvp_beta_alt (hxf := h0) ue Σ target md kn caps k cmd.
Proof.
  rw /mvp_beta_alt /mvp_beta_alt_r26 /mvp_beta_alt_r10 /mvp_beta_copyb /mvp_beta_ccopyb /mvp_beta_lccopyb /mvp_beta_lcupb
    /mvp_beta_redcb /mvp_beta_redccb /mvp_beta_redlcb /mvp_beta_redlc_indb.
  rw (mvp_compile_kx h1 h0 Σ kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.

Lemma mvp_copies_recb_bx Σ kn target md :
  mvp_copies_recb (hxf := h1) Σ kn target md = mvp_copies_recb (hxf := h0) Σ kn target md.
Proof.
  rw /mvp_copies_recb (mvp_originals_kx h1 h0 Σ kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) (mvp_copies_kx h1 h0 Σ kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  reflexivity.
Qed.

Lemma mvp_upcopy_arg_mb_bx ue D target md kn caps ui a p :
  mvp_upcopy_arg_mb (hxf := h1) ue D target md kn caps ui a p = mvp_upcopy_arg_mb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_upcopy_arg_mb /mvp_ccopyref_arg_mb.
  rw (mvp_compile_kx h1 h0 D kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.

(** Run 49: outside this lemma the class is kept opaque for the tactic
    engine, so that a failed conversion between the two flag records (as in
    [try exact id]) does not unfold it down to the compiled target. *)
#[local] Transparent mvp_lamupc_arg_mb.
Lemma mvp_lamupc_arg_mb_bx ue D target md kn caps ui a p :
  mvp_lamupc_arg_mb (hxf := h1) ue D target md kn caps ui a p = mvp_lamupc_arg_mb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_lamupc_arg_mb /mvp_lamccopyref_arg_mb.
  rw (mvp_compile_kx h1 h0 D kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.
#[local] Opaque mvp_lamupc_arg_mb.
Lemma mvp_lamupx_arg_mb_bx ue D target md kn caps ui a p :
  mvp_lamupx_arg_mb (hxf := h1) ue D target md kn caps ui a p = mvp_lamupx_arg_mb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_lamupx_arg_mb.
  rw (mvp_compile_kx h1 h0 D kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.


Lemma mvp_arg_capb_bx ue D target md kn caps ui a p :
  mvp_arg_capb (hxf := h1) ue D target md kn caps ui a p = mvp_arg_capb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_arg_capb.
  rw mvp_arg_r14_capb_bx.
  change (mvp_hole_x_mb (hxf := h1) D target md caps ui a p) with (mvp_hole_x_mb (hxf := h0) D target md caps ui a p).
  rw (mvp_s2_arg_mb_bx _ _ _ _ _ _ _ _).
  change (@mvp_lx h1) with (@mvp_lx h0). rw mvp_upcopy_arg_mb_bx.
  change (@mvp_ox h1) with (@mvp_ox h0). change (@mvp_px h1) with (@mvp_px h0).
  change (@mvp_tx h1) with (@mvp_tx h0). change (@mvp_dx h1) with (@mvp_dx h0).
  change (@mvp_gx h1) with (@mvp_gx h0). rw mvp_lamupc_arg_mb_bx.
  change (@mvp_ax h1) with (@mvp_ax h0). rw mvp_lamupx_arg_mb_bx.
  reflexivity.
Qed.

Lemma mvp_args_r11_capb_bx ue D target md kn caps k cmd :
  mvp_args_r11_capb (hxf := h1) ue D target md kn caps k cmd = mvp_args_r11_capb (hxf := h0) ue D target md kn caps k cmd.
Proof.
  rw /mvp_args_r11_capb. change (@mvp_wx h1) with (@mvp_wx h0). try change (mvp_cap_tel_wb (hxf := h1)) with (mvp_cap_tel_wb (hxf := h0)).
  have e := forallb2_ext_px (mvp_arg_capb (hxf := h1) ue D target md kn caps k.1.2)
    (mvp_arg_capb (hxf := h0) ue D target md kn caps k.1.2) (mvp_arg_capb_bx ue D target md kn caps k.1.2)
    k.2 (List.rev cmd.(ind_params)).
  exact (f_equal2 andb e eq_refl).
Qed.

Lemma mvp_dargs_go_bx ue D target md kn caps ui : forall args prev safe ps,
  mvp_dargs_go (hxf := h1) ue D target md kn caps ui prev safe args ps =
  mvp_dargs_go (hxf := h0) ue D target md kn caps ui prev safe args ps.
Proof.
  induction args as [|a args IH]; intros prev safe [|p ps]; cbn [mvp_dargs_go]; [reflexivity|reflexivity|reflexivity|].
  change (@mvp_nx h1) with (@mvp_nx h0). rw mvp_arg_capb_bx.
  rw IH. reflexivity.
Qed.

Lemma mvp_args_capb_bx ue D target md kn caps k cmd :
  mvp_args_capb (hxf := h1) ue D target md kn caps k cmd = mvp_args_capb (hxf := h0) ue D target md kn caps k cmd.
Proof.
  rw /mvp_args_capb /mvp_dargs_capb mvp_args_r11_capb_bx mvp_dargs_go_bx. reflexivity.
Qed.

Lemma mvp_container_capb_atl_bx ue Σ kn k cmd target md :
  mvp_container_capb_atl (hxf := h0) ue Σ kn k cmd target md = true ->
  mvp_container_capb_atl (hxf := h1) ue Σ kn k cmd target md = true.
Proof.
  rw /mvp_container_capb_atl. cbv zeta.
  rw (mvp_key_caps_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  rw mvp_beta_alt_bx. change (@mvp_wx h1) with (@mvp_wx h0). try change (mvp_cap_tel_wb (hxf := h1)) with (mvp_cap_tel_wb (hxf := h0)).
  rw mvp_args_capb_bx.
  change (@mvp_bx h0) with false. change (@mvp_bx h1) with true. change (@mvp_yx h1) with (@mvp_yx h0).
  destruct (closedu_instance 0 k.1.2); [|discriminate].
  destruct (mvp_args_capb (hxf := h0) ue Σ target md kn _ k cmd); [|discriminate].
  destruct (mvp_ctors_allb cmd (mvp_rec_fields_okb k.1.1 cmd 0)); [|discriminate].
  destruct (mvp_ctors_allb cmd (mvp_rec_sorts_okb k.1.1 cmd 0)); [|discriminate].
  destruct (mvp_lead_yb _ _ _ _); [|discriminate].
  destruct (mvp_copy_indices_wb _ _ _ _ _ _); [|discriminate].
  destruct (mvp_beta_key_okb_y _ _ _ _ _ _ _ _ _ _ _); [exact id|discriminate].
Qed.

Lemma mvp_container_capb_atl_bx_none Σ kn k cmd target md :
  mvp_container_capb_atl (hxf := h1) None Σ kn k cmd target md = mvp_container_capb_atl (hxf := h0) None Σ kn k cmd target md.
Proof.
  rw /mvp_container_capb_atl. cbv zeta.
  rw (mvp_key_caps_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  rw mvp_beta_alt_bx. change (@mvp_wx h1) with (@mvp_wx h0). try change (mvp_cap_tel_wb (hxf := h1)) with (mvp_cap_tel_wb (hxf := h0)).
  rw mvp_args_capb_bx.
  change (@mvp_bx h0) with false. change (@mvp_bx h1) with true. change (@mvp_yx h1) with (@mvp_yx h0).
  destruct (closedu_instance 0 k.1.2); [|reflexivity].
  destruct (mvp_args_capb (hxf := h0) None Σ target md kn _ k cmd); [|reflexivity].
  destruct (mvp_ctors_allb cmd (mvp_rec_fields_okb k.1.1 cmd 0)); [|reflexivity].
  destruct (mvp_ctors_allb cmd (mvp_rec_sorts_okb k.1.1 cmd 0)); [|reflexivity].
  destruct (mvp_lead_yb _ _ _ _); [|reflexivity].
  destruct (mvp_copy_indices_wb _ _ _ _ _ _); [|reflexivity].
  destruct (mvp_beta_key_okb_y _ _ _ _ _ _ _ _ _ _ _) eqn:eb; [reflexivity|].
  destruct (mvp_beta_key_okb_wyl None _ _ _ _ _ _ _ _ _ _) eqn:ew; [|reflexivity].
  rw (mvp_beta_key_okb_wyl_none_eq None Σ target md _ _ _ _ _ _ _ eq_refl) in ew.
  rw (mvp_beta_key_okb_wy_none None Σ target md _ _ _ _ _ _ _ eq_refl ew) in eb. discriminate eb.
Qed.

Lemma mvp_container_capb_bx Σ kn k cmd target md :
  mvp_container_capb (hxf := h0) Σ kn k cmd target md = true -> mvp_container_capb (hxf := h1) Σ kn k cmd target md = true.
Proof.
  rw /mvp_container_capb mvp_container_capb_atl_bx_none.
  destruct (mvp_container_capb_atl (hxf := h0) None Σ kn k cmd target md); [reflexivity|].
  exact (mvp_container_capb_atl_bx _ _ _ _ _ _ _).
Qed.

Lemma mvp_key_ue_bx Σ kn k cmd target md :
  mvp_key_ue (hxf := h1) Σ kn k cmd target md = mvp_key_ue (hxf := h0) Σ kn k cmd target md.
Proof. rw /mvp_key_ue mvp_container_capb_atl_bx_none. reflexivity. Qed.

Lemma mvp_copy_capb_bx Σ kn target md :
  mvp_copy_capb (hxf := h0) Σ kn target md = true -> mvp_copy_capb (hxf := h1) Σ kn target md = true.
Proof.
  rw /mvp_copy_capb.
  rw (mvp_keys_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  rw mvp_copies_recb_bx.
  rw (mvp_caps_closedb_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  move=> /andP [/andP [hk ->] ->]. rw andb_true_r andb_true_r.
  apply forallb_forall. intros k hin. move: (proj1 (forallb_forall _ _) hk k hin).
  destruct (mvp_container Σ k) as [cmd|]; [|exact id]. exact (mvp_container_capb_bx _ _ _ _ _ _).
Qed.

Lemma mvp_s2_keys_okb_bx Σ kn target md :
  mvp_s2_keys_okb (hxf := h1) Σ kn target md = mvp_s2_keys_okb (hxf := h0) Σ kn target md.
Proof. by rw (mvp_s2_keys_okb_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Lemma mvp_tbl_fok_bx Σ target md kn :
  mvp_tbl_fok (hxf := h1) Σ target md kn = mvp_tbl_fok (hxf := h0) Σ target md kn.
Proof. rw /mvp_tbl_fok (mvp_key_caps_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) (mvp_keys_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity. Qed.
End BxMono.

(** ** Run 53 (fix 1): the capture checks are monotone in the nineteenth
    switch [mvp_yx] (read only by the lead check [mvp_lead_yb] and the
    index side of the β-field checks [mvp_beta_key_okb_y] /
    [mvp_beta_key_okb_wy] of [mvp_container_capb_atl]: in each, the oracle
    with the n-ary δβ moves [mvp_copy_cvy] is tried after the old one).  The
    argument checks do not read the switch, so they are equal at both
    values.  Unlike [mvp_bx], the switch is read at [ue = None] too, so
    [mvp_key_ue] may change (from [Some _] to [None]); it is read only by
    proofs. *)
Section YxMono.
Context {orc : mvp_orc} {ft : mvp_ftab} (h : mvp_hxf).
Abbreviation h0 := (mvp_yx_set false h).
Abbreviation h1 := (mvp_yx_set true h).

Lemma mvp_s2_arg_mb_yx ue D target md caps ui a p :
  mvp_s2_arg_mb (hxf := h1) ue D target md caps ui a p = mvp_s2_arg_mb (hxf := h0) ue D target md caps ui a p.
Proof.
  rw /mvp_s2_arg_mb. change (@mvp_ssw h1) with (@mvp_ssw h0). change (@mvp_ox h1) with (@mvp_ox h0). reflexivity.
Qed.

Lemma mvp_arg_r14_capb_yx ue D target md kn caps ui a p :
  mvp_arg_r14_capb (hxf := h1) ue D target md kn caps ui a p = mvp_arg_r14_capb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_arg_r14_capb /mvp_arg_r10_capb /mvp_arg_s5_capb /mvp_copyref_arg_mb /mvp_lamcopyref_arg_mb
    /mvp_ccopyref_arg_mb /mvp_lamccopyref_arg_mb.
  rw (mvp_compile_kx h1 h0 D kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.

Lemma mvp_beta_alt_yx ue Σ target md kn caps k cmd :
  mvp_beta_alt (hxf := h1) ue Σ target md kn caps k cmd = mvp_beta_alt (hxf := h0) ue Σ target md kn caps k cmd.
Proof.
  rw /mvp_beta_alt /mvp_beta_alt_r26 /mvp_beta_alt_r10 /mvp_beta_copyb /mvp_beta_ccopyb /mvp_beta_lccopyb /mvp_beta_lcupb
    /mvp_beta_redcb /mvp_beta_redccb /mvp_beta_redlcb /mvp_beta_redlc_indb.
  rw (mvp_compile_kx h1 h0 Σ kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.

Lemma mvp_copies_recb_yx Σ kn target md :
  mvp_copies_recb (hxf := h1) Σ kn target md = mvp_copies_recb (hxf := h0) Σ kn target md.
Proof.
  rw /mvp_copies_recb (mvp_originals_kx h1 h0 Σ kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) (mvp_copies_kx h1 h0 Σ kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  reflexivity.
Qed.

Lemma mvp_upcopy_arg_mb_yx ue D target md kn caps ui a p :
  mvp_upcopy_arg_mb (hxf := h1) ue D target md kn caps ui a p = mvp_upcopy_arg_mb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_upcopy_arg_mb /mvp_ccopyref_arg_mb.
  rw (mvp_compile_kx h1 h0 D kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.

(** Run 49: outside this lemma the class is kept opaque for the tactic
    engine, so that a failed conversion between the two flag records (as in
    [try exact id]) does not unfold it down to the compiled target. *)
#[local] Transparent mvp_lamupc_arg_mb.
Lemma mvp_lamupc_arg_mb_yx ue D target md kn caps ui a p :
  mvp_lamupc_arg_mb (hxf := h1) ue D target md kn caps ui a p = mvp_lamupc_arg_mb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_lamupc_arg_mb /mvp_lamccopyref_arg_mb.
  rw (mvp_compile_kx h1 h0 D kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.
#[local] Opaque mvp_lamupc_arg_mb.
Lemma mvp_lamupx_arg_mb_yx ue D target md kn caps ui a p :
  mvp_lamupx_arg_mb (hxf := h1) ue D target md kn caps ui a p = mvp_lamupx_arg_mb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_lamupx_arg_mb.
  rw (mvp_compile_kx h1 h0 D kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.


Lemma mvp_arg_capb_yx ue D target md kn caps ui a p :
  mvp_arg_capb (hxf := h1) ue D target md kn caps ui a p = mvp_arg_capb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_arg_capb.
  rw mvp_arg_r14_capb_yx.
  change (mvp_hole_x_mb (hxf := h1) D target md caps ui a p) with (mvp_hole_x_mb (hxf := h0) D target md caps ui a p).
  rw (mvp_s2_arg_mb_yx _ _ _ _ _ _ _ _).
  change (@mvp_lx h1) with (@mvp_lx h0). rw mvp_upcopy_arg_mb_yx.
  change (@mvp_ox h1) with (@mvp_ox h0). change (@mvp_px h1) with (@mvp_px h0).
  change (@mvp_tx h1) with (@mvp_tx h0). change (@mvp_dx h1) with (@mvp_dx h0).
  change (@mvp_gx h1) with (@mvp_gx h0). rw mvp_lamupc_arg_mb_yx.
  change (@mvp_ax h1) with (@mvp_ax h0). rw mvp_lamupx_arg_mb_yx.
  reflexivity.
Qed.

Lemma mvp_args_r11_capb_yx ue D target md kn caps k cmd :
  mvp_args_r11_capb (hxf := h1) ue D target md kn caps k cmd = mvp_args_r11_capb (hxf := h0) ue D target md kn caps k cmd.
Proof.
  rw /mvp_args_r11_capb. change (@mvp_wx h1) with (@mvp_wx h0). try change (mvp_cap_tel_wb (hxf := h1)) with (mvp_cap_tel_wb (hxf := h0)).
  have e := forallb2_ext_px (mvp_arg_capb (hxf := h1) ue D target md kn caps k.1.2)
    (mvp_arg_capb (hxf := h0) ue D target md kn caps k.1.2) (mvp_arg_capb_yx ue D target md kn caps k.1.2)
    k.2 (List.rev cmd.(ind_params)).
  exact (f_equal2 andb e eq_refl).
Qed.

Lemma mvp_dargs_go_yx ue D target md kn caps ui : forall args prev safe ps,
  mvp_dargs_go (hxf := h1) ue D target md kn caps ui prev safe args ps =
  mvp_dargs_go (hxf := h0) ue D target md kn caps ui prev safe args ps.
Proof.
  induction args as [|a args IH]; intros prev safe [|p ps]; cbn [mvp_dargs_go]; [reflexivity|reflexivity|reflexivity|].
  change (@mvp_nx h1) with (@mvp_nx h0). rw mvp_arg_capb_yx.
  rw IH. reflexivity.
Qed.

Lemma mvp_args_capb_yx ue D target md kn caps k cmd :
  mvp_args_capb (hxf := h1) ue D target md kn caps k cmd = mvp_args_capb (hxf := h0) ue D target md kn caps k cmd.
Proof.
  rw /mvp_args_capb /mvp_dargs_capb mvp_args_r11_capb_yx mvp_dargs_go_yx. reflexivity.
Qed.

Lemma mvp_container_capb_atl_yx ue Σ kn k cmd target md :
  mvp_container_capb_atl (hxf := h0) ue Σ kn k cmd target md = true ->
  mvp_container_capb_atl (hxf := h1) ue Σ kn k cmd target md = true.
Proof.
  rw /mvp_container_capb_atl. cbv zeta.
  rw (mvp_key_caps_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  rw mvp_beta_alt_yx. change (@mvp_wx h1) with (@mvp_wx h0). try change (mvp_cap_tel_wb (hxf := h1)) with (mvp_cap_tel_wb (hxf := h0)).
  rw mvp_args_capb_yx.
  change (@mvp_yx h0) with false. change (@mvp_yx h1) with true. change (@mvp_bx h1) with (@mvp_bx h0).
  destruct (closedu_instance 0 k.1.2); [|discriminate].
  destruct (mvp_args_capb (hxf := h0) ue Σ target md kn _ k cmd); [|discriminate].
  destruct (mvp_ctors_allb cmd (mvp_rec_fields_okb k.1.1 cmd 0)); [|discriminate].
  destruct (mvp_ctors_allb cmd (mvp_rec_sorts_okb k.1.1 cmd 0)); [|discriminate].
  destruct (mvp_lead_yb false Σ k.1.1 cmd) eqn:el; [|discriminate].
  rw (mvp_lead_yb_mono Σ k.1.1 cmd el).
  destruct (mvp_copy_indices_wb _ _ _ _ _ _); [|discriminate].
  destruct (mvp_beta_key_okb_y ue Σ target md false _ _ _ _ _ _) eqn:eb.
  - rw (mvp_beta_key_okb_y_mono ue Σ target md _ _ _ _ _ _ eb). exact id.
  - destruct (mvp_beta_key_okb_y ue Σ target md true _ _ _ _ _ _); [intros _; reflexivity|].
    destruct (@mvp_bx h0); [|exact id]. exact (mvp_beta_key_okb_wyl_mono ue Σ target md _ _ _ _ _ _).
Qed.

Lemma mvp_container_capb_yx Σ kn k cmd target md :
  mvp_container_capb (hxf := h0) Σ kn k cmd target md = true -> mvp_container_capb (hxf := h1) Σ kn k cmd target md = true.
Proof.
  rw /mvp_container_capb.
  destruct (mvp_container_capb_atl (hxf := h0) None Σ kn k cmd target md) eqn:e0.
  - rw (mvp_container_capb_atl_yx _ _ _ _ _ _ _ e0). reflexivity.
  - destruct (mvp_container_capb_atl (hxf := h1) None Σ kn k cmd target md); [reflexivity|].
    exact (mvp_container_capb_atl_yx _ _ _ _ _ _ _).
Qed.

Lemma mvp_copy_capb_yx Σ kn target md :
  mvp_copy_capb (hxf := h0) Σ kn target md = true -> mvp_copy_capb (hxf := h1) Σ kn target md = true.
Proof.
  rw /mvp_copy_capb.
  rw (mvp_keys_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  rw mvp_copies_recb_yx.
  rw (mvp_caps_closedb_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  move=> /andP [/andP [hk ->] ->]. rw andb_true_r andb_true_r.
  apply forallb_forall. intros k hin. move: (proj1 (forallb_forall _ _) hk k hin).
  destruct (mvp_container Σ k) as [cmd|]; [|exact id]. exact (mvp_container_capb_yx _ _ _ _ _ _).
Qed.

Lemma mvp_s2_keys_okb_yx Σ kn target md :
  mvp_s2_keys_okb (hxf := h1) Σ kn target md = mvp_s2_keys_okb (hxf := h0) Σ kn target md.
Proof. by rw (mvp_s2_keys_okb_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Lemma mvp_tbl_fok_yx Σ target md kn :
  mvp_tbl_fok (hxf := h1) Σ target md kn = mvp_tbl_fok (hxf := h0) Σ target md kn.
Proof. rw /mvp_tbl_fok (mvp_key_caps_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) (mvp_keys_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity. Qed.
End YxMono.

(** ** Run 55: the capture checks are monotone in the twentieth switch
    [mvp_ax].  It is read by the eighth arm of the argument check
    ([mvp_lamupx_arg_mb], the run 51 class, after the seventh arm failed)
    and by the domain test [mvp_beta_aok] of the β-field checks
    ([mvp_wfu 0] after [mvp_wfc 0] failed).  Both are lazy widenings. *)
Section AxMono.
Context {orc : mvp_orc} {ft : mvp_ftab} (h : mvp_hxf).
Abbreviation h0 := (mvp_ax_set false h).
Abbreviation h1 := (mvp_ax_set true h).

Lemma mvp_s2_arg_mb_ax ue D target md caps ui a p :
  mvp_s2_arg_mb (hxf := h1) ue D target md caps ui a p = mvp_s2_arg_mb (hxf := h0) ue D target md caps ui a p.
Proof.
  rw /mvp_s2_arg_mb. change (@mvp_ssw h1) with (@mvp_ssw h0). change (@mvp_ox h1) with (@mvp_ox h0). reflexivity.
Qed.

Lemma mvp_arg_r14_capb_ax ue D target md kn caps ui a p :
  mvp_arg_r14_capb (hxf := h1) ue D target md kn caps ui a p = mvp_arg_r14_capb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_arg_r14_capb /mvp_arg_r10_capb /mvp_arg_s5_capb /mvp_copyref_arg_mb /mvp_lamcopyref_arg_mb
    /mvp_ccopyref_arg_mb /mvp_lamccopyref_arg_mb.
  rw (mvp_compile_kx h1 h0 D kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.

Lemma mvp_beta_alt_ax ue Σ target md kn caps k cmd :
  mvp_beta_alt (hxf := h1) ue Σ target md kn caps k cmd = mvp_beta_alt (hxf := h0) ue Σ target md kn caps k cmd.
Proof.
  rw /mvp_beta_alt /mvp_beta_alt_r26 /mvp_beta_alt_r10 /mvp_beta_copyb /mvp_beta_ccopyb /mvp_beta_lccopyb /mvp_beta_lcupb
    /mvp_beta_redcb /mvp_beta_redccb /mvp_beta_redlcb /mvp_beta_redlc_indb.
  rw (mvp_compile_kx h1 h0 Σ kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.

Lemma mvp_copies_recb_ax Σ kn target md :
  mvp_copies_recb (hxf := h1) Σ kn target md = mvp_copies_recb (hxf := h0) Σ kn target md.
Proof.
  rw /mvp_copies_recb (mvp_originals_kx h1 h0 Σ kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) (mvp_copies_kx h1 h0 Σ kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  reflexivity.
Qed.

Lemma mvp_upcopy_arg_mb_ax ue D target md kn caps ui a p :
  mvp_upcopy_arg_mb (hxf := h1) ue D target md kn caps ui a p = mvp_upcopy_arg_mb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_upcopy_arg_mb /mvp_ccopyref_arg_mb.
  rw (mvp_compile_kx h1 h0 D kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.

#[local] Transparent mvp_lamupc_arg_mb.
Lemma mvp_lamupc_arg_mb_ax ue D target md kn caps ui a p :
  mvp_lamupc_arg_mb (hxf := h1) ue D target md kn caps ui a p = mvp_lamupc_arg_mb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_lamupc_arg_mb /mvp_lamccopyref_arg_mb.
  rw (mvp_compile_kx h1 h0 D kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.
#[local] Opaque mvp_lamupc_arg_mb.

Lemma mvp_lamupx_arg_mb_ax ue D target md kn caps ui a p :
  mvp_lamupx_arg_mb (hxf := h1) ue D target md kn caps ui a p = mvp_lamupx_arg_mb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_lamupx_arg_mb.
  rw (mvp_compile_kx h1 h0 D kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.

Lemma mvp_arg_capb_ax ue D target md kn caps ui a p :
  mvp_arg_capb (hxf := h0) ue D target md kn caps ui a p = true -> mvp_arg_capb (hxf := h1) ue D target md kn caps ui a p = true.
Proof.
  rw !mvp_arg_capb_orb.
  rw mvp_arg_r14_capb_ax.
  change (mvp_hole_x_mb (hxf := h1) D target md caps ui a p) with (mvp_hole_x_mb (hxf := h0) D target md caps ui a p).
  rw (mvp_s2_arg_mb_ax _ _ _ _ _ _ _ _).
  change (@mvp_lx h1) with (@mvp_lx h0). rw mvp_upcopy_arg_mb_ax.
  change (@mvp_ox h1) with (@mvp_ox h0). change (@mvp_px h1) with (@mvp_px h0).
  change (@mvp_tx h1) with (@mvp_tx h0). change (@mvp_dx h1) with (@mvp_dx h0).
  change (@mvp_gx h1) with (@mvp_gx h0). rw mvp_lamupc_arg_mb_ax mvp_lamupx_arg_mb_ax.
  change (@mvp_ax h0) with false. rw andb_false_l orb_false_r. move=> ->. reflexivity.
Qed.

Lemma mvp_args_r11_capb_ax ue D target md kn caps k cmd :
  mvp_args_r11_capb (hxf := h0) ue D target md kn caps k cmd = true -> mvp_args_r11_capb (hxf := h1) ue D target md kn caps k cmd = true.
Proof.
  rw /mvp_args_r11_capb. change (@mvp_wx h1) with (@mvp_wx h0). try change (mvp_cap_tel_wb (hxf := h1)) with (mvp_cap_tel_wb (hxf := h0)). move=> /andP [ha ->].
  rw (forallb2_mono_ox _ _ (mvp_arg_capb_ax ue D target md kn caps k.1.2) _ _ ha). reflexivity.
Qed.

Lemma mvp_dargs_go_ax ue D target md kn caps ui : forall args prev safe ps,
  mvp_dargs_go (hxf := h0) ue D target md kn caps ui prev safe args ps = true ->
  mvp_dargs_go (hxf := h1) ue D target md kn caps ui prev safe args ps = true.
Proof.
  induction args as [|a args IH]; intros prev safe [|p ps]; cbn [mvp_dargs_go]; [exact id|exact id|exact id|].
  change (@mvp_nx h1) with (@mvp_nx h0).
  move=> /andP [/andP [/andP [-> ->] ha] hr]. rw (mvp_arg_capb_ax _ _ _ _ _ _ _ _ _ ha).
  rw (IH _ _ _ hr). reflexivity.
Qed.

Lemma mvp_args_capb_ax ue D target md kn caps k cmd :
  mvp_args_capb (hxf := h0) ue D target md kn caps k cmd = true -> mvp_args_capb (hxf := h1) ue D target md kn caps k cmd = true.
Proof.
  rw /mvp_args_capb /mvp_dargs_capb. move=> /orP [hr|/andP [hd hw]].
  - rw (mvp_args_r11_capb_ax _ _ _ _ _ _ _ _ hr). reflexivity.
  - rw (mvp_dargs_go_ax _ _ _ _ _ _ _ _ _ _ _ hd). change (@mvp_wx h1) with (@mvp_wx h0). try change (mvp_cap_tel_wb (hxf := h1)) with (mvp_cap_tel_wb (hxf := h0)). rw hw. apply orb_true_r.
Qed.

(** The β side does not read [mvp_ax] (run 55: the [mvp_wfu] domain test of
    [mvp_beta_aok] is a flag-free proved widening). *)

Lemma mvp_container_capb_atl_ax ue Σ kn k cmd target md :
  mvp_container_capb_atl (hxf := h0) ue Σ kn k cmd target md = true ->
  mvp_container_capb_atl (hxf := h1) ue Σ kn k cmd target md = true.
Proof.
  rw /mvp_container_capb_atl. cbv zeta.
  rw (mvp_key_caps_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  rw mvp_beta_alt_ax. change (@mvp_wx h1) with (@mvp_wx h0). try change (mvp_cap_tel_wb (hxf := h1)) with (mvp_cap_tel_wb (hxf := h0)).
  change (@mvp_yx h1) with (@mvp_yx h0). change (@mvp_bx h1) with (@mvp_bx h0).
  destruct (closedu_instance 0 k.1.2); [|discriminate].
  destruct (mvp_args_capb (hxf := h0) ue Σ target md kn _ k cmd) eqn:ha; [|discriminate].
  rw (mvp_args_capb_ax _ _ _ _ _ _ _ _ ha).
  exact id.
Qed.

Lemma mvp_container_capb_ax Σ kn k cmd target md :
  mvp_container_capb (hxf := h0) Σ kn k cmd target md = true -> mvp_container_capb (hxf := h1) Σ kn k cmd target md = true.
Proof.
  rw /mvp_container_capb.
  destruct (mvp_container_capb_atl (hxf := h0) None Σ kn k cmd target md) eqn:e0.
  - rw (mvp_container_capb_atl_ax _ _ _ _ _ _ _ e0). reflexivity.
  - destruct (mvp_container_capb_atl (hxf := h1) None Σ kn k cmd target md); [reflexivity|].
    exact (mvp_container_capb_atl_ax _ _ _ _ _ _ _).
Qed.

Lemma mvp_copy_capb_ax Σ kn target md :
  mvp_copy_capb (hxf := h0) Σ kn target md = true -> mvp_copy_capb (hxf := h1) Σ kn target md = true.
Proof.
  rw /mvp_copy_capb.
  rw (mvp_keys_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  rw mvp_copies_recb_ax.
  rw (mvp_caps_closedb_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  move=> /andP [/andP [hk ->] ->]. rw andb_true_r andb_true_r.
  apply forallb_forall. intros k hin. move: (proj1 (forallb_forall _ _) hk k hin).
  destruct (mvp_container Σ k) as [cmd|]; [|exact id]. exact (mvp_container_capb_ax _ _ _ _ _ _).
Qed.

Lemma mvp_s2_keys_okb_ax Σ kn target md :
  mvp_s2_keys_okb (hxf := h1) Σ kn target md = mvp_s2_keys_okb (hxf := h0) Σ kn target md.
Proof. by rw (mvp_s2_keys_okb_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Lemma mvp_tbl_fok_ax Σ target md kn :
  mvp_tbl_fok (hxf := h1) Σ target md kn = mvp_tbl_fok (hxf := h0) Σ target md kn.
Proof. rw /mvp_tbl_fok (mvp_key_caps_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) (mvp_keys_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity. Qed.
End AxMono.

(** ** Run 58: the capture checks are monotone in the twenty-first switch
    [mvp_fx].  Its only reader is the late-field test [mvp_copy_late_lt] of
    the third β arm [mvp_beta_key_okb_wyl] (a lazy widening: the run 18
    test, then the leading-context test [mvp_copy_late_field1b]); the
    compiler and every other check do not read it. *)
Section FxMono.
Context {orc : mvp_orc} {ft : mvp_ftab} (h : mvp_hxf).
Abbreviation h0 := (mvp_fx_set false h).
Abbreviation h1 := (mvp_fx_set true h).

Lemma mvp_s2_arg_mb_fx ue D target md caps ui a p :
  mvp_s2_arg_mb (hxf := h1) ue D target md caps ui a p = mvp_s2_arg_mb (hxf := h0) ue D target md caps ui a p.
Proof.
  rw /mvp_s2_arg_mb. change (@mvp_ssw h1) with (@mvp_ssw h0). change (@mvp_ox h1) with (@mvp_ox h0). reflexivity.
Qed.

Lemma mvp_arg_r14_capb_fx ue D target md kn caps ui a p :
  mvp_arg_r14_capb (hxf := h1) ue D target md kn caps ui a p = mvp_arg_r14_capb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_arg_r14_capb /mvp_arg_r10_capb /mvp_arg_s5_capb /mvp_copyref_arg_mb /mvp_lamcopyref_arg_mb
    /mvp_ccopyref_arg_mb /mvp_lamccopyref_arg_mb.
  rw (mvp_compile_kx h1 h0 D kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.

Lemma mvp_beta_alt_fx ue Σ target md kn caps k cmd :
  mvp_beta_alt (hxf := h1) ue Σ target md kn caps k cmd = mvp_beta_alt (hxf := h0) ue Σ target md kn caps k cmd.
Proof.
  rw /mvp_beta_alt /mvp_beta_alt_r26 /mvp_beta_alt_r10 /mvp_beta_copyb /mvp_beta_ccopyb /mvp_beta_lccopyb /mvp_beta_lcupb
    /mvp_beta_redcb /mvp_beta_redccb /mvp_beta_redlcb /mvp_beta_redlc_indb.
  rw (mvp_compile_kx h1 h0 Σ kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.

Lemma mvp_copies_recb_fx Σ kn target md :
  mvp_copies_recb (hxf := h1) Σ kn target md = mvp_copies_recb (hxf := h0) Σ kn target md.
Proof.
  rw /mvp_copies_recb (mvp_originals_kx h1 h0 Σ kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) (mvp_copies_kx h1 h0 Σ kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  reflexivity.
Qed.

Lemma mvp_upcopy_arg_mb_fx ue D target md kn caps ui a p :
  mvp_upcopy_arg_mb (hxf := h1) ue D target md kn caps ui a p = mvp_upcopy_arg_mb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_upcopy_arg_mb /mvp_ccopyref_arg_mb.
  rw (mvp_compile_kx h1 h0 D kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.

#[local] Transparent mvp_lamupc_arg_mb.
Lemma mvp_lamupc_arg_mb_fx ue D target md kn caps ui a p :
  mvp_lamupc_arg_mb (hxf := h1) ue D target md kn caps ui a p = mvp_lamupc_arg_mb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_lamupc_arg_mb /mvp_lamccopyref_arg_mb.
  rw (mvp_compile_kx h1 h0 D kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.
#[local] Opaque mvp_lamupc_arg_mb.

Lemma mvp_lamupx_arg_mb_fx ue D target md kn caps ui a p :
  mvp_lamupx_arg_mb (hxf := h1) ue D target md kn caps ui a p = mvp_lamupx_arg_mb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_lamupx_arg_mb.
  rw (mvp_compile_kx h1 h0 D kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.

Lemma mvp_arg_capb_fx ue D target md kn caps ui a p :
  mvp_arg_capb (hxf := h1) ue D target md kn caps ui a p = mvp_arg_capb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw !mvp_arg_capb_orb.
  rw mvp_arg_r14_capb_fx.
  change (mvp_hole_x_mb (hxf := h1) D target md caps ui a p) with (mvp_hole_x_mb (hxf := h0) D target md caps ui a p).
  rw (mvp_s2_arg_mb_fx _ _ _ _ _ _ _ _).
  change (@mvp_lx h1) with (@mvp_lx h0). rw mvp_upcopy_arg_mb_fx.
  change (@mvp_ox h1) with (@mvp_ox h0). change (@mvp_px h1) with (@mvp_px h0).
  change (@mvp_tx h1) with (@mvp_tx h0). change (@mvp_dx h1) with (@mvp_dx h0).
  change (@mvp_gx h1) with (@mvp_gx h0). rw mvp_lamupc_arg_mb_fx mvp_lamupx_arg_mb_fx.
  change (@mvp_ax h1) with (@mvp_ax h0). reflexivity.
Qed.

Lemma mvp_args_r11_capb_fx ue D target md kn caps k cmd :
  mvp_args_r11_capb (hxf := h0) ue D target md kn caps k cmd = true -> mvp_args_r11_capb (hxf := h1) ue D target md kn caps k cmd = true.
Proof.
  rw /mvp_args_r11_capb. change (@mvp_wx h1) with (@mvp_wx h0). try change (mvp_cap_tel_wb (hxf := h1)) with (mvp_cap_tel_wb (hxf := h0)). move=> /andP [ha ->].
  rw (forallb2_mono_ox _ _ (fun a p e => eq_trans (mvp_arg_capb_fx ue D target md kn caps k.1.2 a p) e) _ _ ha). reflexivity.
Qed.

Lemma mvp_dargs_go_fx ue D target md kn caps ui : forall args prev safe ps,
  mvp_dargs_go (hxf := h0) ue D target md kn caps ui prev safe args ps = true ->
  mvp_dargs_go (hxf := h1) ue D target md kn caps ui prev safe args ps = true.
Proof.
  induction args as [|a args IH]; intros prev safe [|p ps]; cbn [mvp_dargs_go]; [exact id|exact id|exact id|].
  change (@mvp_nx h1) with (@mvp_nx h0). rw mvp_arg_capb_fx.
  move=> /andP [h1' hr]. rw h1' (IH _ _ _ hr). reflexivity.
Qed.

Lemma mvp_args_capb_fx ue D target md kn caps k cmd :
  mvp_args_capb (hxf := h0) ue D target md kn caps k cmd = true -> mvp_args_capb (hxf := h1) ue D target md kn caps k cmd = true.
Proof.
  rw /mvp_args_capb /mvp_dargs_capb. move=> /orP [hr|/andP [hd hw]].
  - rw (mvp_args_r11_capb_fx _ _ _ _ _ _ _ _ hr). reflexivity.
  - rw (mvp_dargs_go_fx _ _ _ _ _ _ _ _ _ _ _ hd). change (@mvp_wx h1) with (@mvp_wx h0). try change (mvp_cap_tel_wb (hxf := h1)) with (mvp_cap_tel_wb (hxf := h0)). rw hw. apply orb_true_r.
Qed.

(** The β side: [mvp_fx] is read only by the late-field test. *)
Lemma mvp_copy_late_lt_fx ue Σ target cmd k A q d :
  mvp_copy_late_lt (hxf := h0) ue Σ target cmd k A q d -> mvp_copy_late_lt (hxf := h1) ue Σ target cmd k A q d.
Proof.
  rw {1}/mvp_copy_late_lt. change (@mvp_fx h0) with false. cbv iota.
  exact (mvp_copy_late_lt_of (hxf := h1) ue Σ target cmd k A q d).
Qed.

Lemma mvp_beta_key_okb_wyl_fx ue Σ target md yx alt fd m cd k cmd :
  mvp_beta_key_okb_wyl (hxf := h0) ue Σ target md yx alt fd m cd k cmd ->
  mvp_beta_key_okb_wyl (hxf := h1) ue Σ target md yx alt fd m cd k cmd.
Proof.
  rw /mvp_beta_key_okb_wyl. move=> /andP [ha hi]. apply/andP; split; [|exact hi].
  apply/(mvp_ctors_allb_spec cmd _) => bc c hb hc.
  have hA := proj1 (mvp_ctors_allb_spec cmd _) ha bc c hb hc. cbv beta in hA |- *.
  exact (mvp_beta_fieldsb_wl_mono ue Σ target md _ _ (mvp_copy_late_lt_fx ue Σ target cmd k _) _ _ _ _ _ _ _ _ hA).
Qed.

Lemma mvp_container_capb_atl_fx ue Σ kn k cmd target md :
  mvp_container_capb_atl (hxf := h0) ue Σ kn k cmd target md = true ->
  mvp_container_capb_atl (hxf := h1) ue Σ kn k cmd target md = true.
Proof.
  rw /mvp_container_capb_atl. cbv zeta.
  rw (mvp_key_caps_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  rw mvp_beta_alt_fx. change (@mvp_wx h1) with (@mvp_wx h0). try change (mvp_cap_tel_wb (hxf := h1)) with (mvp_cap_tel_wb (hxf := h0)).
  change (@mvp_yx h1) with (@mvp_yx h0). change (@mvp_bx h1) with (@mvp_bx h0).
  destruct (closedu_instance 0 k.1.2); [|discriminate].
  destruct (mvp_args_capb (hxf := h0) ue Σ target md kn _ k cmd) eqn:ha; [|discriminate].
  rw (mvp_args_capb_fx _ _ _ _ _ _ _ _ ha).
  destruct (mvp_ctors_allb cmd (mvp_rec_fields_okb k.1.1 cmd 0)); [|discriminate].
  destruct (mvp_ctors_allb cmd (mvp_rec_sorts_okb k.1.1 cmd 0)); [|discriminate].
  destruct (mvp_lead_yb _ _ _ _); [|discriminate].
  destruct (mvp_copy_indices_wb _ _ _ _ _ _); [|discriminate].
  destruct (mvp_beta_key_okb_y _ _ _ _ _ _ _ _ _ _ _); [exact id|].
  destruct (@mvp_bx h0); [|exact id]. exact (mvp_beta_key_okb_wyl_fx _ _ _ _ _ _ _ _ _ _ _).
Qed.

Lemma mvp_container_capb_fx Σ kn k cmd target md :
  mvp_container_capb (hxf := h0) Σ kn k cmd target md = true -> mvp_container_capb (hxf := h1) Σ kn k cmd target md = true.
Proof.
  rw /mvp_container_capb.
  destruct (mvp_container_capb_atl (hxf := h0) None Σ kn k cmd target md) eqn:e0.
  - rw (mvp_container_capb_atl_fx _ _ _ _ _ _ _ e0). reflexivity.
  - destruct (mvp_container_capb_atl (hxf := h1) None Σ kn k cmd target md); [reflexivity|].
    exact (mvp_container_capb_atl_fx _ _ _ _ _ _ _).
Qed.

Lemma mvp_copy_capb_fx Σ kn target md :
  mvp_copy_capb (hxf := h0) Σ kn target md = true -> mvp_copy_capb (hxf := h1) Σ kn target md = true.
Proof.
  rw /mvp_copy_capb.
  rw (mvp_keys_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  rw mvp_copies_recb_fx.
  rw (mvp_caps_closedb_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  move=> /andP [/andP [hk ->] ->]. rw andb_true_r andb_true_r.
  apply forallb_forall. intros k hin. move: (proj1 (forallb_forall _ _) hk k hin).
  destruct (mvp_container Σ k) as [cmd|]; [|exact id]. exact (mvp_container_capb_fx _ _ _ _ _ _).
Qed.

Lemma mvp_s2_keys_okb_fx Σ kn target md :
  mvp_s2_keys_okb (hxf := h1) Σ kn target md = mvp_s2_keys_okb (hxf := h0) Σ kn target md.
Proof. by rw (mvp_s2_keys_okb_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Lemma mvp_tbl_fok_fx Σ target md kn :
  mvp_tbl_fok (hxf := h1) Σ target md kn = mvp_tbl_fok (hxf := h0) Σ target md kn.
Proof. rw /mvp_tbl_fok (mvp_key_caps_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) (mvp_keys_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity. Qed.
End FxMono.

(** ** Run 45 (D2): the copy-side checks are monotone in the switch [mvp_dx]

    The fifteenth switch [mvp_dx] ([NestedMvpIContainer.v]) is read by the
    order check [mvp_order_capb] of the capture gate (the conversion-aware
    late and lead checks, [mvp_late_fieldb_d] and [mvp_orig_lead_dvb] of
    NestedMvpTarget.v) and, on the copy side, only by the last arm of the
    key-argument dispatcher [mvp_arg_capb] ([mvp_clamn_arg_db]: the open
    argument class at the extended oracle, tried after the telescope
    class).  This part is the counterpart of Section [TxMono] of NestedMvpOxMono.v for that
    switch: the copy-side checks are monotone, and equal at [ue = None]
    (the open argument class refuses there, [mvp_clamn_arg_db_none]), in
    the form the generic [HxMonoEnv] of ModelNestedEnv.v expects
    ([mvp_copy_capb_dx]).  The monotonicity of [mvp_order_capb] itself is
    in ModelNestedEnv.v (Section [DxMonoEnv]). *)

Section DxMono.
Context {orc : mvp_orc} {ft : mvp_ftab} (h : mvp_hxf).
Abbreviation h0 := (mvp_dx_set false h).
Abbreviation h1 := (mvp_dx_set true h).

Lemma mvp_s2_arg_mb_dx ue D target md caps ui a p :
  mvp_s2_arg_mb (hxf := h1) ue D target md caps ui a p = mvp_s2_arg_mb (hxf := h0) ue D target md caps ui a p.
Proof.
  rw /mvp_s2_arg_mb. change (@mvp_ssw h1) with (@mvp_ssw h0). change (@mvp_ox h1) with (@mvp_ox h0). reflexivity.
Qed.

Lemma mvp_arg_r14_capb_dx ue D target md kn caps ui a p :
  mvp_arg_r14_capb (hxf := h1) ue D target md kn caps ui a p = mvp_arg_r14_capb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_arg_r14_capb /mvp_arg_r10_capb /mvp_arg_s5_capb /mvp_copyref_arg_mb /mvp_lamcopyref_arg_mb
    /mvp_ccopyref_arg_mb /mvp_lamccopyref_arg_mb.
  rw (mvp_compile_kx h1 h0 D kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.

Lemma mvp_beta_alt_dx ue Σ target md kn caps k cmd :
  mvp_beta_alt (hxf := h1) ue Σ target md kn caps k cmd = mvp_beta_alt (hxf := h0) ue Σ target md kn caps k cmd.
Proof.
  rw /mvp_beta_alt /mvp_beta_alt_r26 /mvp_beta_alt_r10 /mvp_beta_copyb /mvp_beta_ccopyb /mvp_beta_lccopyb /mvp_beta_lcupb
    /mvp_beta_redcb /mvp_beta_redccb /mvp_beta_redlcb /mvp_beta_redlc_indb.
  rw (mvp_compile_kx h1 h0 Σ kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.

Lemma mvp_copies_recb_dx Σ kn target md :
  mvp_copies_recb (hxf := h1) Σ kn target md = mvp_copies_recb (hxf := h0) Σ kn target md.
Proof.
  rw /mvp_copies_recb (mvp_originals_kx h1 h0 Σ kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) (mvp_copies_kx h1 h0 Σ kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  reflexivity.
Qed.

Lemma mvp_upcopy_arg_mb_dx ue D target md kn caps ui a p :
  mvp_upcopy_arg_mb (hxf := h1) ue D target md kn caps ui a p = mvp_upcopy_arg_mb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_upcopy_arg_mb /mvp_ccopyref_arg_mb.
  rw (mvp_compile_kx h1 h0 D kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.

(** Run 49: outside this lemma the class is kept opaque for the tactic
    engine, so that a failed conversion between the two flag records (as in
    [try exact id]) does not unfold it down to the compiled target. *)
#[local] Transparent mvp_lamupc_arg_mb.
Lemma mvp_lamupc_arg_mb_dx ue D target md kn caps ui a p :
  mvp_lamupc_arg_mb (hxf := h1) ue D target md kn caps ui a p = mvp_lamupc_arg_mb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_lamupc_arg_mb /mvp_lamccopyref_arg_mb.
  rw (mvp_compile_kx h1 h0 D kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.
#[local] Opaque mvp_lamupc_arg_mb.
Lemma mvp_lamupx_arg_mb_dx ue D target md kn caps ui a p :
  mvp_lamupx_arg_mb (hxf := h1) ue D target md kn caps ui a p = mvp_lamupx_arg_mb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_lamupx_arg_mb.
  rw (mvp_compile_kx h1 h0 D kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.


Lemma mvp_arg_capb_dx ue D target md kn caps ui a p :
  mvp_arg_capb (hxf := h0) ue D target md kn caps ui a p = true -> mvp_arg_capb (hxf := h1) ue D target md kn caps ui a p = true.
Proof.
  rw /mvp_arg_capb.
  rw mvp_arg_r14_capb_dx.
  destruct (mvp_arg_r14_capb (hxf := h0) ue D target md kn caps ui a p); [reflexivity|].
  change (mvp_hole_x_mb (hxf := h1) D target md caps ui a p) with (mvp_hole_x_mb (hxf := h0) D target md caps ui a p).
  destruct (mvp_hole_x_mb (hxf := h0) D target md caps ui a p); [reflexivity|].
  rw (mvp_s2_arg_mb_dx _ _ _ _ _ _ _ _).
  destruct (mvp_s2_arg_mb (hxf := h0) ue D target md caps ui a p); [reflexivity|].
  change (@mvp_lx h1) with (@mvp_lx h0). rw mvp_upcopy_arg_mb_dx.
  destruct (if @mvp_lx h0 then mvp_upcopy_arg_mb (hxf := h0) ue D target md kn caps ui a p else false);
    [reflexivity|].
  change (@mvp_ox h1) with (@mvp_ox h0). change (@mvp_px h1) with (@mvp_px h0).
  destruct (if @mvp_ox h0 then mvp_open_arg_wb ue D md (@mvp_px h0) caps ui a p else false); [reflexivity|].
  change (@mvp_tx h1) with (@mvp_tx h0). change (@mvp_gx h1) with (@mvp_gx h0). rw mvp_lamupc_arg_mb_dx.
  change (@mvp_ax h1) with (@mvp_ax h0). rw mvp_lamupx_arg_mb_dx.
  destruct (@mvp_tx h0); [|exact id].
  change (@mvp_dx h0) with false. change (@mvp_dx h1) with true.
  destruct (mvp_clamn_arg_db ue D target md false _ caps ui a p) eqn:hd.
  - intros _. rw (mvp_clamn_arg_db_mono_d ue D target md _ caps ui a p hd true). reflexivity.
  - intros hr. destruct (mvp_clamn_arg_db ue D target md true _ caps ui a p); [reflexivity|exact hr].
Qed.

Lemma mvp_arg_capb_dx_none D target md kn caps ui a p :
  mvp_arg_capb (hxf := h1) None D target md kn caps ui a p = mvp_arg_capb (hxf := h0) None D target md kn caps ui a p.
Proof.
  rw /mvp_arg_capb.
  rw mvp_arg_r14_capb_dx.
  change (mvp_hole_x_mb (hxf := h1) D target md caps ui a p) with (mvp_hole_x_mb (hxf := h0) D target md caps ui a p).
  rw (mvp_s2_arg_mb_dx _ _ _ _ _ _ _ _).
  change (@mvp_lx h1) with (@mvp_lx h0). rw mvp_upcopy_arg_mb_dx.
  change (@mvp_ox h1) with (@mvp_ox h0). change (@mvp_px h1) with (@mvp_px h0).
  change (@mvp_tx h1) with (@mvp_tx h0). change (@mvp_gx h1) with (@mvp_gx h0). rw mvp_lamupc_arg_mb_dx.
  change (@mvp_ax h1) with (@mvp_ax h0). rw mvp_lamupx_arg_mb_dx.
  rw (mvp_clamn_arg_db_none None D target md (@mvp_dx h1) _ caps ui a p eq_refl).
  rw (mvp_clamn_arg_db_none None D target md (@mvp_dx h0) _ caps ui a p eq_refl).
  reflexivity.
Qed.

Lemma mvp_args_r11_capb_dx ue D target md kn caps k cmd :
  mvp_args_r11_capb (hxf := h0) ue D target md kn caps k cmd = true -> mvp_args_r11_capb (hxf := h1) ue D target md kn caps k cmd = true.
Proof.
  rw /mvp_args_r11_capb. change (@mvp_wx h1) with (@mvp_wx h0). try change (mvp_cap_tel_wb (hxf := h1)) with (mvp_cap_tel_wb (hxf := h0)). move=> /andP [ha ->].
  rw (forallb2_mono_px _ _ (mvp_arg_capb_dx ue D target md kn caps k.1.2) _ _ ha). reflexivity.
Qed.

Lemma mvp_args_r11_capb_dx_none D target md kn caps k cmd :
  mvp_args_r11_capb (hxf := h1) None D target md kn caps k cmd = mvp_args_r11_capb (hxf := h0) None D target md kn caps k cmd.
Proof.
  rw /mvp_args_r11_capb. change (@mvp_wx h1) with (@mvp_wx h0). try change (mvp_cap_tel_wb (hxf := h1)) with (mvp_cap_tel_wb (hxf := h0)).
  have e := forallb2_ext_px (mvp_arg_capb (hxf := h1) None D target md kn caps k.1.2)
    (mvp_arg_capb (hxf := h0) None D target md kn caps k.1.2) (mvp_arg_capb_dx_none D target md kn caps k.1.2)
    k.2 (List.rev cmd.(ind_params)).
  exact (f_equal2 andb e eq_refl).
Qed.

Lemma mvp_dargs_go_dx ue D target md kn caps ui : forall args prev safe ps,
  mvp_dargs_go (hxf := h0) ue D target md kn caps ui prev safe args ps = true ->
  mvp_dargs_go (hxf := h1) ue D target md kn caps ui prev safe args ps = true.
Proof.
  induction args as [|a args IH]; intros prev safe [|p ps]; cbn [mvp_dargs_go]; [exact id|exact id|exact id|].
  change (@mvp_nx h1) with (@mvp_nx h0).
  move=> /andP [/andP [/andP [-> ->] ha] hr]. rw (mvp_arg_capb_dx _ _ _ _ _ _ _ _ _ ha).
  rw (IH _ _ _ hr). reflexivity.
Qed.

Lemma mvp_dargs_go_dx_none D target md kn caps ui : forall args prev safe ps,
  mvp_dargs_go (hxf := h1) None D target md kn caps ui prev safe args ps =
  mvp_dargs_go (hxf := h0) None D target md kn caps ui prev safe args ps.
Proof.
  induction args as [|a args IH]; intros prev safe [|p ps]; cbn [mvp_dargs_go]; [reflexivity|reflexivity|reflexivity|].
  change (@mvp_nx h1) with (@mvp_nx h0). rw mvp_arg_capb_dx_none.
  rw IH. reflexivity.
Qed.

Lemma mvp_args_capb_dx ue D target md kn caps k cmd :
  mvp_args_capb (hxf := h0) ue D target md kn caps k cmd = true -> mvp_args_capb (hxf := h1) ue D target md kn caps k cmd = true.
Proof.
  rw /mvp_args_capb /mvp_dargs_capb. move=> /orP [hr|/andP [hd hw]].
  - rw (mvp_args_r11_capb_dx _ _ _ _ _ _ _ _ hr). reflexivity.
  - rw (mvp_dargs_go_dx _ _ _ _ _ _ _ _ _ _ _ hd). change (@mvp_wx h1) with (@mvp_wx h0). try change (mvp_cap_tel_wb (hxf := h1)) with (mvp_cap_tel_wb (hxf := h0)). rw hw. apply orb_true_r.
Qed.

Lemma mvp_args_capb_dx_none D target md kn caps k cmd :
  mvp_args_capb (hxf := h1) None D target md kn caps k cmd = mvp_args_capb (hxf := h0) None D target md kn caps k cmd.
Proof.
  rw /mvp_args_capb /mvp_dargs_capb mvp_args_r11_capb_dx_none mvp_dargs_go_dx_none. reflexivity.
Qed.

Lemma mvp_container_capb_atl_dx ue Σ kn k cmd target md :
  mvp_container_capb_atl (hxf := h0) ue Σ kn k cmd target md = true ->
  mvp_container_capb_atl (hxf := h1) ue Σ kn k cmd target md = true.
Proof.
  rw /mvp_container_capb_atl. cbv zeta.
  rw (mvp_key_caps_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  rw mvp_beta_alt_dx. change (@mvp_wx h1) with (@mvp_wx h0). try change (mvp_cap_tel_wb (hxf := h1)) with (mvp_cap_tel_wb (hxf := h0)).
  destruct (closedu_instance 0 k.1.2); [|discriminate].
  destruct (mvp_args_capb (hxf := h0) ue Σ target md kn _ k cmd) eqn:ha; [|discriminate].
  rw (mvp_args_capb_dx _ _ _ _ _ _ _ _ ha). exact id.
Qed.

Lemma mvp_container_capb_atl_dx_none Σ kn k cmd target md :
  mvp_container_capb_atl (hxf := h1) None Σ kn k cmd target md = mvp_container_capb_atl (hxf := h0) None Σ kn k cmd target md.
Proof.
  rw /mvp_container_capb_atl. cbv zeta.
  rw (mvp_key_caps_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  rw mvp_beta_alt_dx. change (@mvp_wx h1) with (@mvp_wx h0). try change (mvp_cap_tel_wb (hxf := h1)) with (mvp_cap_tel_wb (hxf := h0)).
  rw mvp_args_capb_dx_none. reflexivity.
Qed.

Lemma mvp_container_capb_dx Σ kn k cmd target md :
  mvp_container_capb (hxf := h0) Σ kn k cmd target md = true -> mvp_container_capb (hxf := h1) Σ kn k cmd target md = true.
Proof.
  rw /mvp_container_capb mvp_container_capb_atl_dx_none.
  destruct (mvp_container_capb_atl (hxf := h0) None Σ kn k cmd target md); [reflexivity|].
  exact (mvp_container_capb_atl_dx _ _ _ _ _ _ _).
Qed.

Lemma mvp_key_ue_dx Σ kn k cmd target md :
  mvp_key_ue (hxf := h1) Σ kn k cmd target md = mvp_key_ue (hxf := h0) Σ kn k cmd target md.
Proof. rw /mvp_key_ue mvp_container_capb_atl_dx_none. reflexivity. Qed.

Lemma mvp_copy_capb_dx Σ kn target md :
  mvp_copy_capb (hxf := h0) Σ kn target md = true -> mvp_copy_capb (hxf := h1) Σ kn target md = true.
Proof.
  rw /mvp_copy_capb.
  rw (mvp_keys_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  rw mvp_copies_recb_dx.
  rw (mvp_caps_closedb_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  move=> /andP [/andP [hk ->] ->]. rw andb_true_r andb_true_r.
  apply forallb_forall. intros k hin. move: (proj1 (forallb_forall _ _) hk k hin).
  destruct (mvp_container Σ k) as [cmd|]; [|exact id]. exact (mvp_container_capb_dx _ _ _ _ _ _).
Qed.

Lemma mvp_s2_keys_okb_dx Σ kn target md :
  mvp_s2_keys_okb (hxf := h1) Σ kn target md = mvp_s2_keys_okb (hxf := h0) Σ kn target md.
Proof. by rw (mvp_s2_keys_okb_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Lemma mvp_tbl_fok_dx Σ target md kn :
  mvp_tbl_fok (hxf := h1) Σ target md kn = mvp_tbl_fok (hxf := h0) Σ target md kn.
Proof. rw /mvp_tbl_fok (mvp_key_caps_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) (mvp_keys_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity. Qed.
End DxMono.

(** ** Run 46: the copy-side checks do not read the switch [mvp_ex]

    The sixteenth switch [mvp_ex] ([NestedMvpIContainer.v]) is read only by
    the order check [mvp_order_capb] of the capture gate: it adds the entry
    [mvp_cv_d2u] (lower the outer lifts of the inferred type, then the
    extended oracle; NestedMvpConvD.v) to the oracle of the late and lead
    checks ([mvp_late_cve] of NestedMvpTarget.v).  This part is the
    counterpart of NestedMvpDxMono.v for that switch: every copy-side check
    is equal at both values, in the form the generic [HxMonoEnv] of
    ModelNestedEnv.v expects ([mvp_copy_capb_ex]).  The monotonicity of
    [mvp_order_capb] itself is in ModelNestedEnv.v (Section [ExMonoEnv]). *)

Section ExMono.
Context {orc : mvp_orc} {ft : mvp_ftab} (h : mvp_hxf).
Abbreviation h0 := (mvp_ex_set false h).
Abbreviation h1 := (mvp_ex_set true h).

Lemma mvp_s2_arg_mb_ex ue D target md caps ui a p :
  mvp_s2_arg_mb (hxf := h1) ue D target md caps ui a p = mvp_s2_arg_mb (hxf := h0) ue D target md caps ui a p.
Proof.
  rw /mvp_s2_arg_mb. change (@mvp_ssw h1) with (@mvp_ssw h0). change (@mvp_ox h1) with (@mvp_ox h0). reflexivity.
Qed.

Lemma mvp_arg_r14_capb_ex ue D target md kn caps ui a p :
  mvp_arg_r14_capb (hxf := h1) ue D target md kn caps ui a p = mvp_arg_r14_capb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_arg_r14_capb /mvp_arg_r10_capb /mvp_arg_s5_capb /mvp_copyref_arg_mb /mvp_lamcopyref_arg_mb
    /mvp_ccopyref_arg_mb /mvp_lamccopyref_arg_mb.
  rw (mvp_compile_kx h1 h0 D kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.

Lemma mvp_beta_alt_ex ue Σ target md kn caps k cmd :
  mvp_beta_alt (hxf := h1) ue Σ target md kn caps k cmd = mvp_beta_alt (hxf := h0) ue Σ target md kn caps k cmd.
Proof.
  rw /mvp_beta_alt /mvp_beta_alt_r26 /mvp_beta_alt_r10 /mvp_beta_copyb /mvp_beta_ccopyb /mvp_beta_lccopyb /mvp_beta_lcupb
    /mvp_beta_redcb /mvp_beta_redccb /mvp_beta_redlcb /mvp_beta_redlc_indb.
  rw (mvp_compile_kx h1 h0 Σ kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.

Lemma mvp_copies_recb_ex Σ kn target md :
  mvp_copies_recb (hxf := h1) Σ kn target md = mvp_copies_recb (hxf := h0) Σ kn target md.
Proof.
  rw /mvp_copies_recb (mvp_originals_kx h1 h0 Σ kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) (mvp_copies_kx h1 h0 Σ kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  reflexivity.
Qed.

Lemma mvp_upcopy_arg_mb_ex ue D target md kn caps ui a p :
  mvp_upcopy_arg_mb (hxf := h1) ue D target md kn caps ui a p = mvp_upcopy_arg_mb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_upcopy_arg_mb /mvp_ccopyref_arg_mb.
  rw (mvp_compile_kx h1 h0 D kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.

(** Run 49: outside this lemma the class is kept opaque for the tactic
    engine, so that a failed conversion between the two flag records (as in
    [try exact id]) does not unfold it down to the compiled target. *)
#[local] Transparent mvp_lamupc_arg_mb.
Lemma mvp_lamupc_arg_mb_ex ue D target md kn caps ui a p :
  mvp_lamupc_arg_mb (hxf := h1) ue D target md kn caps ui a p = mvp_lamupc_arg_mb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_lamupc_arg_mb /mvp_lamccopyref_arg_mb.
  rw (mvp_compile_kx h1 h0 D kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.
#[local] Opaque mvp_lamupc_arg_mb.
Lemma mvp_lamupx_arg_mb_ex ue D target md kn caps ui a p :
  mvp_lamupx_arg_mb (hxf := h1) ue D target md kn caps ui a p = mvp_lamupx_arg_mb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_lamupx_arg_mb.
  rw (mvp_compile_kx h1 h0 D kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.


Lemma mvp_arg_capb_ex ue D target md kn caps ui a p :
  mvp_arg_capb (hxf := h1) ue D target md kn caps ui a p = mvp_arg_capb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_arg_capb.
  rw mvp_arg_r14_capb_ex.
  change (mvp_hole_x_mb (hxf := h1) D target md caps ui a p) with (mvp_hole_x_mb (hxf := h0) D target md caps ui a p).
  rw (mvp_s2_arg_mb_ex _ _ _ _ _ _ _ _).
  change (@mvp_lx h1) with (@mvp_lx h0). rw mvp_upcopy_arg_mb_ex.
  change (@mvp_ox h1) with (@mvp_ox h0). change (@mvp_px h1) with (@mvp_px h0).
  change (@mvp_tx h1) with (@mvp_tx h0). change (@mvp_dx h1) with (@mvp_dx h0).
  change (@mvp_gx h1) with (@mvp_gx h0). rw mvp_lamupc_arg_mb_ex.
  change (@mvp_ax h1) with (@mvp_ax h0). rw mvp_lamupx_arg_mb_ex.
  reflexivity.
Qed.

Lemma mvp_args_r11_capb_ex ue D target md kn caps k cmd :
  mvp_args_r11_capb (hxf := h1) ue D target md kn caps k cmd = mvp_args_r11_capb (hxf := h0) ue D target md kn caps k cmd.
Proof.
  rw /mvp_args_r11_capb. change (@mvp_wx h1) with (@mvp_wx h0). try change (mvp_cap_tel_wb (hxf := h1)) with (mvp_cap_tel_wb (hxf := h0)).
  have e := forallb2_ext_px (mvp_arg_capb (hxf := h1) ue D target md kn caps k.1.2)
    (mvp_arg_capb (hxf := h0) ue D target md kn caps k.1.2) (mvp_arg_capb_ex ue D target md kn caps k.1.2)
    k.2 (List.rev cmd.(ind_params)).
  exact (f_equal2 andb e eq_refl).
Qed.

Lemma mvp_dargs_go_ex ue D target md kn caps ui : forall args prev safe ps,
  mvp_dargs_go (hxf := h1) ue D target md kn caps ui prev safe args ps =
  mvp_dargs_go (hxf := h0) ue D target md kn caps ui prev safe args ps.
Proof.
  induction args as [|a args IH]; intros prev safe [|p ps]; cbn [mvp_dargs_go]; [reflexivity|reflexivity|reflexivity|].
  change (@mvp_nx h1) with (@mvp_nx h0). rw mvp_arg_capb_ex.
  rw IH. reflexivity.
Qed.

Lemma mvp_args_capb_ex ue D target md kn caps k cmd :
  mvp_args_capb (hxf := h1) ue D target md kn caps k cmd = mvp_args_capb (hxf := h0) ue D target md kn caps k cmd.
Proof.
  rw /mvp_args_capb /mvp_dargs_capb mvp_args_r11_capb_ex mvp_dargs_go_ex. reflexivity.
Qed.

Lemma mvp_container_capb_atl_ex ue Σ kn k cmd target md :
  mvp_container_capb_atl (hxf := h1) ue Σ kn k cmd target md = mvp_container_capb_atl (hxf := h0) ue Σ kn k cmd target md.
Proof.
  rw /mvp_container_capb_atl. cbv zeta.
  rw (mvp_key_caps_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  rw mvp_beta_alt_ex. change (@mvp_wx h1) with (@mvp_wx h0). try change (mvp_cap_tel_wb (hxf := h1)) with (mvp_cap_tel_wb (hxf := h0)).
  rw mvp_args_capb_ex. reflexivity.
Qed.

Lemma mvp_container_capb_ex Σ kn k cmd target md :
  mvp_container_capb (hxf := h1) Σ kn k cmd target md = mvp_container_capb (hxf := h0) Σ kn k cmd target md.
Proof. rw /mvp_container_capb !mvp_container_capb_atl_ex. reflexivity. Qed.

Lemma mvp_key_ue_ex Σ kn k cmd target md :
  mvp_key_ue (hxf := h1) Σ kn k cmd target md = mvp_key_ue (hxf := h0) Σ kn k cmd target md.
Proof. rw /mvp_key_ue mvp_container_capb_atl_ex. reflexivity. Qed.

Lemma mvp_copy_capb_ex Σ kn target md :
  mvp_copy_capb (hxf := h0) Σ kn target md = true -> mvp_copy_capb (hxf := h1) Σ kn target md = true.
Proof.
  rw /mvp_copy_capb.
  rw (mvp_keys_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  rw mvp_copies_recb_ex.
  rw (mvp_caps_closedb_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  move=> /andP [/andP [hk ->] ->]. rw andb_true_r andb_true_r.
  apply forallb_forall. intros k hin. move: (proj1 (forallb_forall _ _) hk k hin).
  destruct (mvp_container Σ k) as [cmd|]; [|exact id]. rw mvp_container_capb_ex. exact id.
Qed.

Lemma mvp_s2_keys_okb_ex Σ kn target md :
  mvp_s2_keys_okb (hxf := h1) Σ kn target md = mvp_s2_keys_okb (hxf := h0) Σ kn target md.
Proof. by rw (mvp_s2_keys_okb_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Lemma mvp_tbl_fok_ex Σ target md kn :
  mvp_tbl_fok (hxf := h1) Σ target md kn = mvp_tbl_fok (hxf := h0) Σ target md kn.
Proof. rw /mvp_tbl_fok (mvp_key_caps_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) (mvp_keys_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity. Qed.
End ExMono.

(** ** Run 47: the copy-side checks do not read the switch [mvp_rx]

    The seventeenth switch [mvp_rx] ([NestedMvpIContainer.v]) is read only
    by the result-index check [mvp_indexed_capb] of the capture gate: at
    [mvp_rx] the instance check of the result indices reads the late oracle
    ([mvp_late_cve] of NestedMvpTarget.v) instead of the gate oracle.  This
    file is the counterpart of NestedMvpExMono.v for that switch: every
    copy-side check is equal at both values, in the form the generic
    [HxMonoEnv] of ModelNestedEnv.v expects ([mvp_copy_capb_rx]).  The
    monotonicity of [mvp_indexed_capb] itself is in ModelNestedEnv.v
    (Section [RxMonoEnv]). *)

Section RxMono.
Context {orc : mvp_orc} {ft : mvp_ftab} (h : mvp_hxf).
Abbreviation h0 := (mvp_rx_set false h).
Abbreviation h1 := (mvp_rx_set true h).

Lemma mvp_s2_arg_mb_rx ue D target md caps ui a p :
  mvp_s2_arg_mb (hxf := h1) ue D target md caps ui a p = mvp_s2_arg_mb (hxf := h0) ue D target md caps ui a p.
Proof.
  rw /mvp_s2_arg_mb. change (@mvp_ssw h1) with (@mvp_ssw h0). change (@mvp_ox h1) with (@mvp_ox h0). reflexivity.
Qed.

Lemma mvp_arg_r14_capb_rx ue D target md kn caps ui a p :
  mvp_arg_r14_capb (hxf := h1) ue D target md kn caps ui a p = mvp_arg_r14_capb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_arg_r14_capb /mvp_arg_r10_capb /mvp_arg_s5_capb /mvp_copyref_arg_mb /mvp_lamcopyref_arg_mb
    /mvp_ccopyref_arg_mb /mvp_lamccopyref_arg_mb.
  rw (mvp_compile_kx h1 h0 D kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.

Lemma mvp_beta_alt_rx ue Σ target md kn caps k cmd :
  mvp_beta_alt (hxf := h1) ue Σ target md kn caps k cmd = mvp_beta_alt (hxf := h0) ue Σ target md kn caps k cmd.
Proof.
  rw /mvp_beta_alt /mvp_beta_alt_r26 /mvp_beta_alt_r10 /mvp_beta_copyb /mvp_beta_ccopyb /mvp_beta_lccopyb /mvp_beta_lcupb
    /mvp_beta_redcb /mvp_beta_redccb /mvp_beta_redlcb /mvp_beta_redlc_indb.
  rw (mvp_compile_kx h1 h0 Σ kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.

Lemma mvp_copies_recb_rx Σ kn target md :
  mvp_copies_recb (hxf := h1) Σ kn target md = mvp_copies_recb (hxf := h0) Σ kn target md.
Proof.
  rw /mvp_copies_recb (mvp_originals_kx h1 h0 Σ kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) (mvp_copies_kx h1 h0 Σ kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  reflexivity.
Qed.

Lemma mvp_upcopy_arg_mb_rx ue D target md kn caps ui a p :
  mvp_upcopy_arg_mb (hxf := h1) ue D target md kn caps ui a p = mvp_upcopy_arg_mb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_upcopy_arg_mb /mvp_ccopyref_arg_mb.
  rw (mvp_compile_kx h1 h0 D kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.

(** Run 49: outside this lemma the class is kept opaque for the tactic
    engine, so that a failed conversion between the two flag records (as in
    [try exact id]) does not unfold it down to the compiled target. *)
#[local] Transparent mvp_lamupc_arg_mb.
Lemma mvp_lamupc_arg_mb_rx ue D target md kn caps ui a p :
  mvp_lamupc_arg_mb (hxf := h1) ue D target md kn caps ui a p = mvp_lamupc_arg_mb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_lamupc_arg_mb /mvp_lamccopyref_arg_mb.
  rw (mvp_compile_kx h1 h0 D kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.
#[local] Opaque mvp_lamupc_arg_mb.
Lemma mvp_lamupx_arg_mb_rx ue D target md kn caps ui a p :
  mvp_lamupx_arg_mb (hxf := h1) ue D target md kn caps ui a p = mvp_lamupx_arg_mb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_lamupx_arg_mb.
  rw (mvp_compile_kx h1 h0 D kn target md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity.
Qed.


Lemma mvp_arg_capb_rx ue D target md kn caps ui a p :
  mvp_arg_capb (hxf := h1) ue D target md kn caps ui a p = mvp_arg_capb (hxf := h0) ue D target md kn caps ui a p.
Proof.
  rw /mvp_arg_capb.
  rw mvp_arg_r14_capb_rx.
  change (mvp_hole_x_mb (hxf := h1) D target md caps ui a p) with (mvp_hole_x_mb (hxf := h0) D target md caps ui a p).
  rw (mvp_s2_arg_mb_rx _ _ _ _ _ _ _ _).
  change (@mvp_lx h1) with (@mvp_lx h0). rw mvp_upcopy_arg_mb_rx.
  change (@mvp_ox h1) with (@mvp_ox h0). change (@mvp_px h1) with (@mvp_px h0).
  change (@mvp_tx h1) with (@mvp_tx h0). change (@mvp_dx h1) with (@mvp_dx h0).
  change (@mvp_gx h1) with (@mvp_gx h0). rw mvp_lamupc_arg_mb_rx.
  change (@mvp_ax h1) with (@mvp_ax h0). rw mvp_lamupx_arg_mb_rx.
  reflexivity.
Qed.

Lemma mvp_args_r11_capb_rx ue D target md kn caps k cmd :
  mvp_args_r11_capb (hxf := h1) ue D target md kn caps k cmd = mvp_args_r11_capb (hxf := h0) ue D target md kn caps k cmd.
Proof.
  rw /mvp_args_r11_capb. change (@mvp_wx h1) with (@mvp_wx h0). try change (mvp_cap_tel_wb (hxf := h1)) with (mvp_cap_tel_wb (hxf := h0)).
  have e := forallb2_ext_px (mvp_arg_capb (hxf := h1) ue D target md kn caps k.1.2)
    (mvp_arg_capb (hxf := h0) ue D target md kn caps k.1.2) (mvp_arg_capb_rx ue D target md kn caps k.1.2)
    k.2 (List.rev cmd.(ind_params)).
  exact (f_equal2 andb e eq_refl).
Qed.

Lemma mvp_dargs_go_rx ue D target md kn caps ui : forall args prev safe ps,
  mvp_dargs_go (hxf := h1) ue D target md kn caps ui prev safe args ps =
  mvp_dargs_go (hxf := h0) ue D target md kn caps ui prev safe args ps.
Proof.
  induction args as [|a args IH]; intros prev safe [|p ps]; cbn [mvp_dargs_go]; [reflexivity|reflexivity|reflexivity|].
  change (@mvp_nx h1) with (@mvp_nx h0). rw mvp_arg_capb_rx.
  rw IH. reflexivity.
Qed.

Lemma mvp_args_capb_rx ue D target md kn caps k cmd :
  mvp_args_capb (hxf := h1) ue D target md kn caps k cmd = mvp_args_capb (hxf := h0) ue D target md kn caps k cmd.
Proof.
  rw /mvp_args_capb /mvp_dargs_capb mvp_args_r11_capb_rx mvp_dargs_go_rx. reflexivity.
Qed.

Lemma mvp_container_capb_atl_rx ue Σ kn k cmd target md :
  mvp_container_capb_atl (hxf := h1) ue Σ kn k cmd target md = mvp_container_capb_atl (hxf := h0) ue Σ kn k cmd target md.
Proof.
  rw /mvp_container_capb_atl. cbv zeta.
  rw (mvp_key_caps_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  rw mvp_beta_alt_rx. change (@mvp_wx h1) with (@mvp_wx h0). try change (mvp_cap_tel_wb (hxf := h1)) with (mvp_cap_tel_wb (hxf := h0)).
  rw mvp_args_capb_rx. reflexivity.
Qed.

Lemma mvp_container_capb_rx Σ kn k cmd target md :
  mvp_container_capb (hxf := h1) Σ kn k cmd target md = mvp_container_capb (hxf := h0) Σ kn k cmd target md.
Proof. rw /mvp_container_capb !mvp_container_capb_atl_rx. reflexivity. Qed.

Lemma mvp_key_ue_rx Σ kn k cmd target md :
  mvp_key_ue (hxf := h1) Σ kn k cmd target md = mvp_key_ue (hxf := h0) Σ kn k cmd target md.
Proof. rw /mvp_key_ue mvp_container_capb_atl_rx. reflexivity. Qed.

Lemma mvp_copy_capb_rx Σ kn target md :
  mvp_copy_capb (hxf := h0) Σ kn target md = true -> mvp_copy_capb (hxf := h1) Σ kn target md = true.
Proof.
  rw /mvp_copy_capb.
  rw (mvp_keys_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  rw mvp_copies_recb_rx.
  rw (mvp_caps_closedb_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  move=> /andP [/andP [hk ->] ->]. rw andb_true_r andb_true_r.
  apply forallb_forall. intros k hin. move: (proj1 (forallb_forall _ _) hk k hin).
  destruct (mvp_container Σ k) as [cmd|]; [|exact id]. rw mvp_container_capb_rx. exact id.
Qed.

Lemma mvp_s2_keys_okb_rx Σ kn target md :
  mvp_s2_keys_okb (hxf := h1) Σ kn target md = mvp_s2_keys_okb (hxf := h0) Σ kn target md.
Proof. by rw (mvp_s2_keys_okb_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Lemma mvp_tbl_fok_rx Σ target md kn :
  mvp_tbl_fok (hxf := h1) Σ target md kn = mvp_tbl_fok (hxf := h0) Σ target md kn.
Proof. rw /mvp_tbl_fok (mvp_key_caps_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) (mvp_keys_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity. Qed.
End RxMono.
