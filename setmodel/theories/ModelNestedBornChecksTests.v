(* Distributed under the terms of the MIT license. *)
(** Run 59 (decision F, stage 3, layer 1): tests of the decidable checks of
    [NestedMvpBornChecks.v] over the born table (not read by any gate yet).
    Per block: closure, born copies valid, born copy capture check, the
    per-entry capture check, and the conjunction [mvp_born_okb_bsh].

    - Accepted by the born checks: Rose over Box (the entry [SourceRose] is
      refused by the OLD recursive-field check, its field [Box (Rose Tree)]
      is a born-copy reference, accepted by [mvp_rec_fields_okb_b]), Rose2
      (copies of copies), the run 57 block W2 (captures).
    - Refused: the ill-ordered Rose2 environment (closure), W3 (nothing born,
      invalid copies), W4 (the born copy field is a non-target beta-redex,
      invalid copies). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SetModel Require Import NestedMutualSyntax NestedMutualSyntaxTests NestedMutualDeclarations
  NestedMutualDeclarationsTests NestedMutualBoxTests NestedMvpIContainer NestedMvpCompile NestedMvpTarget
  NestedRepeatedSpecializationTests NestedMvpCompileTests NestedMvpInfer NestedMvpShare NestedMvpBorn NestedMvpBornChecks ModelNestedBornTests.

Local Open Scope bs_scope.
#[local] Instance r59_hxf : mvp_hxf := @mvp_hkcusxwnoplcitbdergyaf_on config.prop_checker_flags.
#[local] Existing Instance NestedMvpInfer.mvp_orc_none.
#[local] Instance r59_ft : mvp_ftab := mvp_ft_nil.

Definition r59_line (E : PCUICEnvironment.global_declarations) (md : PCUICEnvironment.mutual_inductive_body) :=
  let b := mvp_bshare E nm_source nmb_target md in
  (mvp_born_closedb E nmb_target md b.(bsh_T), mvp_copies_validb_bsh E nm_source nmb_target md b,
   mvp_copy_capb_bsh E nm_source nmb_target md b,
   map (fun e : mvp_key * list nested_binder => match mvp_container E e.1 with
     | Some cmd => mvp_container_capb_bsh E nmb_target md b.(bsh_T) e.1 cmd b.(bsh_mt) e.2 | None => true end) b.(bsh_T),
   mvp_born_okb_bsh E nm_source nmb_target md b).

Definition r59_expected :=
  [(true, true, true, [true; true], true);
   (true, true, true, [true; true; true], true);
   (true, true, true, [true; true; true], true);
   (false, false, true, [true; true], false);
   (true, false, false, [true], false);
   (true, false, true, [true; true], false)].

Example r59_born_checks :
  map (fun x => r59_line x.1 x.2)
    [(r56_E1, nrs_tree_block); (r56_E2, r56_tree2_block); (r57_E, r57_tree r57_w2_name);
     (r56_Ebad, r56_tree2_block); (r57_E, r57_tree r57_w3_name); (r57_E, r57_tree r57_w4_name)] = r59_expected.
Proof. vm_cast_no_check (@eq_refl _ r59_expected). Qed.

(** The old recursive-field check refuses the Rose over Box entry that the
    born one accepts. *)
Example r59_rose_old_refused :
  (match mvp_container r56_E1 (hd (todo "") (mvp_keys r56_E1 nm_source nmb_target nrs_tree_block)) with
   | Some cmd => mvp_ctors_allb cmd (mvp_rec_fields_okb (hd (todo "") (mvp_keys r56_E1 nm_source nmb_target nrs_tree_block)).1.1 cmd 0)
   | None => true end) = false.
Proof. vm_cast_no_check (@eq_refl _ false). Qed.

(** Run 64: the born lead / born reduct conjunct [mvp_born_ctorsb]
    (decisions (a) and (b)) on the same six blocks.  It changes no verdict
    of [mvp_born_okb_bsh] above: it holds on the three accepted blocks. *)
Definition r64_expected := [true; true; true; true; true; true].

Example r64_born_ctors :
  map (fun x => let b := mvp_bshare x.1 nm_source nmb_target x.2 in
                mvp_born_ctorsb x.1 nmb_target x.2 b.(bsh_sh).(msh_keys) b.(bsh_T))
    [(r56_E1, nrs_tree_block); (r56_E2, r56_tree2_block); (r57_E, r57_tree r57_w2_name);
     (r56_Ebad, r56_tree2_block); (r57_E, r57_tree r57_w3_name); (r57_E, r57_tree r57_w4_name)] = r64_expected.
Proof. vm_cast_no_check (@eq_refl _ r64_expected). Qed.

(** Run 66: the born consistency conjunct [mvp_born_consb] on the same six
    blocks.  It changes no verdict of [mvp_born_okb_bsh] above. *)
Definition r66_expected := [true; true; true; true; true; true].

Example r66_born_cons :
  map (fun x => let b := mvp_bshare x.1 nm_source nmb_target x.2 in
                mvp_born_consb x.1 x.2 b.(bsh_sh).(msh_keys) b.(bsh_T))
    [(r56_E1, nrs_tree_block); (r56_E2, r56_tree2_block); (r57_E, r57_tree r57_w2_name);
     (r56_Ebad, r56_tree2_block); (r57_E, r57_tree r57_w3_name); (r57_E, r57_tree r57_w4_name)] = r66_expected.
Proof. vm_cast_no_check (@eq_refl _ r66_expected). Qed.

(** Run 66: the born key conjunct [mvp_born_keyb] (shape, order, s2 and
    the [mvp_beta_alt] key check, per born-table key) on the same blocks. *)
Example r66_born_key :
  map (fun x => mvp_born_keyb x.1 nm_source nmb_target x.2 (mvp_bshare x.1 nm_source nmb_target x.2))
    [(r56_E1, nrs_tree_block); (r56_E2, r56_tree2_block); (r57_E, r57_tree r57_w2_name);
     (r56_Ebad, r56_tree2_block); (r57_E, r57_tree r57_w3_name); (r57_E, r57_tree r57_w4_name)] = r66_expected.
Proof. vm_cast_no_check (@eq_refl _ r66_expected). Qed.

(** Run 69: the originals' validity conjunct [mvp_origs_validb_bsh] (the
    validity of the original constructors inside the born block) on the
    same blocks.  It holds on the three accepted blocks, so the verdicts
    of [mvp_born_okb_bsh] above are unchanged. *)
Example r69_born_origs_valid :
  map (fun x => mvp_origs_validb_bsh nm_source nmb_target x.2 (mvp_bshare x.1 nm_source nmb_target x.2))
    [(r56_E1, nrs_tree_block); (r56_E2, r56_tree2_block); (r57_E, r57_tree r57_w2_name);
     (r56_Ebad, r56_tree2_block); (r57_E, r57_tree r57_w3_name); (r57_E, r57_tree r57_w4_name)] = r66_expected.
Proof. vm_cast_no_check (@eq_refl _ r66_expected). Qed.
