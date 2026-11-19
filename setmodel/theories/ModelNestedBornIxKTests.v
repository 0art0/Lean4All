(** * Run 85 tests: key-only born table (D84-1).

    [mvp_btab_bixk] keeps the first telescope of each born key.  On the
    run 84 non-uniform tests it agrees with the pair table (N: one key,
    closed; N2: two distinct keys and a non-stable step, still refused)
    and the capture-conversion check holds.  On every earlier test the
    key-only table equals the run 84 pair table. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SetModel Require Import NestedMutualSyntax NestedMutualSyntaxTests NestedMutualDeclarations
  NestedMutualDeclarationsTests NestedMutualBoxTests NestedMvpIContainer NestedMvpCompile NestedMvpTarget
  NestedRepeatedSpecializationTests NestedMvpCompileTests NestedMvpBorn ModelNestedBornTests NestedMvpBornIx
  ModelNestedBornIxTests NestedMvpBornIxK.
Local Open Scope bs_scope.
#[local] Instance r85_hxf : mvp_hxf := @mvp_hkcusxwnoplcitbdergya_on config.prop_checker_flags.
#[local] Existing Instance NestedMvpInfer.mvp_orc_none.
#[local] Instance r85_ft : mvp_ftab := mvp_ft_nil.

Definition r85_line (E : global_declarations) (md : mutual_inductive_body) :=
  let T := mvp_btab_bixk E nm_source nmb_target md in
  (#|T|, mvp_bixk_closedb E nmb_target md T,
   mvp_bixk_capsb (lookup_global E) (fun _ => true) E nm_source nmb_target md T,
   map (fun e : mvp_key * list nested_binder => (e.1.1.1.2, #|e.2|)) T).

Definition r85_expected :=
  [(1, true, true, [("N", 1)]); (2, false, true, [("N2", 0); ("N2", 0)])].

Example r85_bixk_dedup : map (fun x => r85_line x.1 x.2) [(r84_E, r84_tree); (r84_E2, r84_tree2)] = r85_expected.
Proof. vm_cast_no_check (@eq_refl _ r85_expected). Qed.

Example r85_bixk_regression :
  forallb (fun x => r84_tab_view (mvp_btab_bixk x.1 nm_source nmb_target x.2) ==
                    r84_tab_view (mvp_btab_bix x.1 nm_source nmb_target x.2))
    ([(r56_E1, nrs_tree_block); (r56_E2, r56_tree2_block); (r56_Ebad, r56_tree2_block);
      (nmc_list_env, nmc_listtree_block)] ++ map (fun W => (r57_E, r57_tree W)) [r57_w2_name; r57_w4_name; r57_w3_name])
  = true.
Proof. vm_cast_no_check (@eq_refl _ true). Qed.
