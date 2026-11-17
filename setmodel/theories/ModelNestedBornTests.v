(* Distributed under the terms of the MIT license. *)
(** Run 56 (decision F, stage 1): tests of the closed key enumeration and of
    the compiler arm of [NestedMvpBorn.v] (not read by any gate yet).

    - Rose over Box ([nmc_rose_copy_rejected] of [NestedMvpCompileTests.v]):
      [Tree = leaf | node (Rose Tree)], [Rose A = leaf A | node (Box (Rose A))].
      The copy of [Rose Tree] has the field [Box (Rose Tree)]: a key born in a
      copy.  Its argument [Rose Tree] is the parent key itself, so it is
      shared: the born key is [Box] at the reference to the Rose copy.  The
      old compile has an invalid copy, the compile over the closed list has
      valid copies.
    - Copies of copies: [Tree2 = t (Rose2 Tree2)], [Rose2 A = r (Rose A)]:
      three keys (Rose2, Rose born in the Rose2 copy, Box born in the Rose
      copy), valid copies.
    - Refused: the Rose2 environment with [Box] and [Rose] declared NEWER
      than [Rose2] (ill-ordered): the single newest-first walk opens Rose2
      last, the born key [Rose] is never opened, the closure check fails.
      (Ordering alone is not a refusal: when an unopened key adds nothing,
      e.g. Box over Rose in the wrong order, the list is closed.)
    - Regression: ListTree (no born field): the closed list is [mvp_keys],
      the compiled block is literally [mvp_compile]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SetModel Require Import NestedMutualSyntax NestedMutualSyntaxTests NestedMutualDeclarations
  NestedMutualDeclarationsTests NestedMutualBoxTests NestedMvpIContainer NestedMvpCompile NestedMvpTarget
  NestedRepeatedSpecializationTests NestedMvpCompileTests NestedMvpBorn.

Local Open Scope bs_scope.
#[local] Instance r56_hxf : mvp_hxf := @mvp_hkcusxwnoplcitbdergya_on config.prop_checker_flags.

Definition r56_E1 := nrs_env.1.(declarations).

(** [Rose2 A = r (Rose A)], [Tree2 = t (Rose2 Tree2)] *)
Definition r56_rose2_name : kername := (MPfile [], "Rose2").
Definition r56_rose2_view :=
 {| nbv_name := "Rose2"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("r", ncv_argument nm_name Sort.type0 Sort.type0
       (nfv_constant (tInd nrs_rose [] [tRel 0])) (ncv_result [tRel 1]))] |}.
Definition r56_rose2_block := nested_declaration_block r56_rose2_name Monomorphic_ctx [nmd_parameter] [r56_rose2_view] [].
Definition r56_E2 := (r56_rose2_name, InductiveDecl r56_rose2_block) :: r56_E1.
Definition r56_tree2_view :=
 {| nbv_name := "Tree2"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("t", ncv_argument nm_name Sort.type0 Sort.type0
      (nfv_constant (tInd (mkInd r56_rose2_name 0) [] [nrs_tree])) (ncv_result []))] |}.
Definition r56_tree2_block := nested_declaration_block nm_source Monomorphic_ctx [] [r56_tree2_view] [].

(** Ill-ordered: Box and Rose declared newer than Rose2. *)
Definition r56_Ebad := [(nm_target, InductiveDecl nmd_parameter_block); (nrs_rose_name, InductiveDecl nrs_rose_block);
  (r56_rose2_name, InductiveDecl r56_rose2_block)].

Definition r56_line (E : global_declarations) (md : mutual_inductive_body) :=
  let K := mvp_keys_born E nm_source nmb_target md in
  (#|mvp_keys E nm_source nmb_target md|, #|K|, mvp_born_closedb E nm_source nmb_target md K,
   mvp_copies_validb_in nm_source nmb_target (mvp_compile E nm_source nmb_target md)
     #|mvp_originals E nm_source nmb_target md| (mvp_npars md) (mvp_copies E nm_source nmb_target md),
   mvp_copies_validb_in nm_source nmb_target (mvp_compile_born E nm_source nmb_target md)
     #|mvp_originals E nm_source nmb_target md| (mvp_npars md) (mvp_copies_born E nm_source nmb_target md)).

Definition r56_expected :=
  ([(1, 2, true, false, true); (1, 3, true, false, true); (1, 2, false, false, false)],
   (nmc_list_env, true)).

Example r56_born_keys :
  (map (fun x => r56_line x.1 x.2) [(r56_E1, nrs_tree_block); (r56_E2, r56_tree2_block); (r56_Ebad, r56_tree2_block)],
   (nmc_list_env,
    (mvp_keys_born nmc_list_env nm_source nmb_target nmc_listtree_block == mvp_keys nmc_list_env nm_source nmb_target nmc_listtree_block) &&
    (mvp_compile_born nmc_list_env nm_source nmb_target nmc_listtree_block == mvp_compile nmc_list_env nm_source nmb_target nmc_listtree_block)))
  = r56_expected.
Proof. vm_cast_no_check (@eq_refl _ r56_expected). Qed.
