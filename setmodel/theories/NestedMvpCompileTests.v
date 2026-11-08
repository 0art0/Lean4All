(* Distributed under the terms of the MIT license. *)
(** The MVP compiler on GuardTree = leaf | node (GuardBox GuardTree): the
    output is the hand-written mutual block of [NestedMutualBoxTests.v]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SetModel Require Import NestedMutualSyntax NestedMutualSyntaxTests NestedMutualDeclarations
 NestedMutualDeclarationsTests NestedMutualBoxTests ModelNestedUniverseGuardTests
 NestedSupportedTarget NestedMvpCompile NestedMvpTarget NestedRepeatedSpecializationTests.
Definition nmc_env := [(nm_target, InductiveDecl nmd_parameter_block)].
Definition nmc_out := mvp_compile nmc_env nm_source nmb_target guard_tree_block.
Example nmc_types :
 map (fun b => map cstr_type b.(ind_ctors)) nmc_out.(ind_bodies) =
 map (fun b => map cstr_type b.(ind_ctors)) nmb_block.(ind_bodies).
Proof. reflexivity. Qed.
Example nmc_mvp : nested_mvp_targetb nmb_target Monomorphic_ctx
 (mvp_params guard_tree_block) (mvp_originals nmc_env nm_source nmb_target guard_tree_block)
 (mvp_copies nmc_env nm_source nmb_target guard_tree_block) = true.
Proof. reflexivity. Qed.
(** The source satisfies the MVP restriction, so [nmc_mvp] is also an
    instance of the general [mvp_compile_targetb]. *)
Example nmc_source_ok : mvp_source_okb guard_tree_block = true.
Proof. reflexivity. Qed.
Example nmc_mvp_general : nested_mvp_targetb nmb_target (ind_universes guard_tree_block)
 (mvp_params guard_tree_block) (mvp_originals nmc_env nm_source nmb_target guard_tree_block)
 (mvp_copies nmc_env nm_source nmb_target guard_tree_block) = true.
Proof. exact (mvp_compile_targetb _ _ _ _ nmc_source_ok). Qed.
(** The checked premises of [mvp_compile_valid] hold on GuardTree. *)
Example nmc_fields_ok : mvp_fields_okb nmc_env nm_source nmb_target guard_tree_block = true.
Proof. reflexivity. Qed.
Example nmc_copies_valid : mvp_copies_validb nmc_env nm_source nmb_target guard_tree_block = true.
Proof. reflexivity. Qed.

Example nmc_copy_sorts : mvp_copy_sorts_okb nmc_env nm_source nmb_target guard_tree_block = true.
Proof. reflexivity. Qed.

(** The ordering and block restrictions ([mvp_order_okb], [mvp_block_okb]). *)
Example nmc_order_ok : mvp_order_okb nmc_env nm_source nmb_target guard_tree_block = true.
Proof. reflexivity. Qed.
Example nmc_block_ok : mvp_block_okb guard_tree_block = true.
Proof. reflexivity. Qed.

(** Tree over Rose over Box: Rose's recursive field [Box (Rose A)] is its
    only field, so the container order holds too. *)
Example nmc_rose_order_ok :
  mvp_order_okb nrs_env.1.(declarations) nm_source nmb_target nrs_tree_block = true.
Proof. reflexivity. Qed.
Example nmc_rose_block_ok : mvp_block_okb nrs_tree_block = true.
Proof. reflexivity. Qed.

(** Rejected: [node : Box Tree -> Type0 -> Tree] has an occurrence field
    before an ordinary one (the shape of [node : list Tree -> nat -> Tree]). *)
Definition nmc_misordered_view :=
 {| nbv_name := "Tree"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type1;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("node", ncv_argument nm_name Sort.type0 Sort.type0
      (nfv_constant (tInd nrs_box [] [nrs_tree]))
      (ncv_argument nm_name Sort.type1 Sort.type0 (nfv_constant (tSort Sort.type0)) (ncv_result [])))] |}.
Definition nmc_misordered := nested_declaration_block nm_source Monomorphic_ctx [] [nmc_misordered_view] [].
Example nmc_misordered_rejected : mvp_order_okb nmc_env nm_source nmb_target nmc_misordered = false.
Proof. reflexivity. Qed.
Example nmc_misordered_flags :
  map (mvp_occ_flags nmc_env nm_source) (concat (map ind_ctors nmc_misordered.(ind_bodies))) = [[true; false]].
Proof. reflexivity. Qed.

(** ** Copy restrictions ([mvp_copy_okb], user decision 2026-11-08) *)

(** Accepted: GuardTree over GuardBox. *)
Example nmc_copy_ok : mvp_copy_okb nmc_env nm_source nmb_target guard_tree_block = true.
Proof. reflexivity. Qed.

(** Accepted: ListTree = lnode : list ListTree -> ListTree, over
    list A = nil | cons : A -> list A -> list A. *)
Definition nmc_list_name : kername := (MPfile [], "nmc_list").
Definition nmc_list_view (sA : sort) (u : universes_decl) :=
 {| nbv_name := "list"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("nil", ncv_result [tRel 0]);
      ("cons", ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant (tRel 0))
        (ncv_argument nm_name sA Sort.type0 (nfv_recursive 0 [tRel 1]) (ncv_result [tRel 2])))] |}.
Definition nmc_list_block_gen sA u :=
  nested_declaration_block nmc_list_name u [nmd_parameter] [nmc_list_view sA u] [].
Definition nmc_list_block := nmc_list_block_gen Sort.type0 Monomorphic_ctx.
Definition nmc_list_env := [(nmc_list_name, InductiveDecl nmc_list_block)].
Definition nmc_listtree_view :=
 {| nbv_name := "ListTree"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("lnode", ncv_argument nm_name Sort.type0 Sort.type0
      (nfv_constant (tInd (mkInd nmc_list_name 0) [] [nrs_tree])) (ncv_result []))] |}.
Definition nmc_listtree_block := nested_declaration_block nm_source Monomorphic_ctx [] [nmc_listtree_view] [].
Example nmc_listtree_keys : #|mvp_keys nmc_list_env nm_source nmb_target nmc_listtree_block| = 1.
Proof. reflexivity. Qed.
Example nmc_listtree_copy_ok : mvp_copy_okb nmc_list_env nm_source nmb_target nmc_listtree_block = true.
Proof. reflexivity. Qed.
Example nmc_listtree_others_ok :
  mvp_source_okb nmc_listtree_block && mvp_block_okb nmc_listtree_block &&
  mvp_order_okb nmc_list_env nm_source nmb_target nmc_listtree_block &&
  mvp_fields_okb nmc_list_env nm_source nmb_target nmc_listtree_block &&
  mvp_copy_sorts_okb nmc_list_env nm_source nmb_target nmc_listtree_block = true.
Proof. reflexivity. Qed.

(** Rejected (direct recursive fields only): Rose's field [Box (Rose A)] is a
    nested recursive field of the container Rose (the (b5) chaining case). *)
Example nmc_rose_copy_rejected :
  mvp_copy_okb nrs_env.1.(declarations) nm_source nmb_target nrs_tree_block = false.
Proof. reflexivity. Qed.

(** Rejected (monomorphic containers): a universe-polymorphic list. *)
Definition nmc_plist_env :=
  [(nmc_list_name, InductiveDecl (nmc_list_block_gen Sort.type0 (Polymorphic_ctx ([], UnivConstraintSet.empty))))].
Example nmc_plist_copy_rejected : mvp_copy_okb nmc_plist_env nm_source nmb_target nmc_listtree_block = false.
Proof. reflexivity. Qed.

(** Rejected (recursive-field sort): the recursive field of [cons] is
    declared at sort Type1 while list lives in Type0. *)
Definition nmc_slist_env := [(nmc_list_name, InductiveDecl (nmc_list_block_gen Sort.type1 Monomorphic_ctx))].
Example nmc_slist_copy_rejected : mvp_copy_okb nmc_slist_env nm_source nmb_target nmc_listtree_block = false.
Proof. reflexivity. Qed.

(** Rejected (argument check): the source lives in Type1 but the container
    parameter has type [Type0], so the instantiated parameter type is not
    literally the sort of the argument. *)
Definition nmc_bigtree_view :=
 {| nbv_name := "ListTree"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type1;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("lnode", ncv_argument nm_name Sort.type0 Sort.type0
      (nfv_constant (tInd (mkInd nmc_list_name 0) [] [nrs_tree])) (ncv_result []))] |}.
Definition nmc_bigtree_block := nested_declaration_block nm_source Monomorphic_ctx [] [nmc_bigtree_view] [].
Example nmc_bigtree_copy_rejected : mvp_copy_okb nmc_list_env nm_source nmb_target nmc_bigtree_block = false.
Proof. reflexivity. Qed.
