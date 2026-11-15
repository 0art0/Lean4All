(* Distributed under the terms of the MIT license. *)
(** The MVP compiler on GuardTree = leaf | node (GuardBox GuardTree): the
    output is the hand-written mutual block of [NestedMutualBoxTests.v]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SetModel Require Import NestedMutualSyntax NestedMutualSyntaxTests NestedMutualDeclarations
 NestedMutualDeclarationsTests NestedMutualBoxTests ModelNestedUniverseGuardTests
 NestedSupportedTarget NestedMvpCompile NestedMvpTarget NestedRepeatedSpecializationTests.
(* E2: the checks of this file are stated at the external inputs that refuse
   every lift ([mvp_orc_none]), i.e. at the gate as it was before E2. *)
#[local] Existing Instance NestedMvpInfer.mvp_orc_none.
#[local] Existing Instance NestedMvpInfer.mvp_up_none_sound.
(* Run 36: the gate reads the checker flags (switch [mvp_px], decision P).
   The test files that import this one evaluate it at the default flags
   [sprop_checker_flags] ([use_sprop = true], so [mvp_px] is off and the gate
   is the run 35 one on these inputs); a test that needs the other value
   passes [prop_checker_flags] explicitly. *)
#[export] Existing Instance config.sprop_checker_flags.
Definition nmc_env := [(nm_target, InductiveDecl nmd_parameter_block)].
Definition nmc_out := mvp_compile nmc_env nm_source nmb_target guard_tree_block.
(** Since G2 the copy fields are read at the key instance ([subst_instance
    []] here), which rebuilds the universe sets with fresh well-formedness
    proofs: the comparison is the decidable syntactic equality. *)
Example nmc_types :
 (map (fun b => map cstr_type b.(ind_ctors)) nmc_out.(ind_bodies) ==
  map (fun b => map cstr_type b.(ind_ctors)) nmb_block.(ind_bodies)) = true.
Proof. vm_compute. reflexivity. Qed.
Example nmc_mvp : nested_mvp_targetb nmb_target Monomorphic_ctx
 (mvp_params guard_tree_block) (mvp_originals nmc_env nm_source nmb_target guard_tree_block)
 (mvp_copies nmc_env nm_source nmb_target guard_tree_block) = true.
Proof. reflexivity. Qed.
(** The source satisfies the MVP restriction, so [nmc_mvp] is also an
    instance of the general target check [nested_mvp_targetb]. *)
Example nmc_source_ok : mvp_source_okb guard_tree_block = true.
Proof. reflexivity. Qed.
Example nmc_mvp_general : nested_mvp_targetb nmb_target (ind_universes guard_tree_block)
 (mvp_params guard_tree_block) (mvp_originals nmc_env nm_source nmb_target guard_tree_block)
 (mvp_copies nmc_env nm_source nmb_target guard_tree_block) = true.
Proof. vm_compute. reflexivity. Qed.
(** The checked premises of [mvp_compile_valid] hold on GuardTree. *)
Example nmc_fields_ok : mvp_fields_okb nmc_env nm_source nmb_target guard_tree_block = true.
Proof. reflexivity. Qed.
Example nmc_copies_valid : mvp_copies_validb nmc_env nm_source nmb_target guard_tree_block = true.
Proof. reflexivity. Qed.

Example nmc_copy_sorts : mvp_copy_sorts_okb nmc_env nm_source nmb_target guard_tree_block = true.
Proof. reflexivity. Qed.

(** The ordering and block restrictions ([mvp_order_okb], [mvp_block_okb]). *)
Example nmc_order_ok : mvp_order_okb false nmc_env nm_source nmb_target guard_tree_block = true.
Proof. reflexivity. Qed.
Example nmc_block_ok : mvp_block_okb guard_tree_block = true.
Proof. reflexivity. Qed.

(** Tree over Rose over Box: Rose's recursive field [Box (Rose A)] is its
    only field, so the container order holds too. *)
Example nmc_rose_order_ok :
  mvp_order_okb false nrs_env.1.(declarations) nm_source nmb_target nrs_tree_block = true.
Proof. reflexivity. Qed.
Example nmc_rose_block_ok : mvp_block_okb nrs_tree_block = true.
Proof. reflexivity. Qed.

(** Accepted since G1 (late fields inferred in the parameter context):
    [node : Box Tree -> Type0 -> Tree] has an occurrence field before an
    ordinary one (the shape of [node : list Tree -> nat -> Tree]).  The old
    trailing restriction [mvp_occ_orderb] still rejects it. *)
Definition nmc_misordered_view :=
 {| nbv_name := "Tree"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type1;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("node", ncv_argument nm_name Sort.type0 Sort.type0
      (nfv_constant (tInd nrs_box [] [nrs_tree]))
      (ncv_argument nm_name Sort.type1 Sort.type0 (nfv_constant (tSort Sort.type0)) (ncv_result [])))] |}.
Definition nmc_misordered := nested_declaration_block nm_source Monomorphic_ctx [] [nmc_misordered_view] [].
Example nmc_misordered_accepted : mvp_order_okb false nmc_env nm_source nmb_target nmc_misordered = true.
Proof. reflexivity. Qed.
Example nmc_misordered_old_rejected : mvp_occ_orderb nmc_env nm_source nmc_misordered = false.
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
  mvp_order_okb false nmc_list_env nm_source nmb_target nmc_listtree_block &&
  mvp_fields_okb nmc_list_env nm_source nmb_target nmc_listtree_block &&
  mvp_copy_sorts_okb nmc_list_env nm_source nmb_target nmc_listtree_block = true.
Proof. reflexivity. Qed.

(** Rejected (direct recursive fields only): Rose's field [Box (Rose A)] is a
    nested recursive field of the container Rose (the (b5) chaining case). *)
Example nmc_rose_copy_rejected :
  mvp_copy_okb nrs_env.1.(declarations) nm_source nmb_target nrs_tree_block = false.
Proof. reflexivity. Qed.

(** G2: universe-polymorphic containers are accepted: first a list
    declared polymorphic over no universe variable, *)
Definition nmc_plist_env :=
  [(nmc_list_name, InductiveDecl (nmc_list_block_gen Sort.type0 (Polymorphic_ctx ([], UnivConstraintSet.empty))))].
Example nmc_plist_copy_ok : mvp_copy_okb nmc_plist_env nm_source nmb_target nmc_listtree_block = true.
Proof. vm_compute. reflexivity. Qed.

(** ... and [list@{u} (A : Type@{u})], used at [list@{Set} Tree]
    ([node : list@{Set} Tree -> Tree]).  The copy is [list] read at the key
    instance: its parameter, field and body sorts are instantiated. *)
Definition nmc_ul : Universe.t := Universe.make (LevelExpr.make (Level.lvar 0)).
Definition nmc_us : sort := sType nmc_ul.
Definition nmc_uparameter := {| nb_name := nm_name; nb_sort := Sort.super nmc_us; nb_type := tSort nmc_us |}.
Definition nmc_ulist_view :=
 {| nbv_name := "list"; nbv_captures := []; nbv_indices := []; nbv_sort := nmc_us;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("nil", ncv_result [tRel 0]);
      ("cons", ncv_argument nm_name nmc_us Sort.type0 (nfv_constant (tRel 0))
        (ncv_argument nm_name nmc_us Sort.type0 (nfv_recursive 0 [tRel 1]) (ncv_result [tRel 2])))] |}.
Definition nmc_ulist_block :=
  nested_declaration_block nmc_list_name (Polymorphic_ctx ([nAnon], UnivConstraintSet.empty))
    [nmc_uparameter] [nmc_ulist_view] [].
Definition nmc_ulist_env := [(nmc_list_name, InductiveDecl nmc_ulist_block)].
Definition nmc_uset : Universe.t := Universe.make LevelExpr.set.
Definition nmc_ulisttree_view :=
 {| nbv_name := "ListTree"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("lnode", ncv_argument nm_name Sort.type0 Sort.type0
      (nfv_constant (tInd (mkInd nmc_list_name 0) [nmc_uset] [nrs_tree])) (ncv_result []))] |}.
Definition nmc_ulisttree_block := nested_declaration_block nm_source Monomorphic_ctx [] [nmc_ulisttree_view] [].
Example nmc_ulisttree_keys : #|mvp_keys nmc_ulist_env nm_source nmb_target nmc_ulisttree_block| = 1.
Proof. vm_compute. reflexivity. Qed.
Example nmc_ulisttree_copy_ok : mvp_copy_okb nmc_ulist_env nm_source nmb_target nmc_ulisttree_block = true.
Proof. vm_compute. reflexivity. Qed.
Example nmc_ulisttree_others_ok :
  mvp_source_okb nmc_ulisttree_block && mvp_block_okb nmc_ulisttree_block &&
  mvp_order_okb false nmc_ulist_env nm_source nmb_target nmc_ulisttree_block &&
  mvp_fields_okb nmc_ulist_env nm_source nmb_target nmc_ulisttree_block &&
  mvp_copies_validb nmc_ulist_env nm_source nmb_target nmc_ulisttree_block &&
  mvp_copy_sorts_okb nmc_ulist_env nm_source nmb_target nmc_ulisttree_block = true.
Proof. vm_compute. reflexivity. Qed.
(** The copy body lives in the instantiated sort [Set]. *)
Example nmc_ulisttree_copy_sort :
  option_map nbv_sort (nth_error (mvp_copies nmc_ulist_env nm_source nmb_target nmc_ulisttree_block) 0) =
  Some (subst_instance [nmc_uset] nmc_us).
Proof. vm_compute. reflexivity. Qed.
(** The same list at the open level [u] is not closed: rejected. *)
Definition nmc_uopen_view :=
 {| nbv_name := "ListTree"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("lnode", ncv_argument nm_name Sort.type0 Sort.type0
      (nfv_constant (tInd (mkInd nmc_list_name 0) [nmc_ul] [nrs_tree])) (ncv_result []))] |}.
Definition nmc_uopen_block := nested_declaration_block nm_source Monomorphic_ctx [] [nmc_uopen_view] [].
Example nmc_uopen_copy_rejected : mvp_copy_okb nmc_ulist_env nm_source nmb_target nmc_uopen_block = false.
Proof. vm_compute. reflexivity. Qed.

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

(** ** Block-free fields are not occurrences (G13 fix)

    A field whose type does not mention the block, placed before the first
    genuine occurrence, is an ordinary fixed field of the compiled original
    and produces no copy key.  Source:
    [node : list nat -> nat -> Box Tree -> Tree] over a monomorphic [nat],
    the monomorphic [list] above and [Box]. *)
Definition nmc_nat_name : kername := (MPfile [], "nmc_nat").
Definition nmc_nat := tInd (mkInd nmc_nat_name 0) [] [].
Definition nmc_nat_view :=
 {| nbv_name := "nat"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("O", ncv_result []);
      ("S", ncv_argument nm_name Sort.type0 Sort.type0 (nfv_recursive 0 []) (ncv_result []))] |}.
Definition nmc_nat_block := nested_declaration_block nmc_nat_name Monomorphic_ctx [] [nmc_nat_view] [].
Definition nmc_mix_env :=
  [(nm_target, InductiveDecl nmd_parameter_block); (nmc_list_name, InductiveDecl nmc_list_block);
   (nmc_nat_name, InductiveDecl nmc_nat_block)].
Definition nmc_plain_view :=
 {| nbv_name := "Tree"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("leaf", ncv_result []);
      ("node", ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant (tInd (mkInd nmc_list_name 0) [] [nmc_nat]))
        (ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant nmc_nat)
          (ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant (tInd nrs_box [] [nrs_tree])) (ncv_result []))))] |}.
Definition nmc_plain_block := nested_declaration_block nm_source Monomorphic_ctx [] [nmc_plain_view] [].

(** The block-free fields are still [nested_occ] (the classification of
    [SupportedNestedSpec] is unchanged), but they precede the first genuine
    occurrence, so only [Box] is a key. *)
Example nmc_plain_keys :
  map (fun k => k.1.1) (mvp_keys nmc_mix_env nm_source nmb_target nmc_plain_block) = [nm_target].
Proof. reflexivity. Qed.
Example nmc_plain_first_occ :
  map (fun c => mvp_first_occ nmc_mix_env nm_source (List.rev c.(cstr_args)))
    (concat (map ind_ctors nmc_plain_block.(ind_bodies))) = [0; 2].
Proof. reflexivity. Qed.
Example nmc_plain_checks :
  mvp_source_okb nmc_plain_block && mvp_block_okb nmc_plain_block &&
  mvp_order_okb false nmc_mix_env nm_source nmb_target nmc_plain_block &&
  mvp_fields_okb nmc_mix_env nm_source nmb_target nmc_plain_block &&
  mvp_copy_okb nmc_mix_env nm_source nmb_target nmc_plain_block &&
  mvp_copy_sorts_okb nmc_mix_env nm_source nmb_target nmc_plain_block &&
  mvp_copies_validb nmc_mix_env nm_source nmb_target nmc_plain_block = true.
Proof. reflexivity. Qed.
(** The compiled block has the original and the single Box copy, and the
    block-free fields are kept verbatim in the original's [node] (they are
    closed and do not mention the block, so the renaming is the identity). *)
Example nmc_plain_bodies : #|(mvp_compile nmc_mix_env nm_source nmb_target nmc_plain_block).(ind_bodies)| = 2.
Proof. reflexivity. Qed.
Example nmc_plain_fixed_fields :
  map (fun c => firstn 2 (map decl_type (List.rev c.(cstr_args))))
    (concat (map ind_ctors (firstn 1 (mvp_compile nmc_mix_env nm_source nmb_target nmc_plain_block).(ind_bodies)))) =
  map (fun c => firstn 2 (map decl_type (List.rev c.(cstr_args))))
    (concat (map ind_ctors nmc_plain_block.(ind_bodies))).
Proof. vm_compute. reflexivity. Qed.

(** A block-free nested occurrence after a genuine one is still a key
    (moving it would need typing strengthening): [Box Tree -> list nat -> Tree]
    has the two keys [Box] and [list]. *)
Definition nmc_late_view :=
 {| nbv_name := "Tree"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("node", ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant (tInd nrs_box [] [nrs_tree]))
        (ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant (tInd (mkInd nmc_list_name 0) [] [nmc_nat]))
          (ncv_result [])))] |}.
Definition nmc_late_block := nested_declaration_block nm_source Monomorphic_ctx [] [nmc_late_view] [].
Example nmc_late_keys :
  map (fun k => k.1.1) (mvp_keys nmc_mix_env nm_source nmb_target nmc_late_block) = [nm_target; nmc_list_name].
Proof. reflexivity. Qed.

(** The example of the G13 note: [node : list nat -> list Tree -> Tree] over
    [nat] and [list].  The key [(list, [nat])] used to fail [mvp_arg_okb];
    now the only key is the list instance at the (renamed) block. *)
Definition nmc_ln_env := [(nmc_list_name, InductiveDecl nmc_list_block); (nmc_nat_name, InductiveDecl nmc_nat_block)].
Definition nmc_ln_view :=
 {| nbv_name := "Tree"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("node", ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant (tInd (mkInd nmc_list_name 0) [] [nmc_nat]))
        (ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant (tInd (mkInd nmc_list_name 0) [] [nrs_tree]))
          (ncv_result [])))] |}.
Definition nmc_ln_block := nested_declaration_block nm_source Monomorphic_ctx [] [nmc_ln_view] [].
Example nmc_ln_keys :
  map (fun k => (k.1.1, map (no_ind_occ nm_source) k.2, map (no_ind_occ nmb_target) k.2))
    (mvp_keys nmc_ln_env nm_source nmb_target nmc_ln_block) = [(nmc_list_name, [true], [false])].
Proof. reflexivity. Qed.

(** ** G1: a late plain field and a [mk_pi] recursive container field *)

(** [node : Box Tree -> nat -> Tree]: the field [nat] after the occurrence. *)
Definition nmc_latenat_view :=
 {| nbv_name := "Tree"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("node", ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant (tInd nrs_box [] [nrs_tree]))
        (ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant nmc_nat) (ncv_result [])))] |}.
Definition nmc_latenat_block := nested_declaration_block nm_source Monomorphic_ctx [] [nmc_latenat_view] [].
(** [nat] is itself an inductive application ([nested_occ]), so the old
    trailing check accepted this one too, making [nat] a (parameterless) key. *)
Example nmc_latenat_keys :
  map (fun k => k.1.1) (mvp_keys nmc_mix_env nm_source nmb_target nmc_latenat_block) = [nm_target; nmc_nat_name].
Proof. reflexivity. Qed.

(** [WTree A := wnode : (nat -> WTree A) -> WTree A], an infinitely branching
    container whose recursive field is a product ([mk_pi]). *)
Definition nmc_wt_name : kername := (MPfile [], "nmc_wtree").
Definition nmc_wt_view :=
 {| nbv_name := "WTree"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("wnode", ncv_argument nm_name Sort.type0 Sort.type0
        (nfv_product nm_name Sort.type0 Sort.type0 nmc_nat (nfv_recursive 0 [tRel 1])) (ncv_result [tRel 1]))] |}.
Definition nmc_wt_block := nested_declaration_block nmc_wt_name Monomorphic_ctx [nmd_parameter] [nmc_wt_view] [].
Definition nmc_wt_env := [(nmc_wt_name, InductiveDecl nmc_wt_block); (nmc_nat_name, InductiveDecl nmc_nat_block)].
(** [Tree := node : WTree Tree -> Tree]. *)
Definition nmc_wtree_view :=
 {| nbv_name := "Tree"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("node", ncv_argument nm_name Sort.type0 Sort.type0
      (nfv_constant (tInd (mkInd nmc_wt_name 0) [] [nrs_tree])) (ncv_result []))] |}.
Definition nmc_wtree_block := nested_declaration_block nm_source Monomorphic_ctx [] [nmc_wtree_view] [].
Example nmc_wtree_copy_ok : mvp_copy_okb nmc_wt_env nm_source nmb_target nmc_wtree_block = true.
Proof. reflexivity. Qed.
Example nmc_wtree_old_rejected : mvp_containers_direct_okb nmc_wt_env nm_source nmb_target nmc_wtree_block = false.
Proof. reflexivity. Qed.

(** G1 x G2: a universe-polymorphic container with a product recursive field,
    [UWTree@{u} (A : Type@{u}) := wnode : (nat -> UWTree A) -> UWTree A],
    used at [UWTree@{Set} Tree].  The [mk_pi] domain [nat] is late-checked
    at the abstract instance, then instantiated. *)
Definition nmc_uwt_name : kername := (MPfile [], "nmc_uwtree").
Definition nmc_uwt_view :=
 {| nbv_name := "UWTree"; nbv_captures := []; nbv_indices := []; nbv_sort := nmc_us;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("wnode", ncv_argument nm_name (Sort.sort_of_product Sort.type0 nmc_us) Sort.type0
        (nfv_product nm_name Sort.type0 nmc_us nmc_nat (nfv_recursive 0 [tRel 1])) (ncv_result [tRel 1]))] |}.
Definition nmc_uwt_block :=
  nested_declaration_block nmc_uwt_name (Polymorphic_ctx ([nAnon], UnivConstraintSet.empty))
    [nmc_uparameter] [nmc_uwt_view] [].
Definition nmc_uwt_env := [(nmc_uwt_name, InductiveDecl nmc_uwt_block); (nmc_nat_name, InductiveDecl nmc_nat_block)].
Definition nmc_uwtree_view :=
 {| nbv_name := "Tree"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("node", ncv_argument nm_name Sort.type0 Sort.type0
      (nfv_constant (tInd (mkInd nmc_uwt_name 0) [nmc_uset] [nrs_tree])) (ncv_result []))] |}.
Definition nmc_uwtree_block := nested_declaration_block nm_source Monomorphic_ctx [] [nmc_uwtree_view] [].
Example nmc_uwtree_copy_ok : mvp_copy_okb nmc_uwt_env nm_source nmb_target nmc_uwtree_block = true.
Proof. vm_compute. reflexivity. Qed.
Example nmc_uwtree_others_ok :
  mvp_source_okb nmc_uwtree_block && mvp_block_okb nmc_uwtree_block &&
  mvp_order_okb false nmc_uwt_env nm_source nmb_target nmc_uwtree_block &&
  mvp_fields_okb nmc_uwt_env nm_source nmb_target nmc_uwtree_block &&
  mvp_copies_validb nmc_uwt_env nm_source nmb_target nmc_uwtree_block &&
  mvp_copy_sorts_okb nmc_uwt_env nm_source nmb_target nmc_uwtree_block = true.
Proof. vm_compute. reflexivity. Qed.

(** [node : Box Tree -> (nat -> nat) -> Tree]: the late field is a function
    type, not an occurrence; the old trailing check rejects it. *)
Definition nmc_latefun_view :=
 {| nbv_name := "Tree"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("node", ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant (tInd nrs_box [] [nrs_tree]))
        (ncv_argument nm_name Sort.type0 Sort.type0
          (nfv_constant (tProd nm_name Sort.type0 Sort.type0 nmc_nat nmc_nat)) (ncv_result [])))] |}.
Definition nmc_latefun_block := nested_declaration_block nm_source Monomorphic_ctx [] [nmc_latefun_view] [].
Example nmc_latefun_old_rejected : mvp_occ_orderb nmc_mix_env nm_source nmc_latefun_block = false.
Proof. reflexivity. Qed.
Example nmc_latefun_keys :
  map (fun k => k.1.1) (mvp_keys nmc_mix_env nm_source nmb_target nmc_latefun_block) = [nm_target].
Proof. reflexivity. Qed.
