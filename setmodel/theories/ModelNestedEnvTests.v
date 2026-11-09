(* Distributed under the terms of the MIT license. *)
(** Tests for the B4 environment check [mvp_env_okb] of [ModelNestedEnv.v]:
    GuardTree over GuardBox passes, Tree over Rose over Box is rejected
    (Rose fails the copy restriction [mvp_copy_okb]); a source with plain
    block-free fields before its occurrence passes. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SetModel Require Import SetTheory NestedMutualSyntax NestedMutualSyntaxTests
  NestedMutualDeclarations NestedMutualDeclarationsTests NestedMutualBoxTests ModelNestedUniverseGuardTests
  NestedSupportedTarget NestedMvpCompile NestedMvpTarget NestedRepeatedSpecializationTests
  NestedMvpCompileTests ModelNestedGenv ModelNestedEnv.

(** [natbox (n : nat) : Type0 := nb], a container with a term parameter. *)
Definition dep_natbox_name : kername := (MPfile [], "dep_natbox").
Definition dep_natbox_param := {| nb_name := nm_name; nb_sort := Sort.type0; nb_type := nmc_nat |}.
Definition dep_natbox_view :=
 {| nbv_name := "natbox"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("nb", ncv_result [tRel 0])] |}.
Definition dep_natbox_block := nested_declaration_block dep_natbox_name Monomorphic_ctx [dep_natbox_param] [dep_natbox_view] [].
Definition dep_env := (dep_natbox_name, InductiveDecl dep_natbox_block) :: nmc_mix_env.
(** G3: [node (n : nat) (v : natbox n) (l : list Tree) : Tree], a later
    fixed field depending on an earlier fixed field. *)
Definition dep_tree_view :=
 {| nbv_name := "Tree"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("leaf", ncv_result []);
      ("node", ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant nmc_nat)
        (ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant (tInd (mkInd dep_natbox_name 0) [] [tRel 0]))
          (ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant (tInd (mkInd nmc_list_name 0) [] [nrs_tree])) (ncv_result []))))] |}.
Definition dep_tree_block := nested_declaration_block nm_source Monomorphic_ctx [] [dep_tree_view] [].
(** G3 restriction: [node (l : list Tree) (v : natbox l)] (ill-typed, but
    syntactically a field mentioning an occurrence field) is rejected by
    [mvp_deps_okb]. *)
Definition dep_bad_view :=
 {| nbv_name := "Tree"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("node", ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant (tInd (mkInd nmc_list_name 0) [] [nrs_tree]))
          (ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant (tInd (mkInd dep_natbox_name 0) [] [tRel 0])) (ncv_result [])))] |}.
Definition dep_bad_block := nested_declaration_block nm_source Monomorphic_ctx [] [dep_bad_view] [].
(** G4: an indexed body without genuine occurrence, mutual with a nested one:
    [T : nat -> Type0 := leaf : T 0 | node (n : nat) (u : U) (t : T n) : T (S n)
     with U : Type0 := mk : list U -> U]. *)
Definition idx_zero := tConstruct (mkInd nmc_nat_name 0) 0 [] [].
Definition idx_succ t := tConstruct (mkInd nmc_nat_name 0) 1 [] [t].
Definition idx_nat_binder := {| nb_name := nm_name; nb_sort := Sort.type0; nb_type := nmc_nat |}.
Definition idx_t_view (node_u : nested_field_view) :=
 {| nbv_name := "T"; nbv_captures := []; nbv_indices := [idx_nat_binder]; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("leaf", ncv_result [idx_zero]);
      ("node", ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant nmc_nat)
        (ncv_argument nm_name Sort.type0 Sort.type0 node_u
          (ncv_argument nm_name Sort.type0 Sort.type0 (nfv_recursive 0 [tRel 1])
            (ncv_result [idx_succ (tRel 2)]))))] |}.
Definition idx_u_view :=
 {| nbv_name := "U"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("mk", ncv_argument nm_name Sort.type0 Sort.type0
      (nfv_constant (tInd (mkInd nmc_list_name 0) [] [tInd (mkInd nm_source 1) [] []])) (ncv_result []))] |}.
Definition idx_block := nested_declaration_block nm_source Monomorphic_ctx []
  [idx_t_view (nfv_recursive 1 []); idx_u_view] [].
(** G4 restriction: the indexed constructor itself contains a genuine
    occurrence, [node (n : nat) (u : list U) (t : T n) : T (S n)]. *)
Definition idx_bad_block := nested_declaration_block nm_source Monomorphic_ctx []
  [idx_t_view (nfv_constant (tInd (mkInd nmc_list_name 0) [] [tInd (mkInd nm_source 1) [] []])); idx_u_view] [].

Module ModelNestedEnvTests (Import Z : IZFU) (Import C : ChoiceOp Z).
  Module Import E := ModelNestedEnv.ModelNestedEnv Z C.

  (** GuardTree = leaf | node (GuardBox GuardTree), over the plain GuardBox. *)
  Definition guard_env := (nm_source, InductiveDecl guard_tree_block) :: nmc_env.

  Example guard_tree_nested_ok : mvp_nested_okb nmc_env nm_source guard_tree_block = true.
  Proof. vm_compute. reflexivity. Qed.

  Example guard_env_ok : mvp_env_okb guard_env = true.
  Proof. vm_compute. reflexivity. Qed.

  (** Tree over Rose over Box: rejected. *)
  Definition rose_env := (nm_source, InductiveDecl nrs_tree_block) :: nrs_env.1.(declarations).

  Example rose_env_rejected : mvp_env_okb rose_env = false.
  Proof. vm_compute. reflexivity. Qed.
  (** The failing block is the new Tree block (its copy check rejects Rose). *)
  Example rose_tree_rejected : mvp_nested_okb nrs_env.1.(declarations) nm_source nrs_tree_block = false.
  Proof. vm_compute. reflexivity. Qed.
  (** Block-free fields before the first genuine occurrence are plain fixed
      fields (G13 fix): [node : list nat -> nat -> Box Tree -> Tree] is accepted
      and the compiled block has only the genuine Box key. *)
  Definition plain_env := (nm_source, InductiveDecl nmc_plain_block) :: nmc_mix_env.

  Example plain_tree_nested_ok : mvp_nested_okb nmc_mix_env nm_source nmc_plain_block = true.
  Proof. vm_compute. reflexivity. Qed.

  Example plain_env_ok : mvp_env_okb plain_env = true.
  Proof. vm_compute. reflexivity. Qed.

  Example plain_env_keys :
    map (fun k => k.1.1) (mvp_keys nmc_mix_env nm_source (mvp_target_name nmc_mix_env nm_source) nmc_plain_block) =
    [nm_target].
  Proof. vm_compute. reflexivity. Qed.
  (** [node : list nat -> list Tree -> Tree] (rejected before the fix). *)
  Definition ln_env := (nm_source, InductiveDecl nmc_ln_block) :: nmc_ln_env.
  Example ln_env_ok : mvp_env_okb ln_env = true.
  Proof. vm_compute. reflexivity. Qed.
  (** G1: fields after the occurrence: [node : Box Tree -> nat -> Tree]. *)
  (** [nmc_misordered] (a [Type0] field after [Box Tree], source in Type1)
      passes every check but [mvp_copy_okb]: like [nmc_bigtree] its key
      argument lives in Type1 while [Box]'s parameter has type Type0. *)
  Example misordered_copy_rejected : mvp_copy_okb nmc_env nm_source (mvp_target_name nmc_env nm_source) nmc_misordered = false.
  Proof. vm_compute. reflexivity. Qed.
  Example latenat_nested_ok : mvp_nested_okb nmc_mix_env nm_source nmc_latenat_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Definition latenat_env := (nm_source, InductiveDecl nmc_latenat_block) :: nmc_mix_env.
  Example latenat_env_ok : mvp_env_okb latenat_env = true.
  Proof. vm_compute. reflexivity. Qed.
  (** G1: [node : Box Tree -> (nat -> nat) -> Tree] (rejected before G1). *)
  Example latefun_nested_ok : mvp_nested_okb nmc_mix_env nm_source nmc_latefun_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Definition latefun_env := (nm_source, InductiveDecl nmc_latefun_block) :: nmc_mix_env.
  Example latefun_env_ok : mvp_env_okb latefun_env = true.
  Proof. vm_compute. reflexivity. Qed.
  (** G1: a container with a product recursive field,
      [Tree := node : WTree Tree -> Tree] with [WTree A := wnode : (nat -> WTree A) -> WTree A]. *)
  Example wtree_nested_ok : mvp_nested_okb nmc_wt_env nm_source nmc_wtree_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Definition wtree_env := (nm_source, InductiveDecl nmc_wtree_block) :: nmc_wt_env.
  Example wtree_env_ok : mvp_env_okb wtree_env = true.
  Proof. vm_compute. reflexivity. Qed.
  (** G1 x G2: polymorphic container with an [mk_pi] recursive field,
      [node : UWTree@{Set} Tree -> Tree]. *)
  Example uwt_container_env_ok : mvp_env_okb nmc_uwt_env = true.
  Proof. vm_compute. reflexivity. Qed.
  Example uwtree_nested_ok : mvp_nested_okb nmc_uwt_env nm_source nmc_uwtree_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Definition uwtree_env := (nm_source, InductiveDecl nmc_uwtree_block) :: nmc_uwt_env.
  Example uwtree_env_ok : mvp_env_okb uwtree_env = true.
  Proof. vm_compute. reflexivity. Qed.

  (** G2: universe-polymorphic container [list@{u}] instantiated at [Set]:
      [node : list@{Set} Tree -> Tree] is accepted, end to end. *)
  Definition ulist_env := (nm_source, InductiveDecl nmc_ulisttree_block) :: nmc_ulist_env.
  Example ulist_container_env_ok : mvp_env_okb nmc_ulist_env = true.
  Proof. vm_compute. reflexivity. Qed.
  Example ulist_tree_nested_ok : mvp_nested_okb nmc_ulist_env nm_source nmc_ulisttree_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example ulist_env_ok : mvp_env_okb ulist_env = true.
  Proof. vm_compute. reflexivity. Qed.
  (** A key instance mentioning a bound universe variable is rejected. *)
  Example uopen_tree_rejected : mvp_nested_okb nmc_ulist_env nm_source nmc_uopen_block = false.
  Proof. vm_compute. reflexivity. Qed.
  (** G2b restriction: a universe-polymorphic source is still rejected
      ([mvp_monomorphicb md] in [mvp_nested_transfer_okb]). *)
  Definition ptree_block :=
    nested_declaration_block nm_source (Polymorphic_ctx ([nAnon], UnivConstraintSet.empty)) []
      [nmc_ulisttree_view] [].
  Example ptree_rejected : mvp_nested_okb nmc_ulist_env nm_source ptree_block = false.
  Proof. vm_compute. reflexivity. Qed.
  (** G3: dependent fields. *)
  Example dep_container_env_ok : mvp_env_okb dep_env = true.
  Proof. vm_compute. reflexivity. Qed.
  Example dep_tree_deps_ok :
    mvp_deps_okb dep_env nm_source (mvp_target_name dep_env nm_source) dep_tree_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example dep_tree_nested_ok : mvp_nested_okb dep_env nm_source dep_tree_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example dep_tree_env_ok : mvp_env_okb ((nm_source, InductiveDecl dep_tree_block) :: dep_env) = true.
  Proof. vm_compute. reflexivity. Qed.
  Example dep_bad_deps_rejected :
    mvp_deps_okb dep_env nm_source (mvp_target_name dep_env nm_source) dep_bad_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example dep_bad_rejected : mvp_nested_okb dep_env nm_source dep_bad_block = false.
  Proof. vm_compute. reflexivity. Qed.
  (** G4: indexed source blocks. *)
  Example idx_nested_ok : mvp_nested_okb nmc_ln_env nm_source idx_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example idx_env_ok : mvp_env_okb ((nm_source, InductiveDecl idx_block) :: nmc_ln_env) = true.
  Proof. vm_compute. reflexivity. Qed.
  Example idx_bad_indexed_rejected :
    mvp_indexed_okb nmc_ln_env nm_source (mvp_target_name nmc_ln_env nm_source) idx_bad_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example idx_bad_rejected : mvp_nested_okb nmc_ln_env nm_source idx_bad_block = false.
  Proof. vm_compute. reflexivity. Qed.
End ModelNestedEnvTests.
