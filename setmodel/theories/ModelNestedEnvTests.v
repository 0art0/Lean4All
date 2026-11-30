(* Distributed under the terms of the MIT license. *)
(** Tests for the B4 environment check [mvp_env_okb] of [ModelNestedEnv.v]:
    GuardTree over GuardBox passes, Tree over Rose over Box is rejected
    (Rose fails the copy restriction [mvp_copy_okb]); a source with plain
    block-free fields before its occurrence passes. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SetModel Require Import SetTheory NestedMutualSyntax NestedMutualSyntaxTests
  NestedMutualDeclarations NestedMutualDeclarationsTests NestedMutualBoxTests ModelNestedUniverseGuardTests
  NestedSupportedTarget NestedMvpIContainer NestedMvpCompile NestedMvpTarget NestedRepeatedSpecializationTests
  NestedMvpCompileTests NestedMvpInfer NestedMvpNorm NestedMvpNormPass NestedMvpStripPass ModelNestedGenv ModelNestedEnv.
(* E2: the checks of this file are stated at the external inputs that refuse
   every lift ([mvp_orc_none]), i.e. at the gate as it was before E2. *)
#[local] Existing Instance NestedMvpInfer.mvp_orc_none.
#[local] Existing Instance NestedMvpInfer.mvp_up_none_sound.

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
(** G7a (a G4 restriction until then, the block was called [idx_bad_block]):
    the indexed constructor itself contains a genuine occurrence, and its
    later field and result index mention the leading field,
    [node (n : nat) (u : list U) (t : T n) : T (S n)]. *)
Definition idx_list_u := nfv_constant (tInd (mkInd nmc_list_name 0) [] [tInd (mkInd nm_source 1) [] []]).
Definition idx_mixed_block := nested_declaration_block nm_source Monomorphic_ctx []
  [idx_t_view idx_list_u; idx_u_view] [].
(** G7a, first-version restrictions.  [idx_node_block node] is the block
    above with [node] as the second constructor of [T]. *)
Definition idx_arg := ncv_argument nm_name Sort.type0 Sort.type0.
Definition idx_node_block (node : nested_constructor_view) :=
  nested_declaration_block nm_source Monomorphic_ctx []
    [{| nbv_name := "T"; nbv_captures := []; nbv_indices := [idx_nat_binder]; nbv_sort := Sort.type0;
        nbv_elimination := IntoAny; nbv_relevance := Relevant;
        nbv_constructors := [("leaf", ncv_result [idx_zero]); ("node", node)] |}; idx_u_view] [].
(** A later field mentions a field after the first genuine occurrence:
    [node (u : list U) (n : nat) (t : T n) : T (S n)]. *)
Definition idx_late_dep_block := idx_node_block
  (idx_arg idx_list_u (idx_arg (nfv_constant nmc_nat) (idx_arg (nfv_recursive 0 [tRel 0])
    (ncv_result [idx_succ (tRel 1)])))).
(** A later field outside the [mvp_infer] fragment (an application):
    [node (n : nat) (u : list U) (t : T ((fun x => x) n)) : T (S n)]. *)
Definition idx_id_app t :=
  tApp nm_name Sort.type0 Sort.type0 nmc_nat nmc_nat (tLambda nm_name Sort.type0 Sort.type0 nmc_nat nmc_nat (tRel 0)) t.
Definition idx_late_app_block := idx_node_block
  (idx_arg (nfv_constant nmc_nat) (idx_arg idx_list_u (idx_arg (nfv_recursive 0 [idx_id_app (tRel 1)])
    (ncv_result [idx_succ (tRel 2)])))).
(** A result index mentions a field after the first genuine occurrence:
    [node (n : nat) (u : list U) (m : nat) (t : T n) : T (S m)]; with result
    [T (S n)] the block is accepted. *)
Definition idx_res_block (r : nat) := idx_node_block
  (idx_arg (nfv_constant nmc_nat) (idx_arg idx_list_u (idx_arg (nfv_constant nmc_nat)
    (idx_arg (nfv_recursive 0 [tRel 2]) (ncv_result [idx_succ (tRel r)]))))).
(** A result index outside the [mvp_infer] fragment:
    [node (n : nat) (u : list U) (t : T n) : T ((fun x => x) n)]. *)
Definition idx_res_app_block := idx_node_block
  (idx_arg (nfv_constant nmc_nat) (idx_arg idx_list_u (idx_arg (nfv_recursive 0 [tRel 1])
    (ncv_result [idx_id_app (tRel 2)])))).

(** G7d: result indices in the [mvp_infer_app] fragment (capture mode).
    [idx_fn : nat -> nat] is a constant with a body; the result index of
    [node (n : nat) (u : list U) : T (idx_fn n)] is an annotated
    application of it. *)
Definition idx_fn_name : kername := (MPfile [], "idx_fn").
Definition idx_fn_decl : constant_body :=
  {| cst_type := tProd nm_name Sort.type0 Sort.type0 nmc_nat nmc_nat;
     cst_body := Some (tLambda nm_name Sort.type0 Sort.type0 nmc_nat nmc_nat (tRel 0));
     cst_universes := Monomorphic_ctx; cst_relevance := Relevant; cst_quot := None ; cst_height := 0 ; cst_abbrev := false; cst_opaque := false |}.
Definition idx_fn_app t := tApp nm_name Sort.type0 Sort.type0 nmc_nat nmc_nat (tConst idx_fn_name []) t.
Definition idx_fn_env := (idx_fn_name, ConstantDecl idx_fn_decl) :: nmc_ln_env.
Definition idx_res_fn_block := idx_node_block
  (idx_arg (nfv_constant nmc_nat) (idx_arg idx_list_u (ncv_result [idx_fn_app (tRel 1)]))).
(** The same with a wrong annotation on the application (domain sort
    [Type1]): rejected, the annotations are checked. *)
Definition idx_res_fn_bad_block := idx_node_block
  (idx_arg (nfv_constant nmc_nat) (idx_arg idx_list_u
    (ncv_result [tApp nm_name Sort.type1 Sort.type0 nmc_nat nmc_nat (tConst idx_fn_name []) (tRel 1)]))).
(** A constraint-free universe-polymorphic declaration,
    [polybox@{u} (A : Type@{u}) : Type@{u} := pbx : A -> polybox A], used at
    [polybox@{Set} nat] as the index type of the block:
    [T : polybox nat -> Type0 := leaf : T (pbx 0)
       | node (n : nat) (u : list U) : T (pbx n)]
    ([mvp_poly_inst]).  [polybox_block cs] declares it with the constraints
    [cs]; a constrained declaration is refused (first-version restriction). *)
Definition polybox_name : kername := (MPfile [], "polybox").
Definition polybox_view :=
 {| nbv_name := "polybox"; nbv_captures := []; nbv_indices := []; nbv_sort := nmc_us;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("pbx", ncv_argument nm_name nmc_us nmc_us (nfv_constant (tRel 0)) (ncv_result [tRel 1]))] |}.
Definition polybox_block (cs : UnivConstraintSet.t) :=
  nested_declaration_block polybox_name (Polymorphic_ctx ([nAnon], cs)) [nmc_uparameter] [polybox_view] [].
Definition polybox_env := (polybox_name, InductiveDecl (polybox_block UnivConstraintSet.empty)) :: idx_fn_env.
Definition polybox_cstr_env :=
  (polybox_name, InductiveDecl (polybox_block (UnivConstraintSet.singleton (nmc_ul, UnivConstraintType.ConstraintType.Le, nmc_ul)))) :: idx_fn_env.
Definition polybox_nat := tInd (mkInd polybox_name 0) [nmc_uset] [nmc_nat].
Definition polybox_mk t := tConstruct (mkInd polybox_name 0) 0 [nmc_uset] [nmc_nat; t].
Definition idx_poly_block (node : nested_constructor_view) :=
  nested_declaration_block nm_source Monomorphic_ctx []
    [{| nbv_name := "T"; nbv_captures := [];
        nbv_indices := [{| nb_name := nm_name; nb_sort := Sort.type0; nb_type := polybox_nat |}];
        nbv_sort := Sort.type0; nbv_elimination := IntoAny; nbv_relevance := Relevant;
        nbv_constructors := [("leaf", ncv_result [polybox_mk idx_zero]); ("node", node)] |}; idx_u_view] [].
Definition idx_res_poly_block := idx_poly_block
  (idx_arg (nfv_constant nmc_nat) (idx_arg idx_list_u (ncv_result [polybox_mk (tRel 1)]))).
(** Both: [node (n : nat) (u : list U) : T (pbx (idx_fn n))]. *)
Definition idx_res_poly_fn_block := idx_poly_block
  (idx_arg (nfv_constant nmc_nat) (idx_arg idx_list_u (ncv_result [polybox_mk (idx_fn_app (tRel 1))]))).

(** G7d-2: the remaining index checks of capture mode read applications and
    constraint-free polymorphic instances.  A container indexed by a
    polymorphic type, with applied indices:
    [pvec (A : Type0) : polybox@{Set} nat -> Type0 := pvnil : pvec A (pbx 0)
       | pvcons (n : nat) (a : A) (v : pvec A (pbx n)) : pvec A (pbx (idx_fn n))]. *)
Definition pvec_name : kername := (MPfile [], "pvec").
Definition polybox_binder := {| nb_name := nm_name; nb_sort := Sort.type0; nb_type := polybox_nat |}.
Definition pvec_view :=
 {| nbv_name := "pvec"; nbv_captures := []; nbv_indices := [polybox_binder]; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("pvnil", ncv_result [tRel 0; polybox_mk idx_zero]);
      ("pvcons", idx_arg (nfv_constant nmc_nat)
        (idx_arg (nfv_constant (tRel 1))
          (idx_arg (nfv_recursive 0 [tRel 2; polybox_mk (tRel 1)])
            (ncv_result [tRel 3; polybox_mk (idx_fn_app (tRel 2))]))))] |}.
Definition pvec_block := nested_declaration_block pvec_name Monomorphic_ctx [nmd_parameter] [pvec_view] [].
Definition pvec_env := (pvec_name, InductiveDecl pvec_block) :: polybox_env.
Definition pvec_cstr_env := (pvec_name, InductiveDecl pvec_block) :: polybox_cstr_env.
(** [Tree := leaf | node (n : nat) (v : pvec Tree idx)]. *)
Definition pvtree_block (idx : term) := nested_declaration_block nm_source Monomorphic_ctx []
 [{| nbv_name := "Tree"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
     nbv_elimination := IntoAny; nbv_relevance := Relevant;
     nbv_constructors := [("leaf", ncv_result []);
       ("node", idx_arg (nfv_constant nmc_nat)
         (idx_arg (nfv_constant (tInd (mkInd pvec_name 0) [] [nrs_tree; idx])) (ncv_result [])))] |}] [].
Definition pvtree_var_block := pvtree_block (polybox_mk (tRel 0)).
Definition pvtree_fn_block := pvtree_block (polybox_mk (idx_fn_app (tRel 0))).
(** Ill-typed index argument ([nat] where [polybox nat] is expected), and a
    lambda-headed application. *)
Definition pvtree_illtyped_block := pvtree_block (tRel 0).
Definition pvtree_redex_block := pvtree_block (polybox_mk (idx_id_app (tRel 0))).
(** A late field: [node (n : nat) (u : list U) (t : T (idx_fn n)) : T (S n)]. *)
Definition idx_late_fn_block := idx_node_block
  (idx_arg (nfv_constant nmc_nat) (idx_arg idx_list_u (idx_arg (nfv_recursive 0 [idx_fn_app (tRel 1)])
    (ncv_result [idx_succ (tRel 2)])))).
(** An index type over a container parameter (G7e):
    [avec (A : Type0) : list A -> Type0 := avnil : avec A nil]. *)
Definition avec_name : kername := (MPfile [], "avec").
Definition avec_view :=
 {| nbv_name := "avec"; nbv_captures := [];
    nbv_indices := [{| nb_name := nm_name; nb_sort := Sort.type0; nb_type := tInd (mkInd nmc_list_name 0) [] [tRel 0] |}];
    nbv_sort := Sort.type0; nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("avnil", ncv_result [tRel 0; tConstruct (mkInd nmc_list_name 0) 0 [] [tRel 0]])] |}.
Definition avec_block := nested_declaration_block avec_name Monomorphic_ctx [nmd_parameter] [avec_view] [].
(** Item 6 (scoped): an index type over a container parameter, read at the
    key.  An [All]-like container,
    [allv (A B : Type0) : list A -> Type0 := avnil : allv A B nil
       | avcons (a : A) (b : B) (l : list A) (v : allv A B l) : allv A B (cons a l)].
    At the key [(allv, [nat; Tree])] its index context is [(_ : list nat)],
    closed: accepted in capture mode. *)
Definition allv_name : kername := (MPfile [], "allv").
Definition allv_list t := tInd (mkInd nmc_list_name 0) [] [t].
Definition allv_nil t := tConstruct (mkInd nmc_list_name 0) 0 [] [t].
Definition allv_cons t a l := tConstruct (mkInd nmc_list_name 0) 1 [] [t; a; l].
Definition allv_view :=
 {| nbv_name := "allv"; nbv_captures := [];
    nbv_indices := [{| nb_name := nm_name; nb_sort := Sort.type0; nb_type := allv_list (tRel 1) |}];
    nbv_sort := Sort.type0; nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("avnil", ncv_result [tRel 1; tRel 0; allv_nil (tRel 1)]);
      ("avcons", idx_arg (nfv_constant (tRel 1)) (idx_arg (nfv_constant (tRel 1))
        (idx_arg (nfv_constant (allv_list (tRel 3)))
          (idx_arg (nfv_recursive 0 [tRel 4; tRel 3; tRel 0])
            (ncv_result [tRel 5; tRel 4; allv_cons (tRel 5) (tRel 3) (tRel 1)])))))] |}.
Definition allv_block := nested_declaration_block allv_name Monomorphic_ctx [nmd_parameter; nmd_parameter] [allv_view] [].
(** A container whose index type mentions a TERM parameter,
    [cvec (m : nat) (B : Type0) : pvec nat (pbx m) -> Type0
       := cv (x : pvec nat (pbx m)) (b : B) : cvec m B x]. *)
Definition allv_pvec_nat t := tInd (mkInd pvec_name 0) [] [nmc_nat; polybox_mk t].
Definition cvec_name : kername := (MPfile [], "cvec").
Definition cvec_view :=
 {| nbv_name := "cvec"; nbv_captures := [];
    nbv_indices := [{| nb_name := nm_name; nb_sort := Sort.type0; nb_type := allv_pvec_nat (tRel 1) |}];
    nbv_sort := Sort.type0; nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("cv", idx_arg (nfv_constant (allv_pvec_nat (tRel 1)))
       (idx_arg (nfv_constant (tRel 1)) (ncv_result [tRel 3; tRel 2; tRel 1])))] |}.
Definition cvec_block := nested_declaration_block cvec_name Monomorphic_ctx [idx_nat_binder; nmd_parameter] [cvec_view] [].
Definition allv_env := (cvec_name, InductiveDecl cvec_block) :: (allv_name, InductiveDecl allv_block) :: pvec_env.
Definition allv_tree (node : nested_constructor_view) := nested_declaration_block nm_source Monomorphic_ctx []
 [{| nbv_name := "Tree"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
     nbv_elimination := IntoAny; nbv_relevance := Relevant;
     nbv_constructors := [("leaf", ncv_result []); ("node", node)] |}] [].
(** Accepted: [node (l : list nat) (v : allv nat Tree l)],
    [node (v : allv nat Tree nil)] and, with a closed term argument,
    [node (x : pvec nat (pbx 0)) (v : cvec 0 Tree x)] (index context
    [(_ : pvec nat (pbx 0))]). *)
Definition allv_var_block := allv_tree
  (idx_arg (nfv_constant (allv_list nmc_nat))
    (idx_arg (nfv_constant (tInd (mkInd allv_name 0) [] [nmc_nat; nrs_tree; tRel 0])) (ncv_result []))).
Definition allv_nil_block := allv_tree
  (idx_arg (nfv_constant (tInd (mkInd allv_name 0) [] [nmc_nat; nrs_tree; allv_nil nmc_nat])) (ncv_result [])).
Definition cvec_closed_block := allv_tree
  (idx_arg (nfv_constant (allv_pvec_nat idx_zero))
    (idx_arg (nfv_constant (tInd (mkInd cvec_name 0) [] [idx_zero; nrs_tree; tRel 0])) (ncv_result []))).
(** Rejected (the restriction of the scoped item 6: the index context read
    at the key must be closed and typed without the block).  A capture in
    an index type, [node (n : nat) (x : pvec nat (pbx n)) (v : cvec n Tree x)],
    index context [(_ : pvec nat (pbx n))]; and an ill-typed index argument,
    [node (n : nat) (v : allv nat Tree n)]. *)
Definition cvec_cap_block := allv_tree
  (idx_arg (nfv_constant nmc_nat) (idx_arg (nfv_constant (allv_pvec_nat (tRel 0)))
    (idx_arg (nfv_constant (tInd (mkInd cvec_name 0) [] [tRel 1; nrs_tree; tRel 0])) (ncv_result [])))).
Definition allv_illtyped_block := allv_tree
  (idx_arg (nfv_constant nmc_nat)
    (idx_arg (nfv_constant (tInd (mkInd allv_name 0) [] [nmc_nat; nrs_tree; tRel 0])) (ncv_result []))).

(** E1, smallest instance: conversion certificates at result indices.
    Abbreviations: [cva_natalias : Type0 := nat],
    [cva_natalias2 : Type0 := cva_natalias], [cva_listalias : Type0 := list nat],
    [cva_natax : Type0] (no body) and [cva_natalias1 : Type1 := nat] (the
    declared sort is not the sort of the comparison).
    [cva_block s A] is [T : nat -> Type0 := leaf : T 0 | node (n : A) (u : list U) : T n]
    with [A] at sort [s]: the result index [n] has type [A] where [nat] is
    expected. *)
Definition cva_const (ty : term) (body : option term) : constant_body :=
  {| cst_type := ty; cst_body := body; cst_universes := Monomorphic_ctx; cst_relevance := Relevant; cst_quot := None ; cst_height := 0 ; cst_abbrev := false; cst_opaque := false |}.
Definition cva_natalias_name : kername := (MPfile [], "cva_natalias").
Definition cva_natalias2_name : kername := (MPfile [], "cva_natalias2").
Definition cva_listalias_name : kername := (MPfile [], "cva_listalias").
Definition cva_natax_name : kername := (MPfile [], "cva_natax").
Definition cva_natalias1_name : kername := (MPfile [], "cva_natalias1").
Definition cva_natalias := tConst cva_natalias_name [].
Definition cva_env :=
  (cva_natalias2_name, ConstantDecl (cva_const (tSort Sort.type0) (Some cva_natalias))) ::
  (cva_natalias1_name, ConstantDecl (cva_const (tSort Sort.type1) (Some nmc_nat))) ::
  (cva_natax_name, ConstantDecl (cva_const (tSort Sort.type0) None)) ::
  (cva_listalias_name, ConstantDecl (cva_const (tSort Sort.type0) (Some (tInd (mkInd nmc_list_name 0) [] [nmc_nat])))) ::
  (cva_natalias_name, ConstantDecl (cva_const (tSort Sort.type0) (Some nmc_nat))) :: nmc_ln_env.
Definition cva_block (s : Sort.t) (A : term) := idx_node_block
  (ncv_argument nm_name s Sort.type0 (nfv_constant A) (idx_arg idx_list_u (ncv_result [tRel 1]))).
(** Control shape: the same field, not used as an index,
    [node (n : A) (u : list U) : T 0]. *)
Definition cva_ctrl_block (s : Sort.t) (A : term) := idx_node_block
  (ncv_argument nm_name s Sort.type0 (nfv_constant A) (idx_arg idx_list_u (ncv_result [idx_zero]))).
(** The abbreviation on the expected side: the index binder of the block is
    [cva_natalias], so every result index ([0 : nat], [n : nat]) is compared
    with it: [T : cva_natalias -> Type0 := leaf : T 0 | node (n : nat) (u : list U) : T n]. *)
Definition cva_right_block :=
  nested_declaration_block nm_source Monomorphic_ctx []
    [{| nbv_name := "T"; nbv_captures := [];
        nbv_indices := [{| nb_name := nm_name; nb_sort := Sort.type0; nb_type := cva_natalias |}];
        nbv_sort := Sort.type0; nbv_elimination := IntoAny; nbv_relevance := Relevant;
        nbv_constructors := [("leaf", ncv_result [idx_zero]);
          ("node", idx_arg (nfv_constant nmc_nat) (idx_arg idx_list_u (ncv_result [tRel 1])))] |}; idx_u_view] [].

(** E1 step 1: conversion at the comparison sites inside the inference.
    [cvi_succ_block A] is [node (n : A) (u : list U) : T (S n)]: the
    comparison is at the argument of the constructor [S] (the telescope
    loop).  [cvi_fn_block A] is [node (n : A) (u : list U) : T (idx_fn n)]:
    the comparison is at the argument of an application.
    [cvi_arrow : Type0 := nat -> nat] and [cvi_f : cvi_arrow] (no body);
    [cvi_farrow_block] is [node (n : nat) (u : list U) : T (cvi_f n)]: the
    comparison is at the type of the function of an application.
    [cvi_g : cva_listalias] makes the same shape ill-typed. *)
Definition cvi_arrow_name : kername := (MPfile [], "cvi_arrow").
Definition cvi_f_name : kername := (MPfile [], "cvi_f").
Definition cvi_g_name : kername := (MPfile [], "cvi_g").
Definition cvi_env :=
  (cvi_g_name, ConstantDecl (cva_const (tConst cva_listalias_name []) None)) ::
  (cvi_f_name, ConstantDecl (cva_const (tConst cvi_arrow_name []) None)) ::
  (cvi_arrow_name, ConstantDecl (cva_const (tSort Sort.type0)
     (Some (tProd nm_name Sort.type0 Sort.type0 nmc_nat nmc_nat)))) ::
  (idx_fn_name, ConstantDecl idx_fn_decl) :: cva_env.
Definition cvi_succ_block (s : Sort.t) (A : term) := idx_node_block
  (ncv_argument nm_name s Sort.type0 (nfv_constant A) (idx_arg idx_list_u (ncv_result [idx_succ (tRel 1)]))).
Definition cvi_fn_block (s : Sort.t) (A : term) := idx_node_block
  (ncv_argument nm_name s Sort.type0 (nfv_constant A) (idx_arg idx_list_u (ncv_result [idx_fn_app (tRel 1)]))).
Definition cvi_farrow_block (f : kername) := idx_node_block
  (idx_arg (nfv_constant nmc_nat) (idx_arg idx_list_u
    (ncv_result [tApp nm_name Sort.type0 Sort.type0 nmc_nat nmc_nat (tConst f []) (tRel 1)]))).

(** E1 step 2: congruence steps.  [cvc_ix_block I A] is
    [T : I -> Type0 := node (x : A) (u : list U) : T x]: the result index
    [x : A] is compared with [I].  [cvc_listalias2 : Type0 := list cva_natalias];
    [cvc_P], [cvc_Q : Type0 -> Type0] have no body. *)
Definition cvc_s1 := Sort.super Sort.type0.
Definition cvc_listalias2_name : kername := (MPfile [], "cvc_listalias2").
Definition cvc_P_name : kername := (MPfile [], "cvc_P").
Definition cvc_Q_name : kername := (MPfile [], "cvc_Q").
Definition cvc_list t := tInd (mkInd nmc_list_name 0) [] [t].
Definition cvc_arrow := tProd nm_name cvc_s1 cvc_s1 (tSort Sort.type0) (tSort Sort.type0).
Definition cvc_app (F : kername) t := tApp nm_name cvc_s1 cvc_s1 (tSort Sort.type0) (tSort Sort.type0) (tConst F []) t.
Definition cvc_env :=
  (cvc_Q_name, ConstantDecl (cva_const cvc_arrow None)) ::
  (cvc_P_name, ConstantDecl (cva_const cvc_arrow None)) ::
  (cvc_listalias2_name, ConstantDecl (cva_const (tSort Sort.type0) (Some (cvc_list cva_natalias)))) :: cva_env.
Definition cvc_ix_block (I A : term) :=
  nested_declaration_block nm_source Monomorphic_ctx []
    [{| nbv_name := "T"; nbv_captures := [];
        nbv_indices := [{| nb_name := nm_name; nb_sort := Sort.type0; nb_type := I |}];
        nbv_sort := Sort.type0; nbv_elimination := IntoAny; nbv_relevance := Relevant;
        nbv_constructors := [("node", idx_arg (nfv_constant A) (idx_arg idx_list_u (ncv_result [tRel 1])))] |};
     idx_u_view] [].

(** E1 step 3: the copy-side and occurrence telescopes up to conversion.
    Over [cva_env] with [vec]:
    - occurrence index, [cvl_occ_block s A] is
      [Tree := leaf | node (n : A) (v : vec Tree n)]: the index argument
      [n : A] is compared with the index type [nat] of [vec];
    - copy lead, [cvl_lvec_block X] is the container
      [cvl_lvec (A : Type0) : nat -> Type0 := lnil : cvl_lvec A 0
         | lcons (n : X) (a : A) (v : cvl_lvec A n) : cvl_lvec A (S n)]
      (the index arguments [n] and [S n] inside the container), used by
      [cvl_lead_tree], [Tree := leaf | node (n : nat) (v : cvl_lvec Tree n)];
    - container index context, [cvl_ivec_block X] is
      [cvl_ivec (A : Type0) : forall m : X, vec nat m -> Type0
         := inil : cvl_ivec A 0 (vnil nat)]
      (the type [vec nat m] of the second index, with [m : X]), used by
      [cvl_ix_tree], [Tree := leaf | node (v : cvl_ivec Tree 0 (vnil nat))]. *)
Definition cvl_vec := (MPfile [], "vec").
Definition cvl_env := (cvl_vec, InductiveDecl
  (nested_declaration_block cvl_vec Monomorphic_ctx [nmd_parameter]
    [{| nbv_name := "vec"; nbv_captures := []; nbv_indices := [idx_nat_binder]; nbv_sort := Sort.type0;
        nbv_elimination := IntoAny; nbv_relevance := Relevant;
        nbv_constructors := [("vnil", ncv_result [tRel 0; idx_zero]);
          ("vcons", idx_arg (nfv_constant nmc_nat) (idx_arg (nfv_constant (tRel 1))
            (idx_arg (nfv_recursive 0 [tRel 2; tRel 1]) (ncv_result [tRel 3; idx_succ (tRel 2)]))))] |}] [])) :: cva_env.
Definition cvl_occ_block (s : Sort.t) (A : term) := allv_tree
  (ncv_argument nm_name s Sort.type0 (nfv_constant A)
    (idx_arg (nfv_constant (tInd (mkInd cvl_vec 0) [] [nrs_tree; tRel 0])) (ncv_result []))).
Definition cvl_lvec_name : kername := (MPfile [], "cvl_lvec").
Definition cvl_lvec_block (X : term) := nested_declaration_block cvl_lvec_name Monomorphic_ctx [nmd_parameter]
 [{| nbv_name := "cvl_lvec"; nbv_captures := []; nbv_indices := [idx_nat_binder]; nbv_sort := Sort.type0;
     nbv_elimination := IntoAny; nbv_relevance := Relevant;
     nbv_constructors := [("lnil", ncv_result [tRel 0; idx_zero]);
       ("lcons", idx_arg (nfv_constant X) (idx_arg (nfv_constant (tRel 1))
         (idx_arg (nfv_recursive 0 [tRel 2; tRel 1]) (ncv_result [tRel 3; idx_succ (tRel 2)]))))] |}] [].
Definition cvl_lead_env (X : term) := (cvl_lvec_name, InductiveDecl (cvl_lvec_block X)) :: cva_env.
Definition cvl_lead_tree := allv_tree
  (idx_arg (nfv_constant nmc_nat)
    (idx_arg (nfv_constant (tInd (mkInd cvl_lvec_name 0) [] [nrs_tree; tRel 0])) (ncv_result []))).
Definition cvl_ivec_name : kername := (MPfile [], "cvl_ivec").
Definition cvl_vnil := tConstruct (mkInd cvl_vec 0) 0 [] [nmc_nat].
Definition cvl_ivec_block (X : term) := nested_declaration_block cvl_ivec_name Monomorphic_ctx [nmd_parameter]
 [{| nbv_name := "cvl_ivec"; nbv_captures := [];
     nbv_indices := [{| nb_name := nm_name; nb_sort := Sort.type0; nb_type := X |};
                     {| nb_name := nm_name; nb_sort := Sort.type0; nb_type := tInd (mkInd cvl_vec 0) [] [nmc_nat; tRel 0] |}];
     nbv_sort := Sort.type0; nbv_elimination := IntoAny; nbv_relevance := Relevant;
     nbv_constructors := [("inil", ncv_result [tRel 0; idx_zero; cvl_vnil])] |}] [].
Definition cvl_ix_env (X : term) := (cvl_ivec_name, InductiveDecl (cvl_ivec_block X)) :: cvl_env.
Definition cvl_ix_tree := allv_tree
  (idx_arg (nfv_constant (tInd (mkInd cvl_ivec_name 0) [] [nrs_tree; idx_zero; cvl_vnil])) (ncv_result [])).

(** G7b-1 (B9): a key argument naming the block at closed index arguments.
    [T : nat -> Type0 := leaf : T 0 | node (l : list (T 0)) : T 1]. *)
Definition kidx_list a := nfv_constant (tInd (mkInd nmc_list_name 0) [] [a]).
Definition kidx_at i := tInd (mkInd nm_source 0) [] [i].
Definition kidx_block (node : nested_constructor_view) :=
  nested_declaration_block nm_source Monomorphic_ctx []
    [{| nbv_name := "T"; nbv_captures := []; nbv_indices := [idx_nat_binder]; nbv_sort := Sort.type0;
        nbv_elimination := IntoAny; nbv_relevance := Relevant;
        nbv_constructors := [("leaf", ncv_result [idx_zero]); ("node", node)] |}] [].
Definition kidx_closed_block := kidx_block
  (idx_arg (kidx_list (kidx_at idx_zero)) (ncv_result [idx_succ idx_zero])).
(** Together with G7a:
    [node (n : nat) (l : list (T 1)) (t : T n) : T (S n)]. *)
Definition kidx_mixed_block := kidx_block
  (idx_arg (nfv_constant nmc_nat) (idx_arg (kidx_list (kidx_at (idx_succ idx_zero)))
    (idx_arg (nfv_recursive 0 [tRel 1]) (ncv_result [idx_succ (tRel 2)])))).
(** The index argument is an earlier field (G7b-2, captured index
    arguments, accepted in the capture mode):
    [node (n : nat) (l : list (T n)) : T (S n)]. *)
Definition kidx_cap_block := kidx_block
  (idx_arg (nfv_constant nmc_nat) (idx_arg (kidx_list (kidx_at (tRel 0))) (ncv_result [idx_succ (tRel 1)]))).
(** An index argument outside the [mvp_infer] fragment:
    [node (l : list (T ((fun x => x) 0))) : T 1]. *)
Definition kidx_app_block := kidx_block
  (idx_arg (kidx_list (kidx_at (idx_id_app idx_zero))) (ncv_result [idx_succ idx_zero])).
(** An ill-typed index argument: [node (l : list (T nat)) : T 1]. *)
Definition kidx_illtyped_block := kidx_block
  (idx_arg (kidx_list (kidx_at nmc_nat)) (ncv_result [idx_succ idx_zero])).
(** A lambda key argument over an indexed body:
    [node (b : pfbox (fun _ : nat => T 0)) : T 1]. *)
Definition kidx_lam_block := kidx_block
  (idx_arg (nfv_constant (tInd (mkInd (MPfile [], "pfbox") 0) []
     [tLambda nm_name Sort.type0 Sort.type1 nmc_nat (tSort Sort.type0) (kidx_at idx_zero)]))
    (ncv_result [idx_succ idx_zero])).

(** G7b-2 (B9, second stage): index arguments over captured fields.
    [node (n : nat) (l : list (T (S n))) : T (S (S n))]. *)
Definition kidx_cap_succ_block := kidx_block
  (idx_arg (nfv_constant nmc_nat) (idx_arg (kidx_list (kidx_at (idx_succ (tRel 0))))
    (ncv_result [idx_succ (idx_succ (tRel 1))]))).
(** Two occurrences of the same copy at different captures, with G7a:
    [node (n m : nat) (l : list (T n)) (l' : list (T m)) (t : T n) : T (S m)]. *)
Definition kidx_cap_two_block := kidx_block
  (idx_arg (nfv_constant nmc_nat) (idx_arg (nfv_constant nmc_nat)
    (idx_arg (kidx_list (kidx_at (tRel 1))) (idx_arg (kidx_list (kidx_at (tRel 1)))
      (idx_arg (nfv_recursive 0 [tRel 3]) (ncv_result [idx_succ (tRel 3)])))))).
(** The field in the index argument is not a fixed field:
    [node (l0 : list (T 0)) (l : list (T l0)) : T 1]. *)
Definition kidx_cap_nonfixed_block := kidx_block
  (idx_arg (kidx_list (kidx_at idx_zero)) (idx_arg (kidx_list (kidx_at (tRel 0)))
    (ncv_result [idx_succ idx_zero]))).
(** An index argument over a field, outside the [mvp_infer] fragment:
    [node (n : nat) (l : list (T ((fun x => x) n))) : T (S n)]. *)
Definition kidx_cap_app_block := kidx_block
  (idx_arg (nfv_constant nmc_nat) (idx_arg (kidx_list (kidx_at (idx_id_app (tRel 0))))
    (ncv_result [idx_succ (tRel 1)]))).
(** An ill-typed index argument over a field:
    [node (m : list nat) (l : list (T m)) : T 1]. *)
Definition kidx_cap_illtyped_block := kidx_block
  (idx_arg (nfv_constant (tInd (mkInd nmc_list_name 0) [] [nmc_nat])) (idx_arg (kidx_list (kidx_at (tRel 0)))
    (ncv_result [idx_succ idx_zero]))).
(** A lambda key argument whose body mentions a field (G7c):
    [node (n : nat) (b : pfbox (fun _ : nat => T n)) : T (S n)]. *)
Definition kidx_cap_lam_block := kidx_block
  (idx_arg (nfv_constant nmc_nat) (idx_arg (nfv_constant (tInd (mkInd (MPfile [], "pfbox") 0) []
     [tLambda nm_name Sort.type0 Sort.type1 nmc_nat (tSort Sort.type0) (kidx_at (tRel 1))]))
    (ncv_result [idx_succ (tRel 1)]))).

(** G5 stage 2: indexed containers.
    [vec (A : Type0) : nat -> Type0 := vnil : vec A 0
       | vcons (n : nat) (a : A) (v : vec A n) : vec A (S n)]. *)
Definition vec_name : kername := (MPfile [], "vec").
Definition vec_view :=
 {| nbv_name := "vec"; nbv_captures := []; nbv_indices := [idx_nat_binder]; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("vnil", ncv_result [tRel 0; idx_zero]);
      ("vcons", ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant nmc_nat)
        (ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant (tRel 1))
          (ncv_argument nm_name Sort.type0 Sort.type0 (nfv_recursive 0 [tRel 2; tRel 1])
            (ncv_result [tRel 3; idx_succ (tRel 2)]))))] |}.
Definition vec_block := nested_declaration_block vec_name Monomorphic_ctx [nmd_parameter] [vec_view] [].
Definition vec_env := (vec_name, InductiveDecl vec_block) :: nmc_mix_env.
(** [Tree := leaf | node (n : nat) (v : vec Tree n)]. *)
Definition vtree_node (idx : term) :=
 {| nbv_name := "Tree"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("leaf", ncv_result []);
      ("node", ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant nmc_nat)
        (ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant (tInd (mkInd vec_name 0) [] [nrs_tree; idx]))
          (ncv_result [])))] |}.
Definition vtree_block := nested_declaration_block nm_source Monomorphic_ctx [] [vtree_node (tRel 0)] [].
(** [vlist (A : Type0) : list nat -> Type0 := vlnil : vlist A nil
       | vlcons (x : nat) (l : list nat) (a : A) (v : vlist A l) : vlist A (x :: l)]. *)
Definition vlist_name : kername := (MPfile [], "vlist").
Definition ln_type := tInd (mkInd nmc_list_name 0) [] [nmc_nat].
Definition ln_nil := tConstruct (mkInd nmc_list_name 0) 0 [] [nmc_nat].
Definition ln_cons x l := tConstruct (mkInd nmc_list_name 0) 1 [] [nmc_nat; x; l].
Definition vlist_view :=
 {| nbv_name := "vlist"; nbv_captures := [];
    nbv_indices := [{| nb_name := nm_name; nb_sort := Sort.type0; nb_type := ln_type |}]; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("vlnil", ncv_result [tRel 0; ln_nil]);
      ("vlcons", ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant nmc_nat)
        (ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant ln_type)
          (ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant (tRel 2))
            (ncv_argument nm_name Sort.type0 Sort.type0 (nfv_recursive 0 [tRel 3; tRel 1])
              (ncv_result [tRel 4; ln_cons (tRel 3) (tRel 2)])))))] |}.
Definition vlist_block := nested_declaration_block vlist_name Monomorphic_ctx [nmd_parameter] [vlist_view] [].
Definition vlist_env := (vlist_name, InductiveDecl vlist_block) :: nmc_ln_env.
(** [Tree := leaf | node (l : list nat) (v : vlist Tree l)]. *)
Definition vltree_view :=
 {| nbv_name := "Tree"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("leaf", ncv_result []);
      ("node", ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant ln_type)
        (ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant (tInd (mkInd vlist_name 0) [] [nrs_tree; tRel 0]))
          (ncv_result [])))] |}.
Definition vltree_block := nested_declaration_block nm_source Monomorphic_ctx [] [vltree_view] [].
(** Rejected: [vec] declared with a nonuniform parameter ([ind_npars_rec = 0]). *)
Definition nuvec_block :=
  {| ind_finite := vec_block.(ind_finite); ind_npars := vec_block.(ind_npars); ind_npars_rec := 0;
     ind_params := vec_block.(ind_params); ind_bodies := vec_block.(ind_bodies);
     ind_universes := vec_block.(ind_universes); ind_variance := vec_block.(ind_variance) |}.
Definition nuvec_env := (vec_name, InductiveDecl nuvec_block) :: nmc_mix_env.
(** Rejected: a lambda key argument,
    [pbox (P : nat -> Type0) : Type0 := pb (n : nat) (p : P n)],
    [Tree := leaf | node (b : pbox (fun _ : nat => Tree))]. *)
Definition pbox_name : kername := (MPfile [], "pbox").
Definition pbox_param := {| nb_name := nm_name; nb_sort := Sort.type1;
  nb_type := tProd nm_name Sort.type0 Sort.type1 nmc_nat (tSort Sort.type0) |}.
Definition pbox_view :=
 {| nbv_name := "pbox"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("pb", ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant nmc_nat)
      (ncv_argument nm_name Sort.type0 Sort.type0
        (nfv_constant (tApp nm_name Sort.type0 Sort.type1 nmc_nat (tSort Sort.type0) (tRel 1) (tRel 0)))
        (ncv_result [tRel 2])))] |}.
Definition pbox_block := nested_declaration_block pbox_name Monomorphic_ctx [pbox_param] [pbox_view] [].
Definition pbox_env := (pbox_name, InductiveDecl pbox_block) :: nmc_mix_env.
Definition ptree_lam_view :=
 {| nbv_name := "Tree"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("leaf", ncv_result []);
      ("node", ncv_argument nm_name Sort.type0 Sort.type0
        (nfv_constant (tInd (mkInd pbox_name 0) []
          [tLambda nm_name Sort.type0 Sort.type1 nmc_nat (tSort Sort.type0) nrs_tree]))
        (ncv_result []))] |}.
Definition ptree_lam_block := nested_declaration_block nm_source Monomorphic_ctx [] [ptree_lam_view] [].
(** Accepted since G6 (A): a lambda key argument whose container uses its
    parameter only applied to a Π-bound variable,
    [pfbox (P : nat -> Type0) : Type0 := mk (f : forall n : nat, P n)],
    [Tree := leaf | node (b : pfbox (fun _ : nat => Tree))]. *)
Definition pfbox_name : kername := (MPfile [], "pfbox").
Definition pfbox_view :=
 {| nbv_name := "pfbox"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("mk", ncv_argument nm_name Sort.type0 Sort.type0
      (nfv_constant (tProd nm_name Sort.type0 Sort.type0 nmc_nat
        (tApp nm_name Sort.type0 Sort.type1 nmc_nat (tSort Sort.type0) (tRel 1) (tRel 0))))
      (ncv_result [tRel 1]))] |}.
Definition pfbox_block := nested_declaration_block pfbox_name Monomorphic_ctx [pbox_param] [pfbox_view] [].
Definition pfbox_env := (pfbox_name, InductiveDecl pfbox_block) :: nmc_mix_env.
Definition pftree_view :=
 {| nbv_name := "Tree"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("leaf", ncv_result []);
      ("node", ncv_argument nm_name Sort.type0 Sort.type0
        (nfv_constant (tInd (mkInd pfbox_name 0) []
          [tLambda nm_name Sort.type0 Sort.type1 nmc_nat (tSort Sort.type0) nrs_tree]))
        (ncv_result []))] |}.
Definition pftree_block := nested_declaration_block nm_source Monomorphic_ctx [] [pftree_view] [].
(** Rejected: an All-like container whose index type mentions its parameter,
    [eqbox (A : Type0) : A -> Type0 := eb (a : A) : eqbox A a],
    [Tree := leaf | node (n : nat) (e : eqbox Tree n)] (only the container
    shape matters here). *)
Definition eqbox_name : kername := (MPfile [], "eqbox").
Definition eqbox_view :=
 {| nbv_name := "eqbox"; nbv_captures := [];
    nbv_indices := [{| nb_name := nm_name; nb_sort := Sort.type0; nb_type := tRel 0 |}]; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("eb", ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant (tRel 0))
      (ncv_result [tRel 1; tRel 0]))] |}.
Definition eqbox_block := nested_declaration_block eqbox_name Monomorphic_ctx [nmd_parameter] [eqbox_view] [].
Definition eqbox_env := (eqbox_name, InductiveDecl eqbox_block) :: nmc_mix_env.
Definition eqtree_view :=
 {| nbv_name := "Tree"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("leaf", ncv_result []);
      ("node", ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant nmc_nat)
        (ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant (tInd (mkInd eqbox_name 0) [] [nrs_tree; tRel 0])) (ncv_result [])))] |}.
Definition eqtree_block := nested_declaration_block nm_source Monomorphic_ctx [] [eqtree_view] [].
(** Rejected: an original index argument mentioning an earlier occurrence,
    [node (l : list Tree) (v : vec Tree l)] (ill-typed, syntactic test). *)
Definition vbad_view :=
 {| nbv_name := "Tree"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("leaf", ncv_result []);
      ("node", ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant (tInd (mkInd nmc_list_name 0) [] [nrs_tree]))
        (ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant (tInd (mkInd vec_name 0) [] [nrs_tree; tRel 0]))
          (ncv_result [])))] |}.
Definition vbad_block := nested_declaration_block nm_source Monomorphic_ctx [] [vbad_view] [].

(** G6 (B1): a closed key argument.  [pair (A B : Type0) := mkp (a : A) (b : B)]
    and [Tree := leaf | node (p : pair nat Tree)]: the key [(pair, [nat; Tree])]
    has the closed, block-free argument [nat]. *)
Definition pair_name : kername := (MPfile [], "pair").
Definition pair_view :=
 {| nbv_name := "pair"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("mkp", ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant (tRel 1))
        (ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant (tRel 1)) (ncv_result [tRel 3; tRel 2])))] |}.
Definition pair_block := nested_declaration_block pair_name Monomorphic_ctx [nmd_parameter; nmd_parameter] [pair_view] [].
Definition pair_env := (pair_name, InductiveDecl pair_block) :: nmc_mix_env.
Definition pairtree_view :=
 {| nbv_name := "Tree"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("leaf", ncv_result []);
      ("node", ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant (tInd (mkInd pair_name 0) [] [nmc_nat; nrs_tree]))
          (ncv_result []))] |}.
Definition pairtree_block := nested_declaration_block nm_source Monomorphic_ctx [] [pairtree_view] [].

(** G6b: a key argument that is an earlier field ([n] is captured).
    [ctxbox (P : nat -> Type0) (n : nat) := mk : P n -> ctxbox P n] and
    [node (n : nat) (h : ctxbox (fun k => Tree) n)]. *)
Definition ctxbox_name : kername := (MPfile [], "ctxbox").
Definition ctxbox_n := {| nb_name := nm_name; nb_sort := Sort.type0; nb_type := nmc_nat |}.
Definition ctxbox_view :=
 {| nbv_name := "ctxbox"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("mk", ncv_argument nm_name Sort.type0 Sort.type0
        (nfv_constant (tApp nm_name Sort.type0 Sort.type1 nmc_nat (tSort Sort.type0) (tRel 1) (tRel 0)))
        (ncv_result [tRel 2; tRel 1]))] |}.
Definition ctxbox_block := nested_declaration_block ctxbox_name Monomorphic_ctx [pbox_param; ctxbox_n] [ctxbox_view] [].
Definition ctxbox_env := (ctxbox_name, InductiveDecl ctxbox_block) :: nmc_mix_env.
Definition ctxtree_view :=
 {| nbv_name := "Tree"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("leaf", ncv_result []);
      ("node", ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant nmc_nat)
       (ncv_argument nm_name Sort.type0 Sort.type0
        (nfv_constant (tInd (mkInd ctxbox_name 0) []
          [tLambda nm_name Sort.type0 Sort.type1 nmc_nat (tSort Sort.type0) nrs_tree; tRel 0]))
        (ncv_result [])))] |}.
Definition ctxtree_block := nested_declaration_block nm_source Monomorphic_ctx [] [ctxtree_view] [].

(** G7c-1 (B1): lambda key arguments whose body is the block at index
    arguments over the captures and the lambda binder, in [ctxbox_env] and
    over [T : nat -> Type0] ([kidx_block]). *)
Definition kidx_clam body := tLambda nm_name Sort.type0 Sort.type1 nmc_nat (tSort Sort.type0) body.
Definition kidx_ctxbox lam i := tInd (mkInd ctxbox_name 0) [] [lam; i].
Definition kidx_clam_node body := kidx_block
  (idx_arg (nfv_constant nmc_nat) (idx_arg (nfv_constant (kidx_ctxbox (kidx_clam body) (tRel 0)))
    (ncv_result [idx_succ (tRel 1)]))).
(** [node (n : nat) (h : ctxbox (fun k => T k) n) : T (S n)]. *)
Definition kidx_clam_var_block := kidx_clam_node (kidx_at (tRel 0)).
(** [node (n : nat) (h : ctxbox (fun k => T 0) n) : T (S n)]. *)
Definition kidx_clam_const_block := kidx_clam_node (kidx_at idx_zero).
(** [node (n : nat) (h : ctxbox (fun _ => T n) n) : T (S n)]. *)
Definition kidx_clam_cap_block := kidx_clam_node (kidx_at (tRel 1)).
(** [node (n : nat) (h : ctxbox (fun k => T (S k)) n) : T (S (S n))], with G7a. *)
Definition kidx_clam_succ_block := kidx_block
  (idx_arg (nfv_constant nmc_nat) (idx_arg (nfv_constant (kidx_ctxbox (kidx_clam (kidx_at (idx_succ (tRel 0)))) (tRel 0)))
    (idx_arg (nfv_recursive 0 [tRel 1]) (ncv_result [idx_succ (idx_succ (tRel 2))])))).
(** An index argument outside the [mvp_infer] fragment:
    [node (n : nat) (h : ctxbox (fun k => T ((fun x => x) k)) n) : T (S n)]. *)
Definition kidx_clam_app_block := kidx_clam_node (kidx_at (idx_id_app (tRel 0))).
(** An ill-typed index argument: [node (n : nat) (h : ctxbox (fun k => T nat) n) : T (S n)]. *)
Definition kidx_clam_illtyped_block := kidx_clam_node (kidx_at nmc_nat).
(** The redex argument is bound by a product of the field:
    [node (f : forall m : nat, ctxbox (fun k => T k) m) : T 1]. *)
Definition kidx_clam_pi_block := kidx_block
  (idx_arg (nfv_constant (tProd nm_name Sort.type0 Sort.type0 nmc_nat
     (kidx_ctxbox (kidx_clam (kidx_at (tRel 0))) (tRel 0))))
    (ncv_result [idx_succ idx_zero])).
(** The redex argument is not a variable:
    [node (n : nat) (h : ctxbox (fun k => T k) (S n)) : T (S n)]. *)
Definition kidx_clam_redex_block := kidx_block
  (idx_arg (nfv_constant nmc_nat) (idx_arg (nfv_constant (kidx_ctxbox (kidx_clam (kidx_at (tRel 0))) (idx_succ (tRel 0))))
    (ncv_result [idx_succ (tRel 1)]))).

(** G7c-2a (B10): lambda key arguments of containers whose β-redex argument
    is an earlier field of the container constructor.  Over [pbox]
    ([pb (n : nat) (p : P n)]) and [T : nat -> Type0] ([kidx_block]). *)
Definition kidx_pbox lam := tInd (mkInd pbox_name 0) [] [lam].
Definition kidx_pbox_node body := kidx_block
  (idx_arg (nfv_constant nmc_nat) (idx_arg (nfv_constant (kidx_pbox (kidx_clam body)))
    (ncv_result [idx_succ (tRel 1)]))).
(** [node (n : nat) (b : pbox (fun k => T k)) : T (S n)]. *)
Definition kidx_pbox_var_block := kidx_pbox_node (kidx_at (tRel 0)).
(** [node (n : nat) (b : pbox (fun _ => T n)) : T (S n)]. *)
Definition kidx_pbox_cap_block := kidx_pbox_node (kidx_at (tRel 1)).
(** Two β-fields, the second redex argument being the field of index 1:
    [pbox2 (P : nat -> Type0) : Type0 := pb2 (n m : nat) (p : P n) (q : P m)],
    [Tree := leaf | node (b : pbox2 (fun _ : nat => Tree))]. *)
Definition pbox_app i := tApp nm_name Sort.type0 Sort.type1 nmc_nat (tSort Sort.type0) (tRel i) (tRel 0).
Definition pbox2_name : kername := (MPfile [], "pbox2").
Definition pbox2_view :=
 {| nbv_name := "pbox2"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("pb2", idx_arg (nfv_constant nmc_nat) (idx_arg (nfv_constant nmc_nat)
      (idx_arg (nfv_constant (tApp nm_name Sort.type0 Sort.type1 nmc_nat (tSort Sort.type0) (tRel 2) (tRel 1)))
       (idx_arg (nfv_constant (tApp nm_name Sort.type0 Sort.type1 nmc_nat (tSort Sort.type0) (tRel 3) (tRel 1)))
        (ncv_result [tRel 4])))))] |}.
Definition pbox2_block := nested_declaration_block pbox2_name Monomorphic_ctx [pbox_param] [pbox2_view] [].
Definition pbox2_env := (pbox2_name, InductiveDecl pbox2_block) :: nmc_mix_env.
Definition ptree_lam_in (c : kername) :=
  nested_declaration_block nm_source Monomorphic_ctx []
   [{| nbv_name := "Tree"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
       nbv_elimination := IntoAny; nbv_relevance := Relevant;
       nbv_constructors := [("leaf", ncv_result []);
         ("node", idx_arg (nfv_constant (tInd (mkInd c 0) [] [kidx_clam nrs_tree])) (ncv_result []))] |}] [].
Definition ptree2_lam_block := ptree_lam_in pbox2_name.
(** Rejected: the redex argument is an earlier field of another type,
    [pboxd (P : nat -> Type0) : Type0 := pbd (l : list nat) (p : P l)]. *)
Definition pboxd_name : kername := (MPfile [], "pboxd").
Definition pboxd_view :=
 {| nbv_name := "pboxd"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("pbd", idx_arg (nfv_constant (tInd (mkInd nmc_list_name 0) [] [nmc_nat]))
      (idx_arg (nfv_constant (pbox_app 1)) (ncv_result [tRel 2])))] |}.
Definition pboxd_block := nested_declaration_block pboxd_name Monomorphic_ctx [pbox_param] [pboxd_view] [].
Definition pboxd_env := (pboxd_name, InductiveDecl pboxd_block) :: nmc_mix_env.
Definition ptreed_lam_block := ptree_lam_in pboxd_name.
(** Rejected: the redex argument is an earlier field that is not fixed
    (a recursive field of the container),
    [pboxr (P : nat -> Type0) : Type0 := pbr0 | pbr (x : pboxr P) (p : P x)]. *)
Definition pboxr_name : kername := (MPfile [], "pboxr").
Definition pboxr_view :=
 {| nbv_name := "pboxr"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("pbr0", ncv_result [tRel 0]);
      ("pbr", idx_arg (nfv_recursive 0 [tRel 0])
      (idx_arg (nfv_constant (pbox_app 1)) (ncv_result [tRel 2])))] |}.
Definition pboxr_block := nested_declaration_block pboxr_name Monomorphic_ctx [pbox_param] [pboxr_view] [].
Definition pboxr_env := (pboxr_name, InductiveDecl pboxr_block) :: nmc_mix_env.
Definition ptreer_lam_block := ptree_lam_in pboxr_name.
(** Rejected: the redex argument is an earlier β-field,
    [pboxb (P : nat -> Type0) : Type0 := pbb (n : nat) (p : P n) (q : P p)]. *)
Definition pboxb_name : kername := (MPfile [], "pboxb").
Definition pboxb_view :=
 {| nbv_name := "pboxb"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("pbb", idx_arg (nfv_constant nmc_nat)
      (idx_arg (nfv_constant (pbox_app 1)) (idx_arg (nfv_constant (pbox_app 2)) (ncv_result [tRel 3]))))] |}.
Definition pboxb_block := nested_declaration_block pboxb_name Monomorphic_ctx [pbox_param] [pboxb_view] [].
Definition pboxb_env := (pboxb_name, InductiveDecl pboxb_block) :: nmc_mix_env.
Definition ptreeb_lam_block := ptree_lam_in pboxb_name.

(** G7c-2b: a lambda key of an indexed container,
    [pall (P : nat -> Type0) : nat -> Type0 := pall0 : pall P 0
       | pallS (n : nat) (p : P n) (r : pall P n) : pall P (S n)]. *)
Definition pall_name : kername := (MPfile [], "pall").
Definition pall_view_of (nm : string) (cons : nested_constructor_view) :=
 {| nbv_name := nm; nbv_captures := []; nbv_indices := [idx_nat_binder]; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("pall0", ncv_result [tRel 0; idx_zero]); ("pallS", cons)] |}.
Definition pall_view := pall_view_of "pall"
  (idx_arg (nfv_constant nmc_nat) (idx_arg (nfv_constant (pbox_app 1))
    (idx_arg (nfv_recursive 0 [tRel 2; tRel 1]) (ncv_result [tRel 3; idx_succ (tRel 2)])))).
Definition pall_block := nested_declaration_block pall_name Monomorphic_ctx [pbox_param] [pall_view] [].
Definition pall_env := (pall_name, InductiveDecl pall_block) :: nmc_mix_env.
(** [Tree := leaf | node (n : nat) (b : c (fun _ : nat => Tree) n)]. *)
Definition ptree_idx_in (c : kername) :=
  nested_declaration_block nm_source Monomorphic_ctx []
   [{| nbv_name := "Tree"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
       nbv_elimination := IntoAny; nbv_relevance := Relevant;
       nbv_constructors := [("leaf", ncv_result []);
         ("node", idx_arg (nfv_constant nmc_nat)
           (idx_arg (nfv_constant (tInd (mkInd c 0) [] [kidx_clam nrs_tree; tRel 0])) (ncv_result [])))] |}] [].
Definition pall_lam_block := ptree_idx_in pall_name.
(** [T : nat -> Type0 := leaf : T 0 | node (n : nat) (b : pall (fun k => T k) n) : T (S n)]. *)
Definition kidx_pall_block := kidx_block
  (idx_arg (nfv_constant nmc_nat)
    (idx_arg (nfv_constant (tInd (mkInd pall_name 0) [] [kidx_clam (kidx_at (tRel 0)); tRel 0]))
      (ncv_result [idx_succ (tRel 1)]))).
(** Rejected: the index of a recursive field is a field after the β-field,
    [pallbad (P : nat -> Type0) : nat -> Type0 := pall0 : pallbad P 0
       | pallS (n : nat) (p : P n) (m : nat) (r : pallbad P m) : pallbad P (S m)]. *)
Definition pallbad_name : kername := (MPfile [], "pallbad").
Definition pallbad_view := pall_view_of "pallbad"
  (idx_arg (nfv_constant nmc_nat) (idx_arg (nfv_constant (pbox_app 1)) (idx_arg (nfv_constant nmc_nat)
    (idx_arg (nfv_recursive 0 [tRel 3; tRel 0]) (ncv_result [tRel 4; idx_succ (tRel 1)]))))).
Definition pallbad_block := nested_declaration_block pallbad_name Monomorphic_ctx [pbox_param] [pallbad_view] [].
Definition pallbad_env := (pallbad_name, InductiveDecl pallbad_block) :: nmc_mix_env.
Definition pallbad_lam_block := ptree_idx_in pallbad_name.
(** Rejected: the index of the result is a field after the β-field,
    [pallres (P : nat -> Type0) : nat -> Type0 := pall0 : pallres P 0
       | pallS (n : nat) (p : P n) (m : nat) : pallres P (S m)]. *)
Definition pallres_name : kername := (MPfile [], "pallres").
Definition pallres_view := pall_view_of "pallres"
  (idx_arg (nfv_constant nmc_nat) (idx_arg (nfv_constant (pbox_app 1)) (idx_arg (nfv_constant nmc_nat)
    (ncv_result [tRel 3; idx_succ (tRel 0)])))).
Definition pallres_block := nested_declaration_block pallres_name Monomorphic_ctx [pbox_param] [pallres_view] [].
Definition pallres_env := (pallres_name, InductiveDecl pallres_block) :: nmc_mix_env.
Definition pallres_lam_block := ptree_idx_in pallres_name.
(** G7c-3: multi-binder lambda keys.  These first blocks carry the sort
    annotation [Sort.type1] on [nat -> Type0], which is not the inferred sort;
    they stay rejected in both modes (see the examples).
    [p2box (P : nat -> nat -> Type0) : Type0 := pb2x (n m : nat) (p : P n m)],
    [pf2box (P : nat -> nat -> Type0) : Type0 := pf2x (f : forall n m, P n m)],
    [Tree := leaf | node (b : c (fun _ _ : nat => Tree))]. *)
Definition nat2ty := tProd nm_name Sort.type0 Sort.type1 nmc_nat (tProd nm_name Sort.type0 Sort.type1 nmc_nat (tSort Sort.type0)).
Definition p2_param := {| nb_name := nm_name; nb_sort := Sort.type1; nb_type := nat2ty |}.
Definition p2_app i a b := tApp nm_name Sort.type0 Sort.type1 nmc_nat (tSort Sort.type0)
  (tApp nm_name Sort.type0 Sort.type1 nmc_nat (tProd nm_name Sort.type0 Sort.type1 nmc_nat (tSort Sort.type0)) (tRel i) a) b.
Definition p2box_name : kername := (MPfile [], "p2box").
Definition p2box_view :=
 {| nbv_name := "p2box"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("pb2x", idx_arg (nfv_constant nmc_nat) (idx_arg (nfv_constant nmc_nat)
      (idx_arg (nfv_constant (p2_app 2 (tRel 1) (tRel 0))) (ncv_result [tRel 3]))))] |}.
Definition p2box_block := nested_declaration_block p2box_name Monomorphic_ctx [p2_param] [p2box_view] [].
Definition p2box_env := (p2box_name, InductiveDecl p2box_block) :: nmc_mix_env.
Definition pf2box_name : kername := (MPfile [], "pf2box").
Definition pf2box_view :=
 {| nbv_name := "pf2box"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("pf2x", idx_arg (nfv_constant
       (tProd nm_name Sort.type0 Sort.type0 nmc_nat (tProd nm_name Sort.type0 Sort.type0 nmc_nat (p2_app 2 (tRel 1) (tRel 0)))))
      (ncv_result [tRel 1]))] |}.
Definition pf2box_block := nested_declaration_block pf2box_name Monomorphic_ctx [p2_param] [pf2box_view] [].
Definition pf2box_env := (pf2box_name, InductiveDecl pf2box_block) :: nmc_mix_env.
Definition lam2 body := tLambda nm_name Sort.type0 Sort.type1 nmc_nat (tProd nm_name Sort.type0 Sort.type1 nmc_nat (tSort Sort.type0))
  (tLambda nm_name Sort.type0 Sort.type1 nmc_nat (tSort Sort.type0) body).
Definition ptree_lam2_in (c : kername) :=
  nested_declaration_block nm_source Monomorphic_ctx []
   [{| nbv_name := "Tree"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
       nbv_elimination := IntoAny; nbv_relevance := Relevant;
       nbv_constructors := [("leaf", ncv_result []);
         ("node", idx_arg (nfv_constant (tInd (mkInd c 0) [] [lam2 nrs_tree])) (ncv_result []))] |}] [].
Definition p2tree_lam_block := ptree_lam2_in p2box_name.
Definition pf2tree_lam_block := ptree_lam2_in pf2box_name.
(** G7c-3 (done, capture mode): the same with the INFERRED sort annotations:
    the sort of [nat -> Type0] is [Sort.sort_of_product Sort.type0 Sort.type1],
    which is not syntactically [Sort.type1].  The blocks above keep the
    annotation [Sort.type1] and pin the first-version restriction that the
    telescope of the parameter type is checked by [mvp_check] at exactly the
    annotated sort. *)
Definition s01 := Sort.sort_of_product Sort.type0 Sort.type1.
Definition s001 := Sort.sort_of_product Sort.type0 s01.
Definition nat1ty := tProd nm_name Sort.type0 Sort.type1 nmc_nat (tSort Sort.type0).
Definition nat2tyf := tProd nm_name Sort.type0 s01 nmc_nat nat1ty.
Definition p2f_param := {| nb_name := nm_name; nb_sort := s001; nb_type := nat2tyf |}.
Definition p2f_apph h a b := tApp nm_name Sort.type0 Sort.type1 nmc_nat (tSort Sort.type0)
  (tApp nm_name Sort.type0 s01 nmc_nat nat1ty h a) b.
Definition p2f_app i a b := p2f_apph (tRel i) a b.
Definition lam2f body := tLambda nm_name Sort.type0 s01 nmc_nat nat1ty
  (tLambda nm_name Sort.type0 Sort.type1 nmc_nat (tSort Sort.type0) body).
Definition p2fbox_name : kername := (MPfile [], "p2fbox").
Definition p2fbox_view :=
 {| nbv_name := "p2fbox"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("pb2x", idx_arg (nfv_constant nmc_nat) (idx_arg (nfv_constant nmc_nat)
      (idx_arg (nfv_constant (p2f_app 2 (tRel 1) (tRel 0))) (ncv_result [tRel 3]))))] |}.
Definition p2fbox_block := nested_declaration_block p2fbox_name Monomorphic_ctx [p2f_param] [p2fbox_view] [].
Definition p2fbox_env := (p2fbox_name, InductiveDecl p2fbox_block) :: nmc_mix_env.
Definition pf2fbox_name : kername := (MPfile [], "pf2fbox").
Definition pf2fbox_view :=
 {| nbv_name := "pf2fbox"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("pf2x", idx_arg (nfv_constant
       (tProd nm_name Sort.type0 Sort.type0 nmc_nat (tProd nm_name Sort.type0 Sort.type0 nmc_nat (p2f_app 2 (tRel 1) (tRel 0)))))
      (ncv_result [tRel 1]))] |}.
Definition pf2fbox_block := nested_declaration_block pf2fbox_name Monomorphic_ctx [p2f_param] [pf2fbox_view] [].
Definition pf2fbox_env := (pf2fbox_name, InductiveDecl pf2fbox_block) :: nmc_mix_env.
Definition ptree_lam2f_in (c : kername) :=
  nested_declaration_block nm_source Monomorphic_ctx []
   [{| nbv_name := "Tree"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
       nbv_elimination := IntoAny; nbv_relevance := Relevant;
       nbv_constructors := [("leaf", ncv_result []);
         ("node", idx_arg (nfv_constant (tInd (mkInd c 0) [] [lam2f nrs_tree])) (ncv_result []))] |}] [].
Definition p2ftree_lam_block := ptree_lam2f_in p2fbox_name.
Definition pf2ftree_lam_block := ptree_lam2f_in pf2fbox_name.
(** G7c-3: a three-binder lambda key over a captured index, the shape of
    the [ctx_inst] argument of the typing block:
    [c3box (P : nat -> nat -> nat -> Type0) (n : nat) : Type0 := c3x (i j : nat) (p : P n i j)],
    [T : nat -> Type0 := leaf : T 0 | node (n : nat) (b : c3box (fun g _ _ : nat => T g) n) : T (S n)]. *)
Definition nat3ty := tProd nm_name Sort.type0 s001 nmc_nat nat2tyf.
Definition p3_param := {| nb_name := nm_name; nb_sort := Sort.sort_of_product Sort.type0 s001; nb_type := nat3ty |}.
Definition p3_app i a b c := p2f_apph (tApp nm_name Sort.type0 s001 nmc_nat nat2tyf (tRel i) a) b c.
Definition lam3 body := tLambda nm_name Sort.type0 s001 nmc_nat nat2tyf (lam2f body).
Definition c3box_name : kername := (MPfile [], "c3box").
Definition c3box_view :=
 {| nbv_name := "c3box"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("c3x", idx_arg (nfv_constant nmc_nat) (idx_arg (nfv_constant nmc_nat)
      (idx_arg (nfv_constant (p3_app 3 (tRel 2) (tRel 1) (tRel 0))) (ncv_result [tRel 4; tRel 3]))))] |}.
Definition c3box_block := nested_declaration_block c3box_name Monomorphic_ctx [p3_param; idx_nat_binder] [c3box_view] [].
Definition c3box_env := (c3box_name, InductiveDecl c3box_block) :: nmc_mix_env.
Definition c3tree_block := kidx_block
  (idx_arg (nfv_constant nmc_nat) (idx_arg (nfv_constant (tInd (mkInd c3box_name 0) [] [lam3 (kidx_at (tRel 2)); tRel 0]))
    (ncv_result [idx_succ (tRel 1)]))).
(** Rejected (first-version restriction): a dependent lambda telescope, whose
    second domain is not closed,
    [pdbox (P : forall A : Type0, A -> Type0) : Type1 := pdx (A : Type0) (a : A) (p : P A a)],
    [Tree : Type1 := leaf | node (b : pdbox (fun (A : Type0) (_ : A) => Tree))]. *)
Definition pd_ty := tProd nm_name Sort.type1 Sort.type1 (tSort Sort.type0)
  (tProd nm_name Sort.type0 Sort.type1 (tRel 0) (tSort Sort.type0)).
Definition pd_param := {| nb_name := nm_name; nb_sort := Sort.type1; nb_type := pd_ty |}.
Definition pdbox_name : kername := (MPfile [], "pdbox").
Definition pdbox_view :=
 {| nbv_name := "pdbox"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type1;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("pdx", ncv_argument nm_name Sort.type1 Sort.type1 (nfv_constant (tSort Sort.type0))
      (ncv_argument nm_name Sort.type0 Sort.type1 (nfv_constant (tRel 0))
       (ncv_argument nm_name Sort.type0 Sort.type1 (nfv_constant
          (tApp nm_name Sort.type0 Sort.type1 (tRel 1) (tSort Sort.type0)
            (tApp nm_name Sort.type1 Sort.type1 (tSort Sort.type0)
               (tProd nm_name Sort.type0 Sort.type1 (tRel 0) (tSort Sort.type0)) (tRel 2) (tRel 1)) (tRel 0)))
         (ncv_result [tRel 3]))))] |}.
Definition pdbox_block := nested_declaration_block pdbox_name Monomorphic_ctx [pd_param] [pdbox_view] [].
Definition pdbox_env := (pdbox_name, InductiveDecl pdbox_block) :: nmc_mix_env.
Definition lamd body := tLambda nm_name Sort.type1 Sort.type1 (tSort Sort.type0)
  (tProd nm_name Sort.type0 Sort.type1 (tRel 0) (tSort Sort.type0))
  (tLambda nm_name Sort.type0 Sort.type1 (tRel 0) (tSort Sort.type0) body).
Definition pdtree_lam_block :=
  nested_declaration_block nm_source Monomorphic_ctx []
   [{| nbv_name := "Tree"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type1;
       nbv_elimination := IntoAny; nbv_relevance := Relevant;
       nbv_constructors := [("leaf", ncv_result []);
         ("node", ncv_argument nm_name Sort.type1 Sort.type1
            (nfv_constant (tInd (mkInd pdbox_name 0) [] [lamd nrs_tree])) (ncv_result []))] |}] [].
(** G7c-3, the compiler side: a container field that is syntactically a
    two-argument β-redex, at a direct key.  The spine [mvp_beta] reduces it;
    the closed gate keeps the single-redex reading ([mvp_beta_single]).
    [mrbox (P : Type0) : Type0 := mrx (n m : nat) (p : (fun _ _ : nat => P) n m)],
    [mrfbox (P : Type0) : Type0 := mrfx (f : forall n m : nat, (fun _ _ : nat => P) n m)],
    [Tree := leaf | node (b : c Tree)]. *)
Definition mr_param := {| nb_name := nm_name; nb_sort := Sort.type1; nb_type := tSort Sort.type0 |}.
Definition mrbox_name : kername := (MPfile [], "mrbox").
Definition mrbox_view :=
 {| nbv_name := "mrbox"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("mrx", idx_arg (nfv_constant nmc_nat) (idx_arg (nfv_constant nmc_nat)
      (idx_arg (nfv_constant (p2f_apph (lam2f (tRel 4)) (tRel 1) (tRel 0))) (ncv_result [tRel 3]))))] |}.
Definition mrbox_block := nested_declaration_block mrbox_name Monomorphic_ctx [mr_param] [mrbox_view] [].
Definition mrbox_env := (mrbox_name, InductiveDecl mrbox_block) :: nmc_mix_env.
Definition mrfbox_name : kername := (MPfile [], "mrfbox").
Definition mrfbox_view :=
 {| nbv_name := "mrfbox"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("mrfx", idx_arg (nfv_constant
       (tProd nm_name Sort.type0 Sort.type0 nmc_nat (tProd nm_name Sort.type0 Sort.type0 nmc_nat
          (p2f_apph (lam2f (tRel 4)) (tRel 1) (tRel 0)))))
      (ncv_result [tRel 1]))] |}.
Definition mrfbox_block := nested_declaration_block mrfbox_name Monomorphic_ctx [mr_param] [mrfbox_view] [].
Definition mrfbox_env := (mrfbox_name, InductiveDecl mrfbox_block) :: nmc_mix_env.
Definition mrtree_in (c : kername) :=
  nested_declaration_block nm_source Monomorphic_ctx []
   [{| nbv_name := "Tree"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
       nbv_elimination := IntoAny; nbv_relevance := Relevant;
       nbv_constructors := [("leaf", ncv_result []);
         ("node", idx_arg (nfv_constant (tInd (mkInd c 0) [] [nrs_tree])) (ncv_result []))] |}] [].
Definition mrtree_block := mrtree_in mrbox_name.
Definition mrftree_block := mrtree_in mrfbox_name.

(** G7e (E3): a lambda key argument whose domain mentions a declared
    (monomorphic, non-zero) universe level,
    [ubox (P : Type@{u} -> Type@{u+1}) : Type@{u+1} := ub (A : Type@{u}) (p : P A)],
    [Tree : Type@{u+1} := leaf | node (b : ubox (fun _ : Type@{u} => Tree))].
    The domain [Type@{u}] is not [mvp_univ_free]; since E3 the capture gate
    accepts it by the declared-levels test [mvp_levels_okb] against
    [mvp_levels] (the monomorphic levels of the block and of the container).
    The same shape with domain [Prop] stays rejected: the test, as
    [mvp_univ_free], accepts only [Type] sorts. *)
Definition ue3_level : Level.t := Level.level "u".
Definition ue3_s := sType (Universe.of_level ue3_level).
Definition ue3_s1 := Sort.super ue3_s.
Definition ue3_s2 := Sort.super ue3_s1.
Definition ubox_name : kername := (MPfile [], "ubox").
Definition ubox_in (dom : term) (sd : sort) :=
  nested_declaration_block ubox_name Monomorphic_ctx
   [{| nb_name := nm_name; nb_sort := Sort.sort_of_product sd ue3_s2;
       nb_type := tProd nm_name sd ue3_s2 dom (tSort ue3_s1) |}]
   [{| nbv_name := "ubox"; nbv_captures := []; nbv_indices := []; nbv_sort := ue3_s1;
       nbv_elimination := IntoAny; nbv_relevance := Relevant;
       nbv_constructors := [("ub", ncv_argument nm_name sd ue3_s1 (nfv_constant dom)
         (ncv_argument nm_name ue3_s1 ue3_s1
           (nfv_constant (tApp nm_name sd ue3_s2 dom (tSort ue3_s1) (tRel 1) (tRel 0)))
           (ncv_result [tRel 2])))] |}] [].
Definition utree_in (dom : term) (sd : sort) :=
  nested_declaration_block nm_source Monomorphic_ctx []
   [{| nbv_name := "Tree"; nbv_captures := []; nbv_indices := []; nbv_sort := ue3_s1;
       nbv_elimination := IntoAny; nbv_relevance := Relevant;
       nbv_constructors := [("leaf", ncv_result []);
         ("node", ncv_argument nm_name ue3_s1 ue3_s1
            (nfv_constant (tInd (mkInd ubox_name 0) [] [tLambda nm_name sd ue3_s2 dom (tSort ue3_s1) nrs_tree]))
            (ncv_result []))] |}] [].
Definition ubox_env dom sd := (ubox_name, InductiveDecl (ubox_in dom sd)) :: nmc_mix_env.
(** The pre-E3 capture copy check: every key at [ue = None]. *)
Definition ue3_old_capb env md := forallb (fun k => match mvp_container env k with
  | Some cmd => mvp_container_capb_at None env nm_source k cmd (mvp_target_name env nm_source) md
  | None => true end) (mvp_keys env nm_source (mvp_target_name env nm_source) md).
(** (pre-E3 capture copy check, capture copy check, closed gate, capture gate). *)
Definition ue3_verdicts (gates : global_declarations -> mutual_inductive_body -> bool * bool) dom sd :=
  let env := ubox_env dom sd in let md := utree_in dom sd in
  (ue3_old_capb env md, mvp_copy_capb env nm_source (mvp_target_name env nm_source) md, gates env md).

(** G7e (E4): a capture whose sort is not the sort of the container,
    [sbox (P : nat -> Type@{s}) : Type@{s} := sb (n : nat) (p : P n)],
    [T : Type0 -> Type@{t} := leaf (A : Type0) : T A
                            | node (A : Type0) (b : sbox (fun _ : nat => T A)) : T A].
    The key [fun _ => T A] captures the field [A : Type0], of sort [Type1].
    With [s = t = Type2] the capture sort is neither propositional, nor
    [Type0], nor literally the sort of the container: the capture gate
    refused the block before E4; since E4 the copy is compiled at
    [sup(Type2, Type1)] and the block is accepted.  With [s = t = Type1]
    the block was accepted and its compiled target is unchanged.  With
    [s = Type2], [t = Type3] the key is ill-typed (no cumulativity) and
    the block stays refused. *)
Definition e4_type2 := Sort.super Sort.type1.
Definition e4_type3 := Sort.super e4_type2.
Definition sbox_name : kername := (MPfile [], "sbox").
Definition sbox_in (s : sort) :=
  nested_declaration_block sbox_name Monomorphic_ctx
   [{| nb_name := nm_name; nb_sort := Sort.sort_of_product Sort.type0 (Sort.super s);
       nb_type := tProd nm_name Sort.type0 (Sort.super s) nmc_nat (tSort s) |}]
   [{| nbv_name := "sbox"; nbv_captures := []; nbv_indices := []; nbv_sort := s;
       nbv_elimination := IntoAny; nbv_relevance := Relevant;
       nbv_constructors := [("sb", ncv_argument nm_name Sort.type0 s (nfv_constant nmc_nat)
         (ncv_argument nm_name s s
           (nfv_constant (tApp nm_name Sort.type0 (Sort.super s) nmc_nat (tSort s) (tRel 1) (tRel 0)))
           (ncv_result [tRel 2])))] |}] [].
Definition stree_in (s t : sort) :=
  nested_declaration_block nm_source Monomorphic_ctx []
   [{| nbv_name := "T"; nbv_captures := [];
       nbv_indices := [{| nb_name := nm_name; nb_sort := Sort.type1; nb_type := tSort Sort.type0 |}];
       nbv_sort := t; nbv_elimination := IntoAny; nbv_relevance := Relevant;
       nbv_constructors :=
        [("leaf", ncv_argument nm_name Sort.type1 t (nfv_constant (tSort Sort.type0)) (ncv_result [tRel 0]));
         ("node", ncv_argument nm_name Sort.type1 t (nfv_constant (tSort Sort.type0))
            (ncv_argument nm_name s t
              (nfv_constant (tInd (mkInd sbox_name 0) []
                 [tLambda nm_name Sort.type0 (Sort.super t) nmc_nat (tSort t) (tInd (mkInd nm_source 0) [] [tRel 1])]))
              (ncv_result [tRel 1])))] |}] [].
Definition sbox_env s := (sbox_name, InductiveDecl (sbox_in s)) :: nmc_mix_env.
(** (capture copy check before E4, capture copy check, gates, whether the
    compiled bodies have the sorts [sorts]). *)
Definition e4_verdicts (gates : global_declarations -> mutual_inductive_body -> bool * bool) s t (sorts : list sort) :=
  let env := sbox_env s in let md := stree_in s t in let tg := mvp_target_name env nm_source in
  (mvp_copy_g7e1_capb env nm_source tg md, mvp_copy_capb env nm_source tg md, gates env md,
   forallb2 (fun b s' => b.(ind_sort) == s') (ind_bodies (mvp_compile env nm_source tg md)) sorts).

(** E2 stage 1: explicit lifts [tUp s s' A].  The external inputs of the
    tests are [up_orc]: the universe checker on the empty constraint set and
    an empty trace table.
    [up_pair (A B : Type1) : Type1 := mkp (a : A) (b : B)] is a container
    with parameters at [Type1]; [up_nat] is [tUp Set Type1 nat : Type1].
    [up_tree_block X Y] is
    [Tree : Type1 := leaf | node (c : up_pair X X) (p : up_pair Y Tree)]:
    [X] occurs in a block-free field, [Y] is a closed key argument.
    [up_idx_block i j] is
    [T : Type1 -> Type0 := leaf : T i | node (u : list U) : T j
     with U : Type0 := mk : list U -> U]: [i] and [j] are result indices. *)
Definition up_orc : mvp_orc := mvp_orc_check UnivConstraintSet.empty [].
Definition up_param := {| nb_name := nm_name; nb_sort := e4_type2; nb_type := tSort Sort.type1 |}.
Definition up_pair_name : kername := (MPfile [], "up_pair").
Definition up_pair_view :=
 {| nbv_name := "up_pair"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type1;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("mkp", ncv_argument nm_name Sort.type1 Sort.type1 (nfv_constant (tRel 1))
        (ncv_argument nm_name Sort.type1 Sort.type1 (nfv_constant (tRel 1)) (ncv_result [tRel 3; tRel 2])))] |}.
Definition up_pair_block := nested_declaration_block up_pair_name Monomorphic_ctx [up_param; up_param] [up_pair_view] [].
Definition up_env := (up_pair_name, InductiveDecl up_pair_block) :: nmc_ln_env.
Definition up_nat := tUp Sort.type0 Sort.type1 nmc_nat.
Definition up_set := tSort Sort.type0.
Definition up_pair a b := tInd (mkInd up_pair_name 0) [] [a; b].
Definition up_tree_block (X Y : term) := nested_declaration_block nm_source Monomorphic_ctx []
 [{| nbv_name := "Tree"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type1;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("leaf", ncv_result []);
      ("node", ncv_argument nm_name Sort.type1 Sort.type1 (nfv_constant (up_pair X X))
         (ncv_argument nm_name Sort.type1 Sort.type1 (nfv_constant (up_pair Y nrs_tree))
          (ncv_result [])))] |}] [].
Definition up_idx_block (i j : term) :=
  nested_declaration_block nm_source Monomorphic_ctx []
    [{| nbv_name := "T"; nbv_captures := [];
        nbv_indices := [{| nb_name := nm_name; nb_sort := e4_type2; nb_type := tSort Sort.type1 |}];
        nbv_sort := Sort.type0;
        nbv_elimination := IntoAny; nbv_relevance := Relevant;
        nbv_constructors := [("leaf", ncv_result [i]); ("node", idx_arg idx_list_u (ncv_result [j]))] |}; idx_u_view] [].
Definition up_genv decls : global_env :=
  {| universes := ContextSet.empty; declarations := decls; retroknowledge := Retroknowledge.empty |}.

(** E2 stage 3 (K1): a lambda key whose body is the block under a lift.
    [k1box s (P : nat -> Type@{s}) : Type@{s} := pb (n : nat) (p : P n)] and
    [k1box2 s (P : nat -> nat -> Type@{s}) := pb2 (n m : nat) (p : P n m)]
    are containers whose parameter is a family at the sort [s];
    [k1pfbox s (P : nat -> Type@{s}) := mk (f : forall n, P n)] uses it under
    a product.  [k1_block c s key] is
    [Tree : Type@{s} := leaf | node (b : c key) with U : Set := mku | su (u : U)]:
    the key mentions the member [U] of the block, whose sort is [Set]
    ([k1_block_f] takes the sort of the field apart).  [k1_lying_orc]
    answers [true] to every lift query: it is not sound, and is used only to
    show that a rejection is the oracle's. *)
Definition k1_fam (s : Sort.t) := tProd nm_name Sort.type0 (Sort.super s) nmc_nat (tSort s).
Definition k1_fam_sort (s : Sort.t) := Sort.sort_of_product Sort.type0 (Sort.super s).
Definition k1_fam2 (s : Sort.t) := tProd nm_name Sort.type0 (k1_fam_sort s) nmc_nat (k1_fam s).
Definition k1_fam2_sort (s : Sort.t) := Sort.sort_of_product Sort.type0 (k1_fam_sort s).
Definition k1_param (s : Sort.t) := {| nb_name := nm_name; nb_sort := k1_fam_sort s; nb_type := k1_fam s |}.
Definition k1_param2 (s : Sort.t) := {| nb_name := nm_name; nb_sort := k1_fam2_sort s; nb_type := k1_fam2 s |}.
Definition k1_app (s : Sort.t) h x := tApp nm_name Sort.type0 (Sort.super s) nmc_nat (tSort s) h x.
Definition k1_app2 (s : Sort.t) h x y := k1_app s (tApp nm_name Sort.type0 (k1_fam_sort s) nmc_nat (k1_fam s) h x) y.
Definition k1_lam (s : Sort.t) body := tLambda nm_name Sort.type0 (Sort.super s) nmc_nat (tSort s) body.
Definition k1_lam2 (s : Sort.t) body := tLambda nm_name Sort.type0 (k1_fam_sort s) nmc_nat (k1_fam s) (k1_lam s body).
Definition k1box_name : kername := (MPfile [], "k1box").
Definition k1box2_name : kername := (MPfile [], "k1box2").
Definition k1pfbox_name : kername := (MPfile [], "k1pfbox").
Definition k1box_block (s : Sort.t) := nested_declaration_block k1box_name Monomorphic_ctx [k1_param s]
 [{| nbv_name := "k1box"; nbv_captures := []; nbv_indices := []; nbv_sort := s;
     nbv_elimination := IntoAny; nbv_relevance := Relevant;
     nbv_constructors := [("pb", idx_arg (nfv_constant nmc_nat)
       (ncv_argument nm_name s s (nfv_constant (k1_app s (tRel 1) (tRel 0))) (ncv_result [tRel 2])))] |}] [].
Definition k1box2_block (s : Sort.t) := nested_declaration_block k1box2_name Monomorphic_ctx [k1_param2 s]
 [{| nbv_name := "k1box2"; nbv_captures := []; nbv_indices := []; nbv_sort := s;
     nbv_elimination := IntoAny; nbv_relevance := Relevant;
     nbv_constructors := [("pb2", idx_arg (nfv_constant nmc_nat) (idx_arg (nfv_constant nmc_nat)
       (ncv_argument nm_name s s (nfv_constant (k1_app2 s (tRel 2) (tRel 1) (tRel 0))) (ncv_result [tRel 3]))))] |}] [].
Definition k1pfbox_block (s : Sort.t) := nested_declaration_block k1pfbox_name Monomorphic_ctx [k1_param s]
 [{| nbv_name := "k1pfbox"; nbv_captures := []; nbv_indices := []; nbv_sort := s;
     nbv_elimination := IntoAny; nbv_relevance := Relevant;
     nbv_constructors := [("mk", ncv_argument nm_name s s
       (nfv_constant (tProd nm_name Sort.type0 s nmc_nat (k1_app s (tRel 1) (tRel 0)))) (ncv_result [tRel 1]))] |}] [].
Definition k1_env (s : Sort.t) :=
  (k1pfbox_name, InductiveDecl (k1pfbox_block s)) :: (k1box2_name, InductiveDecl (k1box2_block s)) ::
  (k1box_name, InductiveDecl (k1box_block s)) :: nmc_ln_env.
Definition k1_u := tInd (mkInd nm_source 1) [] [].
Definition k1_u_view :=
 {| nbv_name := "U"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("mku", ncv_result []); ("su", idx_arg (nfv_recursive 1 []) (ncv_result []))] |}.
Definition k1_block_f (c : kername) (s sf : Sort.t) (key : term) := nested_declaration_block nm_source Monomorphic_ctx []
 [{| nbv_name := "Tree"; nbv_captures := []; nbv_indices := []; nbv_sort := s;
     nbv_elimination := IntoAny; nbv_relevance := Relevant;
     nbv_constructors := [("leaf", ncv_result []);
       ("node", ncv_argument nm_name sf sf (nfv_constant (tInd (mkInd c 0) [] [key])) (ncv_result []))] |}; k1_u_view] [].
Definition k1_block (c : kername) (s : Sort.t) (key : term) := k1_block_f c s s key.
Definition k1_lying_orc : mvp_orc := {| mvp_upb := fun _ _ => true; mvp_tbl := []; mvp_extb := false; mvp_fasb := false |}.
Definition k1_up := tUp Sort.type0 Sort.type1.
Definition k1_list t := tInd (mkInd nmc_list_name 0) [] [t].

(** M0 of the normalizing gate [mvp_env_okb_n] (item 3, option N-B): a
    synthetic environment [nn_env] with a transparent constant
    [nn_wrap : Type0 -> Type0 := fun X => list X] over [list] and [nat], and
    the block [ListTree := lnode : nn_wrap ListTree -> ListTree].  The field
    reaches the block only through the constant: every earlier gate refuses
    it.  The certificate [nn_cert] (unfold the head, then beta) normalizes the
    field to [list ListTree], the block of [nmc_listtree_block]. *)
Definition nn_wrap_name : kername := (MPfile [], "nn_wrap").
Definition nn_wrap_body := tLambda nm_name cvc_s1 cvc_s1 (tSort Sort.type0) (tSort Sort.type0) (cvc_list (tRel 0)).
Definition nn_env := (nn_wrap_name, ConstantDecl (cva_const cvc_arrow (Some nn_wrap_body))) :: nmc_ln_env.
(** The neighbour whose constant has no body: [nc_delta] cannot be replayed. *)
Definition nn_env_opaque := (nn_wrap_name, ConstantDecl (cva_const cvc_arrow None)) :: nmc_ln_env.
Definition nn_tree_view (F : term) :=
 {| nbv_name := "ListTree"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("lnode", ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant F) (ncv_result []))] |}.
Definition nn_block (F : term) := nested_declaration_block nm_source Monomorphic_ctx [] [nn_tree_view F] [].
Definition nn_field := cvc_app nn_wrap_name nrs_tree.
Definition nn_nat_field := cvc_app nn_wrap_name nmc_nat.
Definition nn_cert := nc_seq (nc_fun nc_delta) nc_beta.
Definition nn_ncs := [(nn_field, nn_cert)].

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
  Example rose_tree_rejected_cap : mvp_nested_cap_okb nrs_env.1.(declarations) nm_source nrs_tree_block = false.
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
  Example uopen_tree_rejected_cap : mvp_nested_cap_okb nmc_ulist_env nm_source nmc_uopen_block = false.
  Proof. vm_compute. reflexivity. Qed.
  (** G2b restriction: a universe-polymorphic source is still rejected
      ([mvp_monomorphicb md] in [mvp_nested_transfer_okb]). *)
  Definition ptree_block :=
    nested_declaration_block nm_source (Polymorphic_ctx ([nAnon], UnivConstraintSet.empty)) []
      [nmc_ulisttree_view] [].
  Example ptree_rejected : mvp_nested_okb nmc_ulist_env nm_source ptree_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example ptree_rejected_cap : mvp_nested_cap_okb nmc_ulist_env nm_source ptree_block = false.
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
  Example dep_bad_rejected_cap : mvp_nested_cap_okb dep_env nm_source dep_bad_block = false.
  Proof. vm_compute. reflexivity. Qed.
  (** G4: indexed source blocks. *)
  Example idx_nested_ok : mvp_nested_okb nmc_ln_env nm_source idx_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example idx_env_ok : mvp_env_okb ((nm_source, InductiveDecl idx_block) :: nmc_ln_env) = true.
  Proof. vm_compute. reflexivity. Qed.
  (** G7a: genuine occurrences in an indexed body.  The first three were the
      rejections [idx_bad_indexed_rejected], [idx_bad_rejected] and
      [idx_bad_rejected_cap] before G7a. *)
  Example idx_mixed_indexed_ok :
    mvp_indexed_okb nmc_ln_env nm_source (mvp_target_name nmc_ln_env nm_source) idx_mixed_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example idx_mixed_nested_ok : mvp_nested_okb nmc_ln_env nm_source idx_mixed_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example idx_mixed_nested_cap_ok : mvp_nested_cap_okb nmc_ln_env nm_source idx_mixed_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example idx_mixed_env_ok : mvp_env_okb ((nm_source, InductiveDecl idx_mixed_block) :: nmc_ln_env) = true.
  Proof. vm_compute. reflexivity. Qed.
  Example idx_res_lead_nested_ok : mvp_nested_okb nmc_ln_env nm_source (idx_res_block 3) = true.
  Proof. vm_compute. reflexivity. Qed.
  Example idx_res_lead_nested_cap_ok : mvp_nested_cap_okb nmc_ln_env nm_source (idx_res_block 3) = true.
  Proof. vm_compute. reflexivity. Qed.
  (** G7a, first-version restrictions: later fields and result indices see
      the leading fields only, and must be in the [mvp_infer] fragment. *)
  Example idx_late_dep_late_rejected :
    mvp_late_okb false nmc_ln_env nm_source (mvp_target_name nmc_ln_env nm_source) idx_late_dep_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example idx_late_dep_rejected : mvp_nested_okb nmc_ln_env nm_source idx_late_dep_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example idx_late_dep_rejected_cap : mvp_nested_cap_okb nmc_ln_env nm_source idx_late_dep_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example idx_late_app_late_rejected :
    mvp_late_okb false nmc_ln_env nm_source (mvp_target_name nmc_ln_env nm_source) idx_late_app_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example idx_late_app_rejected : mvp_nested_okb nmc_ln_env nm_source idx_late_app_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example idx_late_app_rejected_cap : mvp_nested_cap_okb nmc_ln_env nm_source idx_late_app_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example idx_res_late_indexed_rejected :
    mvp_indexed_okb nmc_ln_env nm_source (mvp_target_name nmc_ln_env nm_source) (idx_res_block 1) = false.
  Proof. vm_compute. reflexivity. Qed.
  Example idx_res_late_rejected : mvp_nested_okb nmc_ln_env nm_source (idx_res_block 1) = false.
  Proof. vm_compute. reflexivity. Qed.
  Example idx_res_late_rejected_cap : mvp_nested_cap_okb nmc_ln_env nm_source (idx_res_block 1) = false.
  Proof. vm_compute. reflexivity. Qed.
  Example idx_res_app_indexed_rejected :
    mvp_indexed_okb nmc_ln_env nm_source (mvp_target_name nmc_ln_env nm_source) idx_res_app_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example idx_res_app_rejected : mvp_nested_okb nmc_ln_env nm_source idx_res_app_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example idx_res_app_rejected_cap : mvp_nested_cap_okb nmc_ln_env nm_source idx_res_app_block = false.
  Proof. vm_compute. reflexivity. Qed.
  (** G7d: in capture mode the result indices are read by [mvp_infer_app]
      with the oracle [mvp_poly_inst] ([mvp_indexed_capb]); the closed gate
      keeps [mvp_indexed_okb].  A lambda-headed application stays outside
      the fragment. *)
  Example idx_res_app_indexed_cap_rejected :
    mvp_indexed_capb nmc_ln_env nm_source (mvp_target_name nmc_ln_env nm_source) idx_res_app_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Definition g7d_verdicts env md :=
    (mvp_indexed_okb env nm_source (mvp_target_name env nm_source) md,
     mvp_indexed_capb env nm_source (mvp_target_name env nm_source) md,
     mvp_nested_okb env nm_source md, mvp_nested_cap_okb env nm_source md).
  Example idx_res_fn_accepted_cap : g7d_verdicts idx_fn_env idx_res_fn_block = (false, true, false, true).
  Proof. vm_compute. reflexivity. Qed.
  Example idx_res_fn_env_ok : mvp_env_okb ((nm_source, InductiveDecl idx_res_fn_block) :: idx_fn_env) = true.
  Proof. vm_compute. reflexivity. Qed.
  Example idx_res_fn_bad_rejected : g7d_verdicts idx_fn_env idx_res_fn_bad_block = (false, false, false, false).
  Proof. vm_compute. reflexivity. Qed.
  Example idx_res_poly_accepted_cap : g7d_verdicts polybox_env idx_res_poly_block = (false, true, false, true).
  Proof. vm_compute. reflexivity. Qed.
  Example idx_res_poly_fn_accepted_cap : g7d_verdicts polybox_env idx_res_poly_fn_block = (false, true, false, true).
  Proof. vm_compute. reflexivity. Qed.
  Example idx_res_poly_cstr_rejected : g7d_verdicts polybox_cstr_env idx_res_poly_block = (false, false, false, false).
  Proof. vm_compute. reflexivity. Qed.

  (** G7d-2: order, lead and container-index checks of capture mode. *)
  Definition g7d2_verdicts env md :=
    let tg := mvp_target_name env nm_source in
    (mvp_order_okb false env nm_source tg md, mvp_order_okb true env nm_source tg md,
     mvp_copy_okb env nm_source tg md, mvp_copy_capb env nm_source tg md,
     mvp_nested_okb env nm_source md, mvp_nested_cap_okb env nm_source md,
     mvp_env_okb ((nm_source, InductiveDecl md) :: env)).
  (** Verdicts: (order closed, order capture, copy closed, copy capture,
      closed gate, capture gate, environment). *)
  Example pvtree_var_accepted_cap : g7d2_verdicts pvec_env pvtree_var_block = (false, true, false, true, false, true, true).
  Proof. vm_compute. reflexivity. Qed.
  Example pvtree_fn_accepted_cap : g7d2_verdicts pvec_env pvtree_fn_block = (false, true, false, true, false, true, true).
  Proof. vm_compute. reflexivity. Qed.
  Example idx_late_fn_accepted_cap : g7d2_verdicts idx_fn_env idx_late_fn_block = (false, true, true, true, false, true, true).
  Proof. vm_compute. reflexivity. Qed.
  Example pvec_container_env_ok : mvp_env_okb pvec_env = true.
  Proof. vm_compute. reflexivity. Qed.
  Example pvec_copy_checks :
    (NestedMvpILead.mvp_copy_indices_okb pvec_env pvec_block, NestedMvpILead.mvp_copy_indices_capb pvec_env pvec_block,
     NestedMvpILead.mvp_copy_lead_okb false pvec_env pvec_name pvec_block,
     NestedMvpILead.mvp_copy_lead_okb true pvec_env pvec_name pvec_block) = (false, true, false, true).
  Proof. vm_compute. reflexivity. Qed.
  (** Still rejected: an ill-typed index argument, a lambda-headed
      application (no reduction: G7e), a constrained polymorphic
      declaration (R6), an index type over a container parameter (G7e;
      since item 6 such a container is read at each key, see
      [item6_verdicts] below: these two body-level checks are unchanged). *)
  Example pvtree_illtyped_rejected : g7d2_verdicts pvec_env pvtree_illtyped_block = (false, false, false, true, false, false, false).
  Proof. vm_compute. reflexivity. Qed.
  Example pvtree_redex_rejected : g7d2_verdicts pvec_env pvtree_redex_block = (false, false, false, true, false, false, false).
  Proof. vm_compute. reflexivity. Qed.
  Example pvtree_cstr_rejected : g7d2_verdicts pvec_cstr_env pvtree_var_block = (false, false, false, false, false, false, false).
  Proof. vm_compute. reflexivity. Qed.
  Example avec_param_index_rejected :
    (NestedMvpILead.mvp_copy_indices_okb nmc_ln_env avec_block, NestedMvpILead.mvp_copy_indices_capb nmc_ln_env avec_block) = (false, false).
  Proof. vm_compute. reflexivity. Qed.

  (** Item 6 (scoped): the index context of a container is read at the key,
      [mvp_key_indices], and must then be closed and typed over the earlier
      declarations alone.  Verdicts: (copy check before item 6, copy check,
      order check before item 6, order check, capture gate before item 6,
      capture gate, closed gate, environment). *)
  Definition item6_verdicts env md :=
    let tg := mvp_target_name env nm_source in
    (mvp_copy_g7e2_capb env nm_source tg md, mvp_copy_capb env nm_source tg md,
     mvp_order_okb true env nm_source tg md, mvp_order_capb env nm_source tg md,
     mvp_nested_cap_g7e2_okb env nm_source md, mvp_nested_cap_okb env nm_source md,
     mvp_nested_okb env nm_source md, mvp_env_okb ((nm_source, InductiveDecl md) :: env)).
  (** The conjuncts of the container check of one key, in the universe mode
      [mvp_key_ue] of that key; the sixth and seventh are the index-context
      check before item 6 and the present one. *)
  Definition item6_key env md cmd k :=
    let tg := mvp_target_name env nm_source in
    let caps := mvp_key_caps env nm_source tg md k in
    let ue := mvp_key_ue env nm_source k cmd tg md in
    (closedu_instance 0 k.1.2, mvp_args_capb ue env tg md nm_source caps k cmd,
     mvp_ctors_allb cmd (mvp_rec_fields_okb k.1.1 cmd 0), mvp_ctors_allb cmd (mvp_rec_sorts_okb k.1.1 cmd 0),
     NestedMvpILead.mvp_copy_lead_okb true env k.1.1 cmd, NestedMvpILead.mvp_copy_indices_capb env cmd,
     NestedMvpILead.mvp_copy_indices_keyb ue env k cmd,
     mvp_beta_key_okb ue env tg md (mvp_beta_alt ue env tg md nm_source caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd).
  Definition item6_keys env md cmd :=
    map (item6_key env md cmd) (mvp_keys env nm_source (mvp_target_name env nm_source) md).
  Example allv_container_env_ok : mvp_env_okb allv_env = true.
  Proof. vm_compute. reflexivity. Qed.
  Example allv_var_accepted_cap :
    (item6_verdicts allv_env allv_var_block, item6_keys allv_env allv_var_block allv_block)
    = ((false, true, false, true, false, true, false, true), [(true, true, true, true, true, false, true, true)]).
  Proof. vm_compute. reflexivity. Qed.
  Example allv_nil_accepted_cap :
    (item6_verdicts allv_env allv_nil_block, item6_keys allv_env allv_nil_block allv_block)
    = ((false, true, false, true, false, true, false, true), [(true, true, true, true, true, false, true, true)]).
  Proof. vm_compute. reflexivity. Qed.
  Example cvec_closed_accepted_cap :
    (item6_verdicts allv_env cvec_closed_block, item6_keys allv_env cvec_closed_block cvec_block)
    = ((false, true, false, true, false, true, false, true), [(true, true, true, true, true, false, true, true)]).
  Proof. vm_compute. reflexivity. Qed.
  (** Rejected, and by the index-context check alone: a capture inside an
      index type. *)
  Example cvec_cap_rejected :
    (item6_verdicts allv_env cvec_cap_block, item6_keys allv_env cvec_cap_block cvec_block)
    = ((false, false, true, false, false, false, false, false), [(true, true, true, true, true, false, false, true)]).
  Proof. vm_compute. reflexivity. Qed.
  (** Rejected by the order check: an ill-typed index argument. *)
  Example allv_illtyped_rejected :
    (item6_verdicts allv_env allv_illtyped_block, item6_keys allv_env allv_illtyped_block allv_block)
    = ((false, true, false, false, false, false, false, false), [(true, true, true, true, true, false, true, true)]).
  Proof. vm_compute. reflexivity. Qed.
  (** The check at hand-built keys of [allv]: an open variable (a block
      parameter or a capture) in the index type, the block in the index
      type, and a variable outside the index type. *)
  Example item6_key_restriction :
    (NestedMvpILead.mvp_copy_indices_keyb None allv_env (allv_name, [], [tRel 0; nmc_nat]) allv_block,
     NestedMvpILead.mvp_copy_indices_keyb None allv_env (allv_name, [], [nrs_tree; nmc_nat]) allv_block,
     NestedMvpILead.mvp_copy_indices_keyb None allv_env (allv_name, [], [nmc_nat; tRel 0]) allv_block)
    = (false, false, true).
  Proof. vm_compute. reflexivity. Qed.

  (** E1, smallest instance (conversion certificates at result indices).
      [e1_verdicts]: the result-index check before E1 and now, the capture
      gate before E1 and now, the closed gate, the environment gate. *)
  Definition e1_verdicts env md :=
    (mvp_indexed_i6_capb env nm_source (mvp_target_name env nm_source) md,
     mvp_indexed_capb env nm_source (mvp_target_name env nm_source) md,
     mvp_nested_cap_i6_okb env nm_source md, mvp_nested_cap_okb env nm_source md,
     mvp_nested_okb env nm_source md, mvp_env_okb ((nm_source, InductiveDecl md) :: env)).
  Example cva_env_ok : mvp_env_okb cva_env = true.
  Proof. vm_compute. reflexivity. Qed.
  (** Accepted now, rejected before: the result index has type
      [cva_natalias] (one unfolding on the inferred side),
      [cva_natalias2] (two unfoldings), or the index binder is
      [cva_natalias] (one unfolding on the expected side). *)
  Example cva_alias_accepted_cap :
    e1_verdicts cva_env (cva_block Sort.type0 cva_natalias) = (false, true, false, true, false, true).
  Proof. vm_compute. reflexivity. Qed.
  Example cva_alias2_accepted_cap :
    e1_verdicts cva_env (cva_block Sort.type0 (tConst cva_natalias2_name [])) = (false, true, false, true, false, true).
  Proof. vm_compute. reflexivity. Qed.
  Example cva_right_accepted_cap : e1_verdicts cva_env cva_right_block = (false, true, false, true, false, true).
  Proof. vm_compute. reflexivity. Qed.
  (** Unchanged: the syntactic case. *)
  Example cva_plain_unchanged : e1_verdicts cva_env (cva_block Sort.type0 nmc_nat) = (true, true, true, true, true, true).
  Proof. vm_compute. reflexivity. Qed.
  (** Rejected: an abbreviation of another type, a constant without body,
      and an abbreviation whose declared sort ([Type1]) is not the sort of
      the comparison ([Type0]; this needs cumulativity, E2).  The control
      shapes (the same field, not used as an index) are accepted, so the
      rejection comes from the result-index comparison alone. *)
  Example cva_other_rejected :
    (e1_verdicts cva_env (cva_block Sort.type0 (tConst cva_listalias_name [])),
     e1_verdicts cva_env (cva_ctrl_block Sort.type0 (tConst cva_listalias_name [])))
    = ((false, false, false, false, false, false), (true, true, true, true, true, true)).
  Proof. vm_compute. reflexivity. Qed.
  Example cva_nobody_rejected :
    (e1_verdicts cva_env (cva_block Sort.type0 (tConst cva_natax_name [])),
     e1_verdicts cva_env (cva_ctrl_block Sort.type0 (tConst cva_natax_name [])))
    = ((false, false, false, false, false, false), (true, true, true, true, true, true)).
  Proof. vm_compute. reflexivity. Qed.
  Example cva_sort_rejected :
    (e1_verdicts cva_env (cva_block Sort.type1 (tConst cva_natalias1_name [])),
     e1_verdicts cva_env (cva_ctrl_block Sort.type1 (tConst cva_natalias1_name [])))
    = ((false, false, false, false, false, false), (true, true, true, true, true, true)).
  Proof. vm_compute. reflexivity. Qed.
  (** The trace checker alone: the empty trace is syntactic equality; a step
      on the wrong side, a step too many, a step at the wrong sort, a
      constant without body and a wrong target are refused. *)
  Definition e1_tr tr s T B :=
    NestedMvpConv.mvp_conv_trb (lookup_global cva_env) NestedMvpInfer.mvp_poly_inst [] tr (tSort s) T B.
  Example cva_traces_ok :
    (e1_tr [NestedMvpInfer.cs_delta_l] Sort.type0 cva_natalias nmc_nat,
     e1_tr [NestedMvpInfer.cs_delta_r] Sort.type0 nmc_nat cva_natalias,
     e1_tr [NestedMvpInfer.cs_delta_l; NestedMvpInfer.cs_delta_l] Sort.type0 (tConst cva_natalias2_name []) nmc_nat,
     e1_tr [NestedMvpInfer.cs_delta_l] Sort.type0 (tConst cva_natalias2_name []) cva_natalias,
     e1_tr [NestedMvpInfer.cs_delta_l] Sort.type1 (tConst cva_natalias1_name []) nmc_nat)
    = (true, true, true, true, true).
  Proof. vm_compute. reflexivity. Qed.
  Example cva_traces_refused :
    (e1_tr [] Sort.type0 cva_natalias nmc_nat,
     e1_tr [NestedMvpInfer.cs_delta_r] Sort.type0 cva_natalias nmc_nat,
     e1_tr [NestedMvpInfer.cs_delta_l; NestedMvpInfer.cs_delta_l] Sort.type0 cva_natalias nmc_nat,
     e1_tr [NestedMvpInfer.cs_delta_l] Sort.type0 (tConst cva_natalias1_name []) nmc_nat,
     e1_tr [NestedMvpInfer.cs_delta_l] Sort.type1 cva_natalias nmc_nat,
     e1_tr [NestedMvpInfer.cs_delta_l] Sort.type0 (tConst cva_natax_name []) nmc_nat,
     e1_tr [NestedMvpInfer.cs_delta_l] Sort.type0 (tConst cva_listalias_name []) nmc_nat)
    = (false, false, false, false, false, false, false).
  Proof. vm_compute. reflexivity. Qed.
  (** The untrusted generator, and the table oracle (the entry point for
      externally produced traces): a wrong trace in the table is refused. *)
  Example cva_delta_gen :
    (NestedMvpConv.mvp_delta_gen cva_env (tConst cva_natalias2_name []) nmc_nat,
     NestedMvpConv.mvp_delta_gen cva_env nmc_nat cva_natalias,
     NestedMvpConv.mvp_delta_gen cva_env (tConst cva_natax_name []) nmc_nat)
    = ([NestedMvpInfer.cs_delta_l; NestedMvpInfer.cs_delta_l], [NestedMvpInfer.cs_delta_r], []).
  Proof. vm_compute. reflexivity. Qed.
  Example cva_table :
    (NestedMvpConv.mvp_cv_table (lookup_global cva_env) NestedMvpInfer.mvp_poly_inst
       [(cva_natalias, (nmc_nat, [NestedMvpInfer.cs_delta_l]))] [] Sort.type0 cva_natalias nmc_nat,
     NestedMvpConv.mvp_cv_table (lookup_global cva_env) NestedMvpInfer.mvp_poly_inst
       [(cva_natalias, (nmc_nat, []))] [] Sort.type0 cva_natalias nmc_nat,
     NestedMvpConv.mvp_cv_table (lookup_global cva_env) NestedMvpInfer.mvp_poly_inst [] [] Sort.type0 cva_natalias nmc_nat)
    = (true, false, false).
  Proof. vm_compute. reflexivity. Qed.

  (** E1 step 1 (conversion inside the inference, [mvp_infer_cv]).
      [e1b_verdicts]: the result-index check and the capture gate, after
      the smallest instance of E1 and now, the closed gate, the environment
      gate. *)
  Definition e1b_verdicts env md :=
    (mvp_indexed_e1a_capb env nm_source (mvp_target_name env nm_source) md,
     mvp_indexed_capb env nm_source (mvp_target_name env nm_source) md,
     mvp_nested_cap_e1a_okb env nm_source md, mvp_nested_cap_okb env nm_source md,
     mvp_nested_okb env nm_source md, mvp_env_okb ((nm_source, InductiveDecl md) :: env)).
  Example cvi_env_ok : mvp_env_okb cvi_env = true.
  Proof. vm_compute. reflexivity. Qed.
  (** Accepted now: the abbreviation is met at the argument of a
      constructor ([T (S n)], [n : cva_natalias] or [cva_natalias2]), at the
      argument of an application ([T (idx_fn n)]), or at the type of the
      function of an application ([T (cvi_f n)], [cvi_f : cvi_arrow]). *)
  Example cvi_succ_accepted_cap :
    (e1b_verdicts cvi_env (cvi_succ_block Sort.type0 cva_natalias),
     e1b_verdicts cvi_env (cvi_succ_block Sort.type0 (tConst cva_natalias2_name [])))
    = ((false, true, false, true, false, true), (false, true, false, true, false, true)).
  Proof. vm_compute. reflexivity. Qed.
  Example cvi_fn_accepted_cap :
    e1b_verdicts cvi_env (cvi_fn_block Sort.type0 cva_natalias) = (false, true, false, true, false, true).
  Proof. vm_compute. reflexivity. Qed.
  Example cvi_farrow_accepted_cap :
    e1b_verdicts cvi_env (cvi_farrow_block cvi_f_name) = (false, true, false, true, false, true).
  Proof. vm_compute. reflexivity. Qed.
  (** Unchanged: the syntactic cases and the smallest instance. *)
  Example cvi_plain_unchanged :
    (e1b_verdicts cvi_env (cvi_succ_block Sort.type0 nmc_nat),
     e1b_verdicts cvi_env (cvi_fn_block Sort.type0 nmc_nat),
     e1b_verdicts cvi_env (cva_block Sort.type0 cva_natalias))
    = ((true, true, true, true, true, true), (true, true, true, true, false, true),
       (true, true, true, true, false, true)).
  Proof. vm_compute. reflexivity. Qed.
  (** Rejected: an abbreviation of another type, a constant without body
      and an abbreviation at another sort, at each of the three sites. *)
  Example cvi_succ_rejected :
    (e1b_verdicts cvi_env (cvi_succ_block Sort.type0 (tConst cva_listalias_name [])),
     e1b_verdicts cvi_env (cvi_succ_block Sort.type0 (tConst cva_natax_name [])),
     e1b_verdicts cvi_env (cvi_succ_block Sort.type1 (tConst cva_natalias1_name [])))
    = ((false, false, false, false, false, false), (false, false, false, false, false, false),
       (false, false, false, false, false, false)).
  Proof. vm_compute. reflexivity. Qed.
  Example cvi_fn_rejected :
    (e1b_verdicts cvi_env (cvi_fn_block Sort.type0 (tConst cva_listalias_name [])),
     e1b_verdicts cvi_env (cvi_fn_block Sort.type0 (tConst cva_natax_name [])),
     e1b_verdicts cvi_env (cvi_fn_block Sort.type1 (tConst cva_natalias1_name [])))
    = ((false, false, false, false, false, false), (false, false, false, false, false, false),
       (false, false, false, false, false, false)).
  Proof. vm_compute. reflexivity. Qed.
  Example cvi_farrow_rejected :
    e1b_verdicts cvi_env (cvi_farrow_block cvi_g_name) = (false, false, false, false, false, false).
  Proof. vm_compute. reflexivity. Qed.
  (** The oracle is an argument of the check: the table-driven oracle
      [mvp_cv_table] in the place of the generator, with the right trace,
      a wrong trace and no entry. *)
  Definition cvi_tbl_check tbl md :=
    mvp_indexed_cvb (NestedMvpConv.mvp_cv_table
        (NestedMvpInfer.mvp_ext_lookup cvi_env nm_source md) NestedMvpInfer.mvp_poly_inst tbl)
      cvi_env nm_source (mvp_target_name cvi_env nm_source) md.
  Example cvi_table :
    (cvi_tbl_check [(cva_natalias, (nmc_nat, [NestedMvpInfer.cs_delta_l]))] (cvi_succ_block Sort.type0 cva_natalias),
     cvi_tbl_check [(cva_natalias, (nmc_nat, []))] (cvi_succ_block Sort.type0 cva_natalias),
     cvi_tbl_check [] (cvi_succ_block Sort.type0 cva_natalias),
     cvi_tbl_check [] (cvi_succ_block Sort.type0 nmc_nat))
    = (true, false, false, true).
  Proof. vm_compute. reflexivity. Qed.

  (** E1 step 2: congruence steps ([cs_ind], [cs_app]).  The components of
      [e1c_verdicts] are: the result-index check with the head-δ oracle and
      now, the capture gate with the head-δ oracle and now, the closed
      gate, the environment gate. *)
  Definition e1c_verdicts env md :=
    (mvp_indexed_e1b_capb env nm_source (mvp_target_name env nm_source) md,
     mvp_indexed_capb env nm_source (mvp_target_name env nm_source) md,
     mvp_nested_cap_e1b_okb env nm_source md, mvp_nested_cap_okb env nm_source md,
     mvp_nested_okb env nm_source md, mvp_env_okb ((nm_source, InductiveDecl md) :: env)).
  Example cvc_env_ok : mvp_env_okb cvc_env = true.
  Proof. vm_compute. reflexivity. Qed.
  (** Accepted now, under an inductive node: [list cva_natalias] and
      [list cva_natalias2] where [list nat] is expected (the shape of
      [list aname] against [list (binder_annot name)]), two nodes deep, the
      abbreviation on the expected side, and a head unfolding followed by a
      congruence ([cva_listalias := list nat] against [list cva_natalias],
      [cvc_listalias2 := list cva_natalias] against [list nat]: the shape of
      [context] against [list context_decl]). *)
  Example cvc_ind_accepted_cap :
    (e1c_verdicts cvc_env (cvc_ix_block (cvc_list nmc_nat) (cvc_list cva_natalias)),
     e1c_verdicts cvc_env (cvc_ix_block (cvc_list nmc_nat) (cvc_list (tConst cva_natalias2_name []))),
     e1c_verdicts cvc_env (cvc_ix_block (cvc_list (cvc_list nmc_nat)) (cvc_list (cvc_list cva_natalias))),
     e1c_verdicts cvc_env (cvc_ix_block (cvc_list cva_natalias) (cvc_list nmc_nat)),
     e1c_verdicts cvc_env (cvc_ix_block (cvc_list cva_natalias) (tConst cva_listalias_name [])),
     e1c_verdicts cvc_env (cvc_ix_block (cvc_list nmc_nat) (tConst cvc_listalias2_name [])))
    = ((false, true, false, true, false, true), (false, true, false, true, false, true),
       (false, true, false, true, false, true), (false, true, false, true, false, true),
       (false, true, false, true, false, true), (false, true, false, true, false, true)).
  Proof. vm_compute. reflexivity. Qed.
  (** Accepted now, under an application node: [cvc_P cva_natalias] where
      [cvc_P nat] is expected, both sides abbreviated, and an application
      under an inductive node. *)
  Example cvc_app_accepted_cap :
    (e1c_verdicts cvc_env (cvc_ix_block (cvc_app cvc_P_name nmc_nat) (cvc_app cvc_P_name cva_natalias)),
     e1c_verdicts cvc_env (cvc_ix_block (cvc_app cvc_P_name cva_natalias)
        (cvc_app cvc_P_name (tConst cva_natalias2_name []))),
     e1c_verdicts cvc_env (cvc_ix_block (cvc_list (cvc_app cvc_P_name nmc_nat))
        (cvc_list (cvc_app cvc_P_name cva_natalias))))
    = ((false, true, false, true, false, true), (false, true, false, true, false, true),
       (false, true, false, true, false, true)).
  Proof. vm_compute. reflexivity. Qed.
  (** Unchanged: the syntactic cases and a head unfolding alone. *)
  Example cvc_plain_unchanged :
    (e1c_verdicts cvc_env (cvc_ix_block (cvc_list nmc_nat) (cvc_list nmc_nat)),
     e1c_verdicts cvc_env (cvc_ix_block (cvc_list nmc_nat) (tConst cva_listalias_name [])),
     e1c_verdicts cvc_env (cvc_ix_block (cvc_app cvc_P_name nmc_nat) (cvc_app cvc_P_name nmc_nat)))
    = ((true, true, true, true, true, true), (true, true, true, true, false, true),
       (true, true, true, true, false, true)).
  Proof. vm_compute. reflexivity. Qed.
  (** Rejected: under [list], a constant without body, an abbreviation of
      another type and an abbreviation at another sort; two different
      nodes; under an application, another function ([cvc_Q], no body) and a
      constant without body. *)
  Example cvc_rejected :
    (e1c_verdicts cvc_env (cvc_ix_block (cvc_list nmc_nat) (cvc_list (tConst cva_natax_name []))),
     e1c_verdicts cvc_env (cvc_ix_block (cvc_list nmc_nat) (cvc_list (tConst cva_listalias_name []))),
     e1c_verdicts cvc_env (cvc_ix_block (cvc_list nmc_nat) (cvc_list (tConst cva_natalias1_name []))),
     e1c_verdicts cvc_env (cvc_ix_block (cvc_list nmc_nat) nmc_nat),
     e1c_verdicts cvc_env (cvc_ix_block (cvc_app cvc_P_name nmc_nat) (cvc_app cvc_Q_name cva_natalias)),
     e1c_verdicts cvc_env (cvc_ix_block (cvc_app cvc_P_name nmc_nat) (cvc_app cvc_P_name (tConst cva_natax_name []))))
    = ((false, false, false, false, false, false), (false, false, false, false, false, false),
       (false, false, false, false, false, false), (false, false, false, false, false, false),
       (false, false, false, false, false, false), (false, false, false, false, false, false)).
  Proof. vm_compute. reflexivity. Qed.
  (** The congruence generator and the trace checker on their own. *)
  Definition e1c_tr tr s T B :=
    NestedMvpConv.mvp_conv_trb (lookup_global cvc_env) NestedMvpInfer.mvp_poly_inst [] tr (tSort s) T B.
  Definition e1c_gen T B := NestedMvpConv.mvp_cong_gen cvc_env cvc_env T B.
  Example cvc_cong_gen :
    (e1c_gen (cvc_list cva_natalias) (cvc_list nmc_nat),
     e1c_gen (tConst cva_listalias_name []) (cvc_list cva_natalias),
     e1c_gen (cvc_list (cvc_list (tConst cva_natalias2_name []))) (cvc_list (cvc_list nmc_nat)),
     e1c_gen (cvc_app cvc_P_name cva_natalias) (cvc_app cvc_P_name nmc_nat),
     e1c_gen (cvc_list nmc_nat) nmc_nat)
    = ([NestedMvpInfer.cs_ind [[NestedMvpInfer.cs_delta_l]]],
       [NestedMvpInfer.cs_delta_l; NestedMvpInfer.cs_ind [[NestedMvpInfer.cs_delta_r]]],
       [NestedMvpInfer.cs_ind [[NestedMvpInfer.cs_ind [[NestedMvpInfer.cs_delta_l; NestedMvpInfer.cs_delta_l]]]]],
       [NestedMvpInfer.cs_app [] [] [] [NestedMvpInfer.cs_delta_l]],
       [NestedMvpInfer.cs_ind []]).
  Proof. vm_compute. reflexivity. Qed.
  Example cvc_traces_ok :
    (e1c_tr [NestedMvpInfer.cs_ind [[NestedMvpInfer.cs_delta_l]]] Sort.type0 (cvc_list cva_natalias) (cvc_list nmc_nat),
     e1c_tr [NestedMvpInfer.cs_delta_l; NestedMvpInfer.cs_ind [[NestedMvpInfer.cs_delta_r]]] Sort.type0
       (tConst cva_listalias_name []) (cvc_list cva_natalias),
     e1c_tr [NestedMvpInfer.cs_ind [[NestedMvpInfer.cs_ind [[NestedMvpInfer.cs_delta_l; NestedMvpInfer.cs_delta_l]]]]] Sort.type0
       (cvc_list (cvc_list (tConst cva_natalias2_name []))) (cvc_list (cvc_list nmc_nat)),
     e1c_tr [NestedMvpInfer.cs_app [] [] [] [NestedMvpInfer.cs_delta_l]] Sort.type0
       (cvc_app cvc_P_name cva_natalias) (cvc_app cvc_P_name nmc_nat),
     e1c_tr [NestedMvpInfer.cs_ind [[]]] Sort.type0 (cvc_list nmc_nat) (cvc_list nmc_nat))
    = (true, true, true, true, true).
  Proof. vm_compute. reflexivity. Qed.
  (** Refused traces: a step after a congruence step; an empty sub-trace
      for two different arguments; a missing sub-trace; the type of the
      node is not the type of the comparison; an argument without body; an
      argument whose declared type is not the type of the telescope entry;
      two different nodes; two different functions; different annotations
      on the two application nodes; the type of the application is not the
      type of the comparison; an empty sub-trace for two different
      arguments of an application. *)
  Example cvc_traces_refused :
    (e1c_tr [NestedMvpInfer.cs_ind [[NestedMvpInfer.cs_delta_l]]; NestedMvpInfer.cs_ind [[]]] Sort.type0
       (cvc_list cva_natalias) (cvc_list nmc_nat),
     e1c_tr [NestedMvpInfer.cs_ind [[]]] Sort.type0 (cvc_list cva_natalias) (cvc_list nmc_nat),
     e1c_tr [NestedMvpInfer.cs_ind []] Sort.type0 (cvc_list cva_natalias) (cvc_list nmc_nat),
     e1c_tr [NestedMvpInfer.cs_ind [[NestedMvpInfer.cs_delta_l]]] Sort.type1 (cvc_list cva_natalias) (cvc_list nmc_nat),
     e1c_tr [NestedMvpInfer.cs_ind [[NestedMvpInfer.cs_delta_l]]] Sort.type0
       (cvc_list (tConst cva_natax_name [])) (cvc_list nmc_nat),
     e1c_tr [NestedMvpInfer.cs_ind [[NestedMvpInfer.cs_delta_l]]] Sort.type0
       (cvc_list (tConst cva_natalias1_name [])) (cvc_list nmc_nat),
     e1c_tr [NestedMvpInfer.cs_ind []] Sort.type0 (cvc_list nmc_nat) nmc_nat,
     e1c_tr [NestedMvpInfer.cs_app [] [] [] [NestedMvpInfer.cs_delta_l]] Sort.type0
       (cvc_app cvc_P_name cva_natalias) (cvc_app cvc_Q_name nmc_nat),
     e1c_tr [NestedMvpInfer.cs_app [] [] [] [NestedMvpInfer.cs_delta_l]] Sort.type0
       (cvc_app cvc_P_name cva_natalias)
       (tApp nm_name cvc_s1 Sort.type0 (tSort Sort.type0) (tSort Sort.type0) (tConst cvc_P_name []) nmc_nat),
     e1c_tr [NestedMvpInfer.cs_app [] [] [] [NestedMvpInfer.cs_delta_l]] Sort.type1
       (cvc_app cvc_P_name cva_natalias) (cvc_app cvc_P_name nmc_nat),
     e1c_tr [NestedMvpInfer.cs_app [] [] [] []] Sort.type0
       (cvc_app cvc_P_name cva_natalias) (cvc_app cvc_P_name nmc_nat))
    = (false, false, false, false, false, false, false, false, false, false, false).
  Proof. vm_compute. reflexivity. Qed.
  (** The table-driven oracle with a congruence trace. *)
  Definition cvc_tbl_check tbl md :=
    mvp_indexed_cvb (NestedMvpConv.mvp_cv_table
        (NestedMvpInfer.mvp_ext_lookup cvc_env nm_source md) NestedMvpInfer.mvp_poly_inst tbl)
      cvc_env nm_source (mvp_target_name cvc_env nm_source) md.
  Example cvc_table :
    (cvc_tbl_check [(cvc_list cva_natalias, (cvc_list nmc_nat, [NestedMvpInfer.cs_ind [[NestedMvpInfer.cs_delta_l]]]))]
       (cvc_ix_block (cvc_list nmc_nat) (cvc_list cva_natalias)),
     cvc_tbl_check [(cvc_list cva_natalias, (cvc_list nmc_nat, [NestedMvpInfer.cs_ind [[]]]))]
       (cvc_ix_block (cvc_list nmc_nat) (cvc_list cva_natalias)),
     cvc_tbl_check [] (cvc_ix_block (cvc_list nmc_nat) (cvc_list cva_natalias)))
    = (true, false, false).
  Proof. vm_compute. reflexivity. Qed.



  (** E1 step 3: the copy-side and occurrence telescopes are checked up to
      conversion.  Verdicts: (order check before step 3, order check, copy
      check before step 3, copy check, capture gate before step 3, capture
      gate, closed gate, environment); per key: (copy lead check before
      step 3, now, container index context check before step 3, now). *)
  Definition e1d_verdicts env md :=
    let tg := mvp_target_name env nm_source in
    (mvp_order_e1c_capb env nm_source tg md, mvp_order_capb env nm_source tg md,
     mvp_copy_e1c_capb env nm_source tg md, mvp_copy_capb env nm_source tg md,
     mvp_nested_cap_e1c_okb env nm_source md, mvp_nested_cap_okb env nm_source md,
     mvp_nested_okb env nm_source md, mvp_env_okb ((nm_source, InductiveDecl md) :: env)).
  Definition e1d_key env md cmd k :=
    let tg := mvp_target_name env nm_source in
    let ue := mvp_key_ue env nm_source k cmd tg md in
    (NestedMvpILead.mvp_copy_lead_okb true env k.1.1 cmd,
     NestedMvpCvLead.mvp_copy_lead_cvb (NestedMvpCvLead.mvp_copy_cv env) env k.1.1 cmd,
     NestedMvpILead.mvp_copy_indices_keyb ue env k cmd,
     NestedMvpCvLead.mvp_copy_indices_cvb (NestedMvpCvLead.mvp_copy_cv env) ue env k cmd).
  Definition e1d_keys env md cmd :=
    map (e1d_key env md cmd) (mvp_keys env nm_source (mvp_target_name env nm_source) md).
  Definition cvl_natax := tConst cva_natax_name [].
  Definition cvl_listalias := tConst cva_listalias_name [].
  Example cvl_envs_ok :
    (mvp_env_okb cvl_env, mvp_env_okb (cvl_lead_env nmc_nat), mvp_env_okb (cvl_lead_env cva_natalias),
     mvp_env_okb (cvl_ix_env nmc_nat), mvp_env_okb (cvl_ix_env cva_natalias))
    = (true, true, true, true, true).
  Proof. vm_compute. reflexivity. Qed.
  (** Occurrence index ([mvp_orig_inst_cvb]): [node (n : A) (v : vec Tree n)]
      with [A] an abbreviation of [nat] is accepted in capture mode, by the
      order check alone. *)
  Example cvl_occ_accepted_cap :
    (e1d_verdicts cvl_env (cvl_occ_block Sort.type0 cva_natalias),
     e1d_verdicts cvl_env (cvl_occ_block Sort.type0 (tConst cva_natalias2_name [])))
    = ((false, true, true, true, false, true, false, true),
       (false, true, true, true, false, true, false, true)).
  Proof. vm_compute. reflexivity. Qed.
  Example cvl_occ_plain_unchanged :
    e1d_verdicts cvl_env (cvl_occ_block Sort.type0 nmc_nat) = (true, true, true, true, true, true, true, true).
  Proof. vm_compute. reflexivity. Qed.
  (** Rejected: a constant without body, an abbreviation declared at another
      sort, an abbreviation of another type. *)
  Example cvl_occ_rejected :
    (e1d_verdicts cvl_env (cvl_occ_block Sort.type0 cvl_natax),
     e1d_verdicts cvl_env (cvl_occ_block Sort.type1 (tConst cva_natalias1_name [])),
     e1d_verdicts cvl_env (cvl_occ_block Sort.type0 cvl_listalias))
    = ((false, false, true, true, false, false, false, false),
       (false, false, true, true, false, false, false, false),
       (false, false, true, true, false, false, false, false)).
  Proof. vm_compute. reflexivity. Qed.
  (** Copy lead ([mvp_copy_lead_cvb]): the index arguments inside the
      container, [lcons (n : X) (a : A) (v : cvl_lvec A n) : cvl_lvec A (S n)]
      with [X] an abbreviation of [nat], accepted by the copy check alone. *)
  Example cvl_lead_accepted_cap :
    (e1d_verdicts (cvl_lead_env cva_natalias) cvl_lead_tree,
     e1d_keys (cvl_lead_env cva_natalias) cvl_lead_tree (cvl_lvec_block cva_natalias))
    = ((true, true, false, true, false, true, false, true), [(false, true, true, true)]).
  Proof. vm_compute. reflexivity. Qed.
  Example cvl_lead_plain_unchanged :
    (e1d_verdicts (cvl_lead_env nmc_nat) cvl_lead_tree,
     e1d_keys (cvl_lead_env nmc_nat) cvl_lead_tree (cvl_lvec_block nmc_nat))
    = ((true, true, true, true, true, true, true, true), [(true, true, true, true)]).
  Proof. vm_compute. reflexivity. Qed.
  Example cvl_lead_rejected :
    ((e1d_verdicts (cvl_lead_env cvl_natax) cvl_lead_tree,
      e1d_keys (cvl_lead_env cvl_natax) cvl_lead_tree (cvl_lvec_block cvl_natax)),
     (e1d_verdicts (cvl_lead_env cvl_listalias) cvl_lead_tree,
      e1d_keys (cvl_lead_env cvl_listalias) cvl_lead_tree (cvl_lvec_block cvl_listalias)))
    = (((true, true, false, false, false, false, false, false), [(false, false, true, true)]),
       ((true, true, false, false, false, false, false, false), [(false, false, true, true)])).
  Proof. vm_compute. reflexivity. Qed.
  (** Container index context ([mvp_copy_indices_cvb], over
      [mvp_ctx_check_cv]): [cvl_ivec (A : Type0) : forall m : X, vec nat m -> Type0]
      with [X] an abbreviation of [nat]; the type of the second index is
      typed up to conversion, and so are the index arguments [0] against [X]
      in the container and at the occurrence. *)
  Example cvl_ix_accepted_cap :
    (e1d_verdicts (cvl_ix_env cva_natalias) cvl_ix_tree,
     e1d_keys (cvl_ix_env cva_natalias) cvl_ix_tree (cvl_ivec_block cva_natalias))
    = ((false, true, false, true, false, true, false, true), [(false, true, false, true)]).
  Proof. vm_compute. reflexivity. Qed.
  Example cvl_ix_plain_unchanged :
    (e1d_verdicts (cvl_ix_env nmc_nat) cvl_ix_tree,
     e1d_keys (cvl_ix_env nmc_nat) cvl_ix_tree (cvl_ivec_block nmc_nat))
    = ((true, true, true, true, true, true, true, true), [(true, true, true, true)]).
  Proof. vm_compute. reflexivity. Qed.
  Example cvl_ix_rejected :
    ((e1d_verdicts (cvl_ix_env cvl_natax) cvl_ix_tree,
      e1d_keys (cvl_ix_env cvl_natax) cvl_ix_tree (cvl_ivec_block cvl_natax)),
     (e1d_verdicts (cvl_ix_env cvl_listalias) cvl_ix_tree,
      e1d_keys (cvl_ix_env cvl_listalias) cvl_ix_tree (cvl_ivec_block cvl_listalias)))
    = (((false, false, false, false, false, false, false, false), [(false, false, false, false)]),
       ((false, false, false, false, false, false, false, false), [(false, false, false, false)])).
  Proof. vm_compute. reflexivity. Qed.
  (** The oracle is an argument of these checks too: the table-driven oracle
      in the place of the generator (right trace, wrong trace, no entry,
      and a block that needs no conversion). *)
  Definition cvl_tbl_order tbl md :=
    mvp_order_cvb (NestedMvpConv.mvp_cv_table
        (NestedMvpInfer.mvp_ext_lookup cvl_env nm_source md) NestedMvpInfer.mvp_poly_inst tbl)
      cvl_env nm_source (mvp_target_name cvl_env nm_source) md.
  Definition cvl_tbl_lead tbl :=
    NestedMvpCvLead.mvp_copy_lead_cvb (NestedMvpConv.mvp_cv_table
        (lookup_global (cvl_lead_env cva_natalias)) NestedMvpInfer.mvp_poly_inst tbl)
      (cvl_lead_env cva_natalias) cvl_lvec_name (cvl_lvec_block cva_natalias).
  Example cvl_table :
    (cvl_tbl_order [(cva_natalias, (nmc_nat, [NestedMvpInfer.cs_delta_l]))] (cvl_occ_block Sort.type0 cva_natalias),
     cvl_tbl_order [(cva_natalias, (nmc_nat, []))] (cvl_occ_block Sort.type0 cva_natalias),
     cvl_tbl_order [] (cvl_occ_block Sort.type0 cva_natalias),
     cvl_tbl_order [] (cvl_occ_block Sort.type0 nmc_nat),
     cvl_tbl_lead [(cva_natalias, (nmc_nat, [NestedMvpInfer.cs_delta_l]))],
     cvl_tbl_lead [(cva_natalias, (nmc_nat, [NestedMvpInfer.cs_delta_r]))],
     cvl_tbl_lead [])
    = (true, false, false, true, true, false, false).
  Proof. vm_compute. reflexivity. Qed.

  (** G7b-1 (B9, first stage): a key argument may name the block at CLOSED
      index arguments.  [node (l : list (T 0)) : T 1] is accepted in the
      closed mode and in the capture mode, alone or together with the G7a
      shape ([node (n : nat) (l : list (T 1)) (t : T n) : T (S n)]). *)
  Example kidx_closed_copy_ok : mvp_copy_okb nmc_ln_env nm_source (mvp_target_name nmc_ln_env nm_source) kidx_closed_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_closed_copy_cap_ok : mvp_copy_capb nmc_ln_env nm_source (mvp_target_name nmc_ln_env nm_source) kidx_closed_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_closed_nested_ok : mvp_nested_okb nmc_ln_env nm_source kidx_closed_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_closed_nested_cap_ok : mvp_nested_cap_okb nmc_ln_env nm_source kidx_closed_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_closed_env_ok : mvp_env_okb ((nm_source, InductiveDecl kidx_closed_block) :: nmc_ln_env) = true.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_mixed_nested_ok : mvp_nested_okb nmc_ln_env nm_source kidx_mixed_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_mixed_nested_cap_ok : mvp_nested_cap_okb nmc_ln_env nm_source kidx_mixed_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_mixed_env_ok : mvp_env_okb ((nm_source, InductiveDecl kidx_mixed_block) :: nmc_ln_env) = true.
  Proof. vm_compute. reflexivity. Qed.

  (** First-version restrictions of G7b-1, still REJECTED: an index argument
      outside the [mvp_infer] fragment, an ill-typed index argument, and a
      lambda key argument over an indexed body.  An index argument that is a
      field variable ([list (T n)]) stays rejected in the CLOSED mode; the
      capture mode accepts it since G7b-2 (below). *)
  Example kidx_cap_copy_rejected : mvp_copy_okb nmc_ln_env nm_source (mvp_target_name nmc_ln_env nm_source) kidx_cap_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_cap_rejected : mvp_nested_okb nmc_ln_env nm_source kidx_cap_block = false.
  Proof. vm_compute. reflexivity. Qed.
  (** G7b-2 (B9, second stage): an index argument of a direct key argument may
      mention CAPTURED fields, in the capture mode only.
      [node (n : nat) (l : list (T n)) : T (S n)] compiles to the copy
      [list_T : nat -> Type := nil (n : nat) : list_T n
         | cons (n : nat) (x : T n) (xs : list_T n) : list_T n]
      and is accepted by the capture gate (the two closed-mode verdicts above
      stay rejected: the strict dependency check [mvp_deps_okb] of the closed
      gate does not know captures inside a key argument). *)
  Example kidx_cap_copy_cap_ok : mvp_copy_capb nmc_ln_env nm_source (mvp_target_name nmc_ln_env nm_source) kidx_cap_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_cap_deps_strict_rejected : mvp_deps_okb nmc_ln_env nm_source (mvp_target_name nmc_ln_env nm_source) kidx_cap_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_cap_deps_cap_ok : mvp_deps_capb nmc_ln_env nm_source (mvp_target_name nmc_ln_env nm_source) kidx_cap_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_cap_nested_cap_ok : mvp_nested_cap_okb nmc_ln_env nm_source kidx_cap_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_cap_env_ok : mvp_env_okb ((nm_source, InductiveDecl kidx_cap_block) :: nmc_ln_env) = true.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_cap_succ_rejected : mvp_nested_okb nmc_ln_env nm_source kidx_cap_succ_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_cap_succ_nested_cap_ok : mvp_nested_cap_okb nmc_ln_env nm_source kidx_cap_succ_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_cap_succ_env_ok : mvp_env_okb ((nm_source, InductiveDecl kidx_cap_succ_block) :: nmc_ln_env) = true.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_cap_two_rejected : mvp_nested_okb nmc_ln_env nm_source kidx_cap_two_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_cap_two_nested_cap_ok : mvp_nested_cap_okb nmc_ln_env nm_source kidx_cap_two_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_cap_two_env_ok : mvp_env_okb ((nm_source, InductiveDecl kidx_cap_two_block) :: nmc_ln_env) = true.
  Proof. vm_compute. reflexivity. Qed.
  (** First-version restrictions of G7b-2, all REJECTED: a field in an index
      argument that is not a fixed field (weak dependency check), an index
      argument over a field outside the [mvp_infer] fragment, an ill-typed
      one, and a lambda key argument whose body mentions a field (G7c). *)
  Example kidx_cap_nonfixed_deps_cap_rejected : mvp_deps_capb nmc_ln_env nm_source (mvp_target_name nmc_ln_env nm_source) kidx_cap_nonfixed_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_cap_nonfixed_rejected : mvp_nested_okb nmc_ln_env nm_source kidx_cap_nonfixed_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_cap_nonfixed_rejected_cap : mvp_nested_cap_okb nmc_ln_env nm_source kidx_cap_nonfixed_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_cap_app_deps_cap_ok : mvp_deps_capb nmc_ln_env nm_source (mvp_target_name nmc_ln_env nm_source) kidx_cap_app_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_cap_app_copy_cap_rejected : mvp_copy_capb nmc_ln_env nm_source (mvp_target_name nmc_ln_env nm_source) kidx_cap_app_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_cap_app_rejected : mvp_nested_okb nmc_ln_env nm_source kidx_cap_app_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_cap_app_rejected_cap : mvp_nested_cap_okb nmc_ln_env nm_source kidx_cap_app_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_cap_app_env_rejected : mvp_env_okb ((nm_source, InductiveDecl kidx_cap_app_block) :: nmc_ln_env) = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_cap_illtyped_deps_cap_ok : mvp_deps_capb nmc_ln_env nm_source (mvp_target_name nmc_ln_env nm_source) kidx_cap_illtyped_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_cap_illtyped_copy_cap_rejected : mvp_copy_capb nmc_ln_env nm_source (mvp_target_name nmc_ln_env nm_source) kidx_cap_illtyped_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_cap_illtyped_rejected : mvp_nested_okb nmc_ln_env nm_source kidx_cap_illtyped_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_cap_illtyped_rejected_cap : mvp_nested_cap_okb nmc_ln_env nm_source kidx_cap_illtyped_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_cap_illtyped_env_rejected : mvp_env_okb ((nm_source, InductiveDecl kidx_cap_illtyped_block) :: nmc_ln_env) = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_cap_lam_deps_cap_ok : mvp_deps_capb pfbox_env nm_source (mvp_target_name pfbox_env nm_source) kidx_cap_lam_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_cap_lam_copy_cap_ok : mvp_copy_capb pfbox_env nm_source (mvp_target_name pfbox_env nm_source) kidx_cap_lam_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_cap_lam_rejected : mvp_nested_okb pfbox_env nm_source kidx_cap_lam_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_cap_lam_rejected_cap : mvp_nested_cap_okb pfbox_env nm_source kidx_cap_lam_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_cap_lam_env_rejected : mvp_env_okb ((nm_source, InductiveDecl kidx_cap_lam_block) :: pfbox_env) = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_app_copy_rejected : mvp_copy_okb nmc_ln_env nm_source (mvp_target_name nmc_ln_env nm_source) kidx_app_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_app_copy_cap_rejected : mvp_copy_capb nmc_ln_env nm_source (mvp_target_name nmc_ln_env nm_source) kidx_app_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_app_rejected : mvp_nested_okb nmc_ln_env nm_source kidx_app_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_app_rejected_cap : mvp_nested_cap_okb nmc_ln_env nm_source kidx_app_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_illtyped_copy_rejected : mvp_copy_okb nmc_ln_env nm_source (mvp_target_name nmc_ln_env nm_source) kidx_illtyped_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_illtyped_copy_cap_rejected : mvp_copy_capb nmc_ln_env nm_source (mvp_target_name nmc_ln_env nm_source) kidx_illtyped_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_illtyped_rejected : mvp_nested_okb nmc_ln_env nm_source kidx_illtyped_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_illtyped_rejected_cap : mvp_nested_cap_okb nmc_ln_env nm_source kidx_illtyped_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_lam_copy_rejected : mvp_copy_okb pfbox_env nm_source (mvp_target_name pfbox_env nm_source) kidx_lam_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_lam_copy_cap_ok : mvp_copy_capb pfbox_env nm_source (mvp_target_name pfbox_env nm_source) kidx_lam_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_lam_rejected : mvp_nested_okb pfbox_env nm_source kidx_lam_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_lam_rejected_cap : mvp_nested_cap_okb pfbox_env nm_source kidx_lam_block = false.
  Proof. vm_compute. reflexivity. Qed.
  (** G5 stage 2: indexed containers. *)
  Example vec_container_env_ok : mvp_env_okb vec_env = true.
  Proof. vm_compute. reflexivity. Qed.
  Example vtree_nested_ok : mvp_nested_okb vec_env nm_source vtree_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example vtree_env_ok : mvp_env_okb ((nm_source, InductiveDecl vtree_block) :: vec_env) = true.
  Proof. vm_compute. reflexivity. Qed.
  Example vlist_container_env_ok : mvp_env_okb vlist_env = true.
  Proof. vm_compute. reflexivity. Qed.
  Example vltree_nested_ok : mvp_nested_okb vlist_env nm_source vltree_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example vltree_env_ok : mvp_env_okb ((nm_source, InductiveDecl vltree_block) :: vlist_env) = true.
  Proof. vm_compute. reflexivity. Qed.
  (** Nonuniform container parameter: no genuine occurrence ([mvp_iocc]
      requires [mvp_icontainer]), so the field is refused by [mvp_fields_okb]. *)
  Example nuvec_no_keys : mvp_keys nuvec_env nm_source (mvp_target_name nuvec_env nm_source) vtree_block = [].
  Proof. vm_compute. reflexivity. Qed.
  Example nuvec_fields_rejected : mvp_fields_okb nuvec_env nm_source (mvp_target_name nuvec_env nm_source) vtree_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example nuvec_rejected : mvp_nested_okb nuvec_env nm_source vtree_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example nuvec_rejected_cap : mvp_nested_cap_okb nuvec_env nm_source vtree_block = false.
  Proof. vm_compute. reflexivity. Qed.
  (** Lambda key argument: recognised as an occurrence since G6 (A)
      ([lam_occ_arg]), so [mvp_fields_okb] passes; refused by the copy
      check ([mvp_args_okb]: not a direct, closed or (A) lambda argument,
      and [pb] uses [P] at an earlier field). *)
  Example pbox_fields_ok : mvp_fields_okb pbox_env nm_source (mvp_target_name pbox_env nm_source) ptree_lam_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example pbox_copy_rejected : mvp_copy_okb pbox_env nm_source (mvp_target_name pbox_env nm_source) ptree_lam_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example pbox_lam_rejected : mvp_nested_okb pbox_env nm_source ptree_lam_block = false.
  Proof. vm_compute. reflexivity. Qed.
  (** G7c-2a (B10): accepted by the capture gate, the redex argument of
      [P n] being the earlier field [n : nat] of [pb] (the two closed-mode
      verdicts above are unchanged). *)
  Example pbox_lam_nested_cap_ok : mvp_nested_cap_okb pbox_env nm_source ptree_lam_block = true.
  Proof. vm_compute. reflexivity. Qed.
  (** G6 (A): lambda key argument [fun _ => Tree] in [pfbox]; the field
      [forall n, P n] is copied as [nat -> Tree] (β-field). *)
  Example pfbox_container_env_ok : mvp_env_okb pfbox_env = true.
  Proof. vm_compute. reflexivity. Qed.
  Example pfbox_copy_ok : mvp_copy_okb pfbox_env nm_source (mvp_target_name pfbox_env nm_source) pftree_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example pfbox_nested_ok : mvp_nested_okb pfbox_env nm_source pftree_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example pfbox_env_ok : mvp_env_okb ((nm_source, InductiveDecl pftree_block) :: pfbox_env) = true.
  Proof. vm_compute. reflexivity. Qed.
  (** Index type mentioning the container parameter: refused by the copy check. *)
  Example eqbox_copy_rejected : mvp_copy_okb eqbox_env nm_source (mvp_target_name eqbox_env nm_source) eqtree_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example eqbox_rejected : mvp_nested_okb eqbox_env nm_source eqtree_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example eqbox_rejected_cap : mvp_nested_cap_okb eqbox_env nm_source eqtree_block = false.
  Proof. vm_compute. reflexivity. Qed.
  (** Original index argument mentioning an earlier occurrence: refused by [mvp_deps_okb]. *)
  Example vbad_deps_rejected : mvp_deps_okb vec_env nm_source (mvp_target_name vec_env nm_source) vbad_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example vbad_rejected : mvp_nested_okb vec_env nm_source vbad_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example vbad_rejected_cap : mvp_nested_cap_okb vec_env nm_source vbad_block = false.
  Proof. vm_compute. reflexivity. Qed.
  (** G6 (B1): closed key argument [nat] in [pair nat Tree]. *)
  Example pair_container_env_ok : mvp_env_okb pair_env = true.
  Proof. vm_compute. reflexivity. Qed.
  Example pair_copy_ok : mvp_copy_okb pair_env nm_source (mvp_target_name pair_env nm_source) pairtree_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example pair_nested_ok : mvp_nested_okb pair_env nm_source pairtree_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example pair_tree_env_ok : mvp_env_okb ((nm_source, InductiveDecl pairtree_block) :: pair_env) = true.
  Proof. vm_compute. reflexivity. Qed.
  (** G6b: the key argument [n] of [ctxbox (fun k => Tree) n] is an earlier
      field, captured by the copy as a leading parameter (one key, one
      capture).  The closed copy restriction [mvp_copy_okb] refuses the
      block, so does the closed mode [mvp_nested_okb]; the capture mode
      [mvp_nested_cap_okb] accepts it and [mvp_env_okb] with it (the block
      is interpreted by [nested_tau_step], see [genv_checked]). *)
  Example ctxbox_container_env_ok : mvp_env_okb ctxbox_env = true.
  Proof. vm_compute. reflexivity. Qed.
  Example ctxtree_key_caps : map (fun k => #|mvp_key_caps ctxbox_env nm_source (mvp_target_name ctxbox_env nm_source) ctxtree_block k|)
    (mvp_keys ctxbox_env nm_source (mvp_target_name ctxbox_env nm_source) ctxtree_block) = [1].
  Proof. vm_compute. reflexivity. Qed.
  Example ctxtree_copy_capb : mvp_copy_capb ctxbox_env nm_source (mvp_target_name ctxbox_env nm_source) ctxtree_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example ctxtree_copy_closed_rejected : mvp_copy_okb ctxbox_env nm_source (mvp_target_name ctxbox_env nm_source) ctxtree_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example ctxtree_closed_rejected : mvp_nested_okb ctxbox_env nm_source ctxtree_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example ctxtree_tau_block_ok :
    TauCorr.tau_block_okb (mvp_target_name ctxbox_env nm_source)
      (mvp_compile ctxbox_env nm_source (mvp_target_name ctxbox_env nm_source) ctxtree_block) = true.
  Proof. vm_compute. reflexivity. Qed.
  Example ctxtree_nested_cap_ok : mvp_nested_cap_okb ctxbox_env nm_source ctxtree_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example ctxtree_env_ok : mvp_env_okb ((nm_source, InductiveDecl ctxtree_block) :: ctxbox_env) = true.
  Proof. vm_compute. reflexivity. Qed.
  Example ctxtree_caps_fn :
    map (mvp_caps_fn ctxbox_env nm_source (mvp_target_name ctxbox_env nm_source) ctxtree_block) [0; 1; 2] = [0; 1; 0].
  Proof. vm_compute. reflexivity. Qed.
  (** G7c-1 (B1): lambda key arguments at index arguments over the captures
      and the lambda binder, in the capture mode.  The compiled copy is
      [ctxbox_T : nat -> Type0 := mk (n : nat) (x : T n) : ctxbox_T n]. *)
  Example kidx_clam_var_copy_cap_ok : mvp_copy_capb ctxbox_env nm_source (mvp_target_name ctxbox_env nm_source) kidx_clam_var_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_clam_var_copy_rejected : mvp_copy_okb ctxbox_env nm_source (mvp_target_name ctxbox_env nm_source) kidx_clam_var_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_clam_var_rejected : mvp_nested_okb ctxbox_env nm_source kidx_clam_var_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_clam_var_nested_cap_ok : mvp_nested_cap_okb ctxbox_env nm_source kidx_clam_var_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_clam_var_env_ok : mvp_env_okb ((nm_source, InductiveDecl kidx_clam_var_block) :: ctxbox_env) = true.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_clam_const_copy_cap_ok : mvp_copy_capb ctxbox_env nm_source (mvp_target_name ctxbox_env nm_source) kidx_clam_const_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_clam_const_copy_rejected : mvp_copy_okb ctxbox_env nm_source (mvp_target_name ctxbox_env nm_source) kidx_clam_const_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_clam_const_rejected : mvp_nested_okb ctxbox_env nm_source kidx_clam_const_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_clam_const_nested_cap_ok : mvp_nested_cap_okb ctxbox_env nm_source kidx_clam_const_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_clam_const_env_ok : mvp_env_okb ((nm_source, InductiveDecl kidx_clam_const_block) :: ctxbox_env) = true.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_clam_cap_copy_cap_ok : mvp_copy_capb ctxbox_env nm_source (mvp_target_name ctxbox_env nm_source) kidx_clam_cap_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_clam_cap_copy_rejected : mvp_copy_okb ctxbox_env nm_source (mvp_target_name ctxbox_env nm_source) kidx_clam_cap_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_clam_cap_rejected : mvp_nested_okb ctxbox_env nm_source kidx_clam_cap_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_clam_cap_nested_cap_ok : mvp_nested_cap_okb ctxbox_env nm_source kidx_clam_cap_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_clam_cap_env_ok : mvp_env_okb ((nm_source, InductiveDecl kidx_clam_cap_block) :: ctxbox_env) = true.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_clam_succ_copy_cap_ok : mvp_copy_capb ctxbox_env nm_source (mvp_target_name ctxbox_env nm_source) kidx_clam_succ_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_clam_succ_copy_rejected : mvp_copy_okb ctxbox_env nm_source (mvp_target_name ctxbox_env nm_source) kidx_clam_succ_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_clam_succ_rejected : mvp_nested_okb ctxbox_env nm_source kidx_clam_succ_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_clam_succ_nested_cap_ok : mvp_nested_cap_okb ctxbox_env nm_source kidx_clam_succ_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_clam_succ_env_ok : mvp_env_okb ((nm_source, InductiveDecl kidx_clam_succ_block) :: ctxbox_env) = true.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_clam_var_key_caps : map (fun k => #|mvp_key_caps ctxbox_env nm_source (mvp_target_name ctxbox_env nm_source) kidx_clam_var_block k|)
    (mvp_keys ctxbox_env nm_source (mvp_target_name ctxbox_env nm_source) kidx_clam_var_block) = [1].
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_clam_cap_deps_rejected : mvp_deps_okb ctxbox_env nm_source (mvp_target_name ctxbox_env nm_source) kidx_clam_cap_block = false.
  Proof. vm_compute. reflexivity. Qed.
  (** First-version restrictions of G7c-1. *)
  Example kidx_clam_app_copy_cap_rejected : mvp_copy_capb ctxbox_env nm_source (mvp_target_name ctxbox_env nm_source) kidx_clam_app_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_clam_app_rejected_cap : mvp_nested_cap_okb ctxbox_env nm_source kidx_clam_app_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_clam_app_env_rejected : mvp_env_okb ((nm_source, InductiveDecl kidx_clam_app_block) :: ctxbox_env) = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_clam_illtyped_copy_cap_rejected : mvp_copy_capb ctxbox_env nm_source (mvp_target_name ctxbox_env nm_source) kidx_clam_illtyped_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_clam_illtyped_rejected_cap : mvp_nested_cap_okb ctxbox_env nm_source kidx_clam_illtyped_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_clam_illtyped_env_rejected : mvp_env_okb ((nm_source, InductiveDecl kidx_clam_illtyped_block) :: ctxbox_env) = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_clam_pi_tau_rejected : TauCorr.tau_block_okb (mvp_target_name ctxbox_env nm_source)
      (mvp_compile ctxbox_env nm_source (mvp_target_name ctxbox_env nm_source) kidx_clam_pi_block) = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_clam_pi_rejected : mvp_nested_okb ctxbox_env nm_source kidx_clam_pi_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_clam_pi_rejected_cap : mvp_nested_cap_okb ctxbox_env nm_source kidx_clam_pi_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_clam_pi_env_rejected : mvp_env_okb ((nm_source, InductiveDecl kidx_clam_pi_block) :: ctxbox_env) = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_clam_redex_tau_rejected : TauCorr.tau_block_okb (mvp_target_name ctxbox_env nm_source)
      (mvp_compile ctxbox_env nm_source (mvp_target_name ctxbox_env nm_source) kidx_clam_redex_block) = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_clam_redex_rejected : mvp_nested_okb ctxbox_env nm_source kidx_clam_redex_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_clam_redex_rejected_cap : mvp_nested_cap_okb ctxbox_env nm_source kidx_clam_redex_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_clam_redex_env_rejected : mvp_env_okb ((nm_source, InductiveDecl kidx_clam_redex_block) :: ctxbox_env) = false.
  Proof. vm_compute. reflexivity. Qed.
  (** The lambda keys of [pfbox] now pass the copy check of the capture mode;
      the blocks stay rejected, the field being a function into the block. *)
  Example kidx_lam_tau_rejected : TauCorr.tau_block_okb (mvp_target_name pfbox_env nm_source)
      (mvp_compile pfbox_env nm_source (mvp_target_name pfbox_env nm_source) kidx_lam_block) = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_cap_lam_tau_rejected : TauCorr.tau_block_okb (mvp_target_name pfbox_env nm_source)
      (mvp_compile pfbox_env nm_source (mvp_target_name pfbox_env nm_source) kidx_cap_lam_block) = false.
  Proof. vm_compute. reflexivity. Qed.
  (** G7c-2a (B10): the redex argument of a β-field is an earlier fixed
      field of the container constructor (capture gate only). *)
  Example kidx_pbox_var_copy_cap_ok : mvp_copy_capb pbox_env nm_source (mvp_target_name pbox_env nm_source) kidx_pbox_var_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_pbox_var_copy_rejected : mvp_copy_okb pbox_env nm_source (mvp_target_name pbox_env nm_source) kidx_pbox_var_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_pbox_var_rejected : mvp_nested_okb pbox_env nm_source kidx_pbox_var_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_pbox_var_nested_cap_ok : mvp_nested_cap_okb pbox_env nm_source kidx_pbox_var_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_pbox_var_env_ok : mvp_env_okb ((nm_source, InductiveDecl kidx_pbox_var_block) :: pbox_env) = true.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_pbox_cap_copy_cap_ok : mvp_copy_capb pbox_env nm_source (mvp_target_name pbox_env nm_source) kidx_pbox_cap_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_pbox_cap_copy_rejected : mvp_copy_okb pbox_env nm_source (mvp_target_name pbox_env nm_source) kidx_pbox_cap_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_pbox_cap_rejected : mvp_nested_okb pbox_env nm_source kidx_pbox_cap_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_pbox_cap_nested_cap_ok : mvp_nested_cap_okb pbox_env nm_source kidx_pbox_cap_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_pbox_cap_env_ok : mvp_env_okb ((nm_source, InductiveDecl kidx_pbox_cap_block) :: pbox_env) = true.
  Proof. vm_compute. reflexivity. Qed.
  Example pbox2_lam_copy_cap_ok : mvp_copy_capb pbox2_env nm_source (mvp_target_name pbox2_env nm_source) ptree2_lam_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example pbox2_lam_copy_rejected : mvp_copy_okb pbox2_env nm_source (mvp_target_name pbox2_env nm_source) ptree2_lam_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example pbox2_lam_rejected : mvp_nested_okb pbox2_env nm_source ptree2_lam_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example pbox2_lam_nested_cap_ok : mvp_nested_cap_okb pbox2_env nm_source ptree2_lam_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example pbox2_lam_env_ok : mvp_env_okb ((nm_source, InductiveDecl ptree2_lam_block) :: pbox2_env) = true.
  Proof. vm_compute. reflexivity. Qed.
  Example pbox_lam_copy_cap_ok : mvp_copy_capb pbox_env nm_source (mvp_target_name pbox_env nm_source) ptree_lam_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example pbox_lam_env_ok : mvp_env_okb ((nm_source, InductiveDecl ptree_lam_block) :: pbox_env) = true.
  Proof. vm_compute. reflexivity. Qed.
  Example pbox2_container_env_ok : mvp_env_okb pbox2_env = true.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_pbox_cap_deps_rejected : mvp_deps_okb pbox_env nm_source (mvp_target_name pbox_env nm_source) kidx_pbox_cap_block = false.
  Proof. vm_compute. reflexivity. Qed.
  (** First-version restrictions: the earlier field must be fixed, not a
      β-field, and of the domain of the lambda. *)
  Example pboxd_lam_copy_cap_rejected : mvp_copy_capb pboxd_env nm_source (mvp_target_name pboxd_env nm_source) ptreed_lam_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example pboxd_lam_rejected : mvp_nested_okb pboxd_env nm_source ptreed_lam_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example pboxd_lam_rejected_cap : mvp_nested_cap_okb pboxd_env nm_source ptreed_lam_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example pboxd_lam_env_rejected : mvp_env_okb ((nm_source, InductiveDecl ptreed_lam_block) :: pboxd_env) = false.
  Proof. vm_compute. reflexivity. Qed.
  Example pboxr_lam_copy_cap_rejected : mvp_copy_capb pboxr_env nm_source (mvp_target_name pboxr_env nm_source) ptreer_lam_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example pboxr_lam_rejected : mvp_nested_okb pboxr_env nm_source ptreer_lam_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example pboxr_lam_rejected_cap : mvp_nested_cap_okb pboxr_env nm_source ptreer_lam_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example pboxr_lam_env_rejected : mvp_env_okb ((nm_source, InductiveDecl ptreer_lam_block) :: pboxr_env) = false.
  Proof. vm_compute. reflexivity. Qed.
  Example pboxb_lam_copy_cap_rejected : mvp_copy_capb pboxb_env nm_source (mvp_target_name pboxb_env nm_source) ptreeb_lam_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example pboxb_lam_rejected : mvp_nested_okb pboxb_env nm_source ptreeb_lam_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example pboxb_lam_rejected_cap : mvp_nested_cap_okb pboxb_env nm_source ptreeb_lam_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example pboxb_lam_env_rejected : mvp_env_okb ((nm_source, InductiveDecl ptreeb_lam_block) :: pboxb_env) = false.
  Proof. vm_compute. reflexivity. Qed.
  Example pboxd_container_env_ok : mvp_env_okb pboxd_env = true.
  Proof. vm_compute. reflexivity. Qed.
  Example pboxb_container_env_ok : mvp_env_okb pboxb_env = true.
  Proof. vm_compute. reflexivity. Qed.
  (** G7c-2b: lambda keys of indexed containers (capture mode only). *)
  Example pall_lam_copy_cap_ok : mvp_copy_capb pall_env nm_source (mvp_target_name pall_env nm_source) pall_lam_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example pall_lam_copy_rejected : mvp_copy_okb pall_env nm_source (mvp_target_name pall_env nm_source) pall_lam_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example pall_lam_rejected : mvp_nested_okb pall_env nm_source pall_lam_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example pall_lam_nested_cap_ok : mvp_nested_cap_okb pall_env nm_source pall_lam_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example pall_lam_env_ok : mvp_env_okb ((nm_source, InductiveDecl pall_lam_block) :: pall_env) = true.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_pall_copy_cap_ok : mvp_copy_capb pall_env nm_source (mvp_target_name pall_env nm_source) kidx_pall_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_pall_copy_rejected : mvp_copy_okb pall_env nm_source (mvp_target_name pall_env nm_source) kidx_pall_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_pall_rejected : mvp_nested_okb pall_env nm_source kidx_pall_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_pall_nested_cap_ok : mvp_nested_cap_okb pall_env nm_source kidx_pall_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example kidx_pall_env_ok : mvp_env_okb ((nm_source, InductiveDecl kidx_pall_block) :: pall_env) = true.
  Proof. vm_compute. reflexivity. Qed.
  Example pall_container_env_ok : mvp_env_okb pall_env = true.
  Proof. vm_compute. reflexivity. Qed.
  (** Rejected: an index of a recursive field or of the result mentions a field
      at or after the first β-field. *)
  Example pallbad_lam_copy_cap_rejected : mvp_copy_capb pallbad_env nm_source (mvp_target_name pallbad_env nm_source) pallbad_lam_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example pallbad_lam_rejected : mvp_nested_okb pallbad_env nm_source pallbad_lam_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example pallbad_lam_rejected_cap : mvp_nested_cap_okb pallbad_env nm_source pallbad_lam_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example pallbad_lam_env_rejected : mvp_env_okb ((nm_source, InductiveDecl pallbad_lam_block) :: pallbad_env) = false.
  Proof. vm_compute. reflexivity. Qed.
  Example pallres_lam_copy_cap_rejected : mvp_copy_capb pallres_env nm_source (mvp_target_name pallres_env nm_source) pallres_lam_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example pallres_lam_rejected : mvp_nested_okb pallres_env nm_source pallres_lam_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example pallres_lam_rejected_cap : mvp_nested_cap_okb pallres_env nm_source pallres_lam_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example pallres_lam_env_rejected : mvp_env_okb ((nm_source, InductiveDecl pallres_lam_block) :: pallres_env) = false.
  Proof. vm_compute. reflexivity. Qed.
  Example pallbad_container_env_ok : mvp_env_okb pallbad_env = true.
  Proof. vm_compute. reflexivity. Qed.
  Example pallres_container_env_ok : mvp_env_okb pallres_env = true.
  Proof. vm_compute. reflexivity. Qed.
  (** G7c-3 (done, capture mode): multi-binder lambda keys.  With the sort
      annotation [Sort.type1] on [nat -> Type0] (not the inferred sort) the
      key is recognised ([mvp_fields_okb]) and compiled, and refused by the
      key check [mvp_clamn_arg_mb] (first-version restriction: the telescope
      of the parameter type is checked at exactly its annotated sort). *)
  Example p2box_lam_shape_recognised : mvp_fields_okb p2box_env nm_source (mvp_target_name p2box_env nm_source) p2tree_lam_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example p2box_lam_copy_rejected : mvp_copy_okb p2box_env nm_source (mvp_target_name p2box_env nm_source) p2tree_lam_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example p2box_lam_copy_cap_rejected : mvp_copy_capb p2box_env nm_source (mvp_target_name p2box_env nm_source) p2tree_lam_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example p2box_lam_rejected : mvp_nested_okb p2box_env nm_source p2tree_lam_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example p2box_lam_rejected_cap : mvp_nested_cap_okb p2box_env nm_source p2tree_lam_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example p2box_lam_env_rejected : mvp_env_okb ((nm_source, InductiveDecl p2tree_lam_block) :: p2box_env) = false.
  Proof. vm_compute. reflexivity. Qed.
  Example pf2box_lam_shape_recognised : mvp_fields_okb pf2box_env nm_source (mvp_target_name pf2box_env nm_source) pf2tree_lam_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example pf2box_lam_copy_rejected : mvp_copy_okb pf2box_env nm_source (mvp_target_name pf2box_env nm_source) pf2tree_lam_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example pf2box_lam_copy_cap_rejected : mvp_copy_capb pf2box_env nm_source (mvp_target_name pf2box_env nm_source) pf2tree_lam_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example pf2box_lam_rejected : mvp_nested_okb pf2box_env nm_source pf2tree_lam_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example pf2box_lam_rejected_cap : mvp_nested_cap_okb pf2box_env nm_source pf2tree_lam_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example pf2box_lam_env_rejected : mvp_env_okb ((nm_source, InductiveDecl pf2tree_lam_block) :: pf2box_env) = false.
  Proof. vm_compute. reflexivity. Qed.
  Example p2box_container_env_ok : mvp_env_okb p2box_env = true.
  Proof. vm_compute. reflexivity. Qed.
  Example pf2box_container_env_ok : mvp_env_okb pf2box_env = true.
  Proof. vm_compute. reflexivity. Qed.
  (** The same with the inferred sort annotations: accepted in capture mode;
      the closed gate does not change.  The function field of [pf2fbox] is
      refused by [tau_nopib] on the compiled target, as for [pfbox]. *)
  Example p2fbox_lam_fields_ok : mvp_fields_okb p2fbox_env nm_source (mvp_target_name p2fbox_env nm_source) p2ftree_lam_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example p2fbox_lam_copy_rejected : mvp_copy_okb p2fbox_env nm_source (mvp_target_name p2fbox_env nm_source) p2ftree_lam_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example p2fbox_lam_copy_cap_ok : mvp_copy_capb p2fbox_env nm_source (mvp_target_name p2fbox_env nm_source) p2ftree_lam_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example p2fbox_lam_rejected : mvp_nested_okb p2fbox_env nm_source p2ftree_lam_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example p2fbox_lam_accepted_cap : mvp_nested_cap_okb p2fbox_env nm_source p2ftree_lam_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example p2fbox_lam_env_accepted : mvp_env_okb ((nm_source, InductiveDecl p2ftree_lam_block) :: p2fbox_env) = true.
  Proof. vm_compute. reflexivity. Qed.
  Example p2fbox_container_env_ok : mvp_env_okb p2fbox_env = true.
  Proof. vm_compute. reflexivity. Qed.
  Example pf2fbox_lam_copy_cap_ok : mvp_copy_capb pf2fbox_env nm_source (mvp_target_name pf2fbox_env nm_source) pf2ftree_lam_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example pf2fbox_lam_rejected : mvp_nested_okb pf2fbox_env nm_source pf2ftree_lam_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example pf2fbox_lam_rejected_cap : mvp_nested_cap_okb pf2fbox_env nm_source pf2ftree_lam_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example pf2fbox_lam_env_rejected : mvp_env_okb ((nm_source, InductiveDecl pf2ftree_lam_block) :: pf2fbox_env) = false.
  Proof. vm_compute. reflexivity. Qed.
  Example pf2fbox_container_env_ok : mvp_env_okb pf2fbox_env = true.
  Proof. vm_compute. reflexivity. Qed.
  (** A three-binder lambda key over a captured index (the [ctx_inst] shape). *)
  Example c3box_lam_fields_ok : mvp_fields_okb c3box_env nm_source (mvp_target_name c3box_env nm_source) c3tree_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example c3box_lam_copy_cap_ok : mvp_copy_capb c3box_env nm_source (mvp_target_name c3box_env nm_source) c3tree_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example c3box_lam_rejected : mvp_nested_okb c3box_env nm_source c3tree_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example c3box_lam_accepted_cap : mvp_nested_cap_okb c3box_env nm_source c3tree_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example c3box_lam_env_accepted : mvp_env_okb ((nm_source, InductiveDecl c3tree_block) :: c3box_env) = true.
  Proof. vm_compute. reflexivity. Qed.
  Example c3box_container_env_ok : mvp_env_okb c3box_env = true.
  Proof. vm_compute. reflexivity. Qed.
  (** Rejected: a dependent lambda telescope.  Since run 14 (K) it is a key
      shape (an opaque lambda key [mvp_opq_arg]: closed block-free domain, body
      closed under the binder), so [mvp_fields_okb] passes; the gates still
      refuse it. *)
  Example pdbox_lam_fields_rejected : mvp_fields_okb pdbox_env nm_source (mvp_target_name pdbox_env nm_source) pdtree_lam_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example pdbox_lam_rejected : mvp_nested_okb pdbox_env nm_source pdtree_lam_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example pdbox_lam_rejected_cap : mvp_nested_cap_okb pdbox_env nm_source pdtree_lam_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example pdbox_lam_env_rejected : mvp_env_okb ((nm_source, InductiveDecl pdtree_lam_block) :: pdbox_env) = false.
  Proof. vm_compute. reflexivity. Qed.
  Example pdbox_container_env_ok : mvp_env_okb pdbox_env = true.
  Proof. vm_compute. reflexivity. Qed.
  (** A two-argument β-redex container field at a direct key: reduced by the
      spine [mvp_beta]; accepted in capture mode (the arguments are earlier
      fixed fields), refused by the closed gate ([mvp_beta_single]); as a
      function field it is refused in both modes. *)
  Example mrbox_copy_rejected : mvp_copy_okb mrbox_env nm_source (mvp_target_name mrbox_env nm_source) mrtree_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example mrbox_copy_cap_ok : mvp_copy_capb mrbox_env nm_source (mvp_target_name mrbox_env nm_source) mrtree_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example mrbox_rejected : mvp_nested_okb mrbox_env nm_source mrtree_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example mrbox_accepted_cap : mvp_nested_cap_okb mrbox_env nm_source mrtree_block = true.
  Proof. vm_compute. reflexivity. Qed.
  Example mrbox_env_accepted : mvp_env_okb ((nm_source, InductiveDecl mrtree_block) :: mrbox_env) = true.
  Proof. vm_compute. reflexivity. Qed.
  Example mrbox_container_env_ok : mvp_env_okb mrbox_env = true.
  Proof. vm_compute. reflexivity. Qed.
  Example mrfbox_copy_rejected : mvp_copy_okb mrfbox_env nm_source (mvp_target_name mrfbox_env nm_source) mrftree_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example mrfbox_rejected : mvp_nested_okb mrfbox_env nm_source mrftree_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example mrfbox_rejected_cap : mvp_nested_cap_okb mrfbox_env nm_source mrftree_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example mrfbox_env_rejected : mvp_env_okb ((nm_source, InductiveDecl mrftree_block) :: mrfbox_env) = false.
  Proof. vm_compute. reflexivity. Qed.
  Example mrfbox_container_env_ok : mvp_env_okb mrfbox_env = true.
  Proof. vm_compute. reflexivity. Qed.
  (** G7e (E3): declared universe levels in a key telescope.  With domain
      [Type@{u}] the block was refused by the capture copy check before E3
      and is accepted now (the only verdict E3 changes); with domain [Type0]
      it was already accepted; with domain [Prop] it stays refused.  The
      closed gate refuses all three (lambda key at an earlier-field redex). *)
  Definition ue3_gates env md := (mvp_nested_okb env nm_source md, mvp_nested_cap_okb env nm_source md).
  Example ue3_level_accepted : ue3_verdicts ue3_gates (tSort ue3_s) ue3_s1 = (false, true, (false, true)).
  Proof. vm_compute. reflexivity. Qed.
  Example ue3_type0_unchanged : ue3_verdicts ue3_gates (tSort Sort.type0) Sort.type1 = (true, true, (false, true)).
  Proof. vm_compute. reflexivity. Qed.
  Example ue3_prop_rejected : ue3_verdicts ue3_gates (tSort sProp) Sort.type1 = (false, false, (false, false)).
  Proof. vm_compute. reflexivity. Qed.
  Example ue3_level_env_ok :
    mvp_env_okb ((nm_source, InductiveDecl (utree_in (tSort ue3_s) ue3_s1)) :: ubox_env (tSort ue3_s) ue3_s1) = true.
  Proof. vm_compute. reflexivity. Qed.
  Example ue3_prop_env_rejected :
    mvp_env_okb ((nm_source, InductiveDecl (utree_in (tSort sProp) Sort.type1)) :: ubox_env (tSort sProp) Sort.type1) = false.
  Proof. vm_compute. reflexivity. Qed.
  (** G7e (E4): the sort of a copy with captures.  With [s = t = Type2]
      the capture [A : Type0] (sort [Type1]) failed the capture sort test
      and the block was refused before E4; it is accepted now, the copy
      being compiled at [sup(Type2, Type1)] (the only verdict E4 changes).
      With [s = t = Type1] the block was accepted, and its compiled target
      is the one of the compiler before E4.  With [s = Type2], [t = Type3]
      the key is ill-typed and the block stays refused.  The closed gate
      refuses all three. *)
  Example e4_lifted_accepted :
    e4_verdicts ue3_gates e4_type2 e4_type2 [e4_type2; Sort.sup e4_type2 Sort.type1] = (false, true, (false, true), true).
  Proof. vm_compute. reflexivity. Qed.
  Example e4_equal_unchanged :
    e4_verdicts ue3_gates Sort.type1 Sort.type1 [Sort.type1; Sort.type1] = (true, true, (false, true), true).
  Proof. vm_compute. reflexivity. Qed.
  Example e4_illtyped_rejected :
    e4_verdicts ue3_gates e4_type2 e4_type3 [e4_type3; Sort.sup e4_type2 Sort.type1] = (false, false, (false, false), true).
  Proof. vm_compute. reflexivity. Qed.
  Example e4_lifted_env_ok :
    mvp_env_okb ((nm_source, InductiveDecl (stree_in e4_type2 e4_type2)) :: sbox_env e4_type2) = true.
  Proof. vm_compute. reflexivity. Qed.
  Example e4_illtyped_env_rejected :
    mvp_env_okb ((nm_source, InductiveDecl (stree_in e4_type2 e4_type3)) :: sbox_env e4_type2) = false.
  Proof. vm_compute. reflexivity. Qed.
  (** Blocks accepted before E4 keep their compiled target (instances of
      [mvp_compile_g7e1_unchanged]): the block above at [Type1], and the
      capture of a [nat] field of [kidx_pbox_cap_block]. *)
  Example e4_equal_target_unchanged :
    mvp_compile (sbox_env Sort.type1) nm_source (mvp_target_name (sbox_env Sort.type1) nm_source) (stree_in Sort.type1 Sort.type1)
    = mvp_compile_ref (sbox_env Sort.type1) nm_source (mvp_target_name (sbox_env Sort.type1) nm_source) (stree_in Sort.type1 Sort.type1).
  Proof. vm_compute. reflexivity. Qed.
  Example e4_pbox_cap_target_unchanged :
    mvp_compile pbox_env nm_source (mvp_target_name pbox_env nm_source) kidx_pbox_cap_block
    = mvp_compile_ref pbox_env nm_source (mvp_target_name pbox_env nm_source) kidx_pbox_cap_block.
  Proof. vm_compute. reflexivity. Qed.
  Example e4_pbox_cap_old_check : mvp_copy_g7e1_capb pbox_env nm_source (mvp_target_name pbox_env nm_source) kidx_pbox_cap_block = true.
  Proof. vm_compute. reflexivity. Qed.

  (** E2 stage 1: explicit lifts.  [up_verdicts env md] is (closed gate,
      capture gate without inputs, capture gate at [up_orc], environment
      gate [mvp_env_okb], extended environment gate [mvp_env_okb_x] at
      [up_orc]). *)
  Definition up_verdicts env md :=
    (mvp_nested_okb (orc := mvp_orc_none) env nm_source md,
     mvp_nested_cap_okb (orc := mvp_orc_none) env nm_source md,
     mvp_nested_cap_okb (orc := up_orc) env nm_source md,
     mvp_env_okb ((nm_source, InductiveDecl md) :: env),
     mvp_env_okb_x (orc := up_orc) ((nm_source, InductiveDecl md) :: env)).
  Example up_env_ok : mvp_env_okb up_env = true.
  Proof. vm_compute. reflexivity. Qed.
  (** The lift oracle of the tests: [Set <= Type1] and [Type1 <= Type1]
      hold, [Type1 <= Set] does not, and no lift leaves [SProp]. *)
  Example up_orc_pairs :
    (mvp_upb (mvp_orc := up_orc) Sort.type0 Sort.type1, mvp_upb (mvp_orc := up_orc) Sort.type1 Sort.type1,
     mvp_upb (mvp_orc := up_orc) Sort.type1 Sort.type0, mvp_upb (mvp_orc := up_orc) sSProp Sort.type1)
    = (true, true, false, false).
  Proof. vm_compute. reflexivity. Qed.
  (** Control shapes without lift: accepted by every gate. *)
  Example up_tree_ctrl : up_verdicts up_env (up_tree_block up_set up_set) = (true, true, true, true, true).
  Proof. vm_compute. reflexivity. Qed.
  Example up_idx_ctrl : up_verdicts up_env (up_idx_block up_set up_set) = (true, true, true, true, true).
  Proof. vm_compute. reflexivity. Qed.
  (** Accepted since E2 stage 1, at the inputs [up_orc] only: a lifted
      result index, [leaf : T (tUp Set Type1 nat)] (the inference of
      [mvp_indexed_capb] reads the lift; rule [type_Up]). *)
  Example up_idx_accepted :
    (up_verdicts up_env (up_idx_block up_nat up_nat), up_verdicts up_env (up_idx_block up_set up_nat))
    = ((false, false, true, false, true), (false, false, true, false, true)).
  Proof. vm_compute. reflexivity. Qed.
  (** Rejected: a lift whose inequality is false ([tUp Type1 Set Set]), a
      lift at the wrong source sort ([tUp Type1 Type2 nat], [nat : Set]),
      and a valid lift whose target is not the expected sort
      ([tUp Set Type2 nat] where [Type1] is expected: comparing types
      modulo lifts is stage 2). *)
  Example up_idx_rejected :
    (up_verdicts up_env (up_idx_block up_set (tUp Sort.type1 Sort.type0 up_set)),
     up_verdicts up_env (up_idx_block up_set (tUp Sort.type1 e4_type2 nmc_nat)),
     up_verdicts up_env (up_idx_block up_set (tUp Sort.type0 e4_type2 nmc_nat)))
    = ((false, false, false, false, false), (false, false, false, false, false), (false, false, false, false, false)).
  Proof. vm_compute. reflexivity. Qed.
  (** The decidable instance [mvp_env_okb_u]: the lift oracle is the
      universe checker on the constraints of the environment, run on the
      candidate pairs.  Accepted with the pair of the lift among the
      candidates; rejected without candidates (this is the gate before E2),
      and rejected for a false inequality even when it is proposed as a
      candidate (the checker drops it). *)
  Definition up_pairs : list (Sort.t × Sort.t) := [(Sort.type1, Sort.type0); (Sort.type0, Sort.type1)].
  Example up_idx_u_gate :
    (mvp_env_okb_u (up_genv ((nm_source, InductiveDecl (up_idx_block up_nat up_nat)) :: up_env)) up_pairs [],
     mvp_env_okb_u (up_genv ((nm_source, InductiveDecl (up_idx_block up_nat up_nat)) :: up_env)) [] [],
     mvp_env_okb_u (up_genv ((nm_source, InductiveDecl (up_idx_block up_nat (tUp Sort.type1 Sort.type0 up_set))) :: up_env)) up_pairs [])
    = (true, false, false).
  Proof. vm_compute. reflexivity. Qed.
  (** A lift inside a block-free field, [c : up_pair (tUp Set Type1 nat) (tUp ..)]:
      accepted by every gate, before E2 as well.  The gates do not type
      block-free fields (the field is copied unchanged into the compiled
      target; its typing comes from the well-formedness hypothesis of the
      theorems), so an ill-typed lift there ([tUp Type1 Set Set]) is not
      refused by the gate either. *)
  Example up_field_accepted :
    (up_verdicts up_env (up_tree_block up_nat up_set),
     up_verdicts up_env (up_tree_block (tUp Sort.type1 Sort.type0 up_set) up_set))
    = ((true, true, true, true, true), (true, true, true, true, true)).
  Proof. vm_compute. reflexivity. Qed.

  (** E2 stage 1 (E5 option T1): the oracle of the gate reads the table of
      the external inputs.  With a generator that is given no declaration
      (so that it finds no trace), the pair is accepted exactly when the
      table holds a correct trace; the last component is the generator on
      the real declarations, without table.  No fixture is known on which
      the table accepts more than the generator at the level of the gate:
      the table is the entry point for traces produced outside. *)
  Definition up_tbl_orc (tr : NestedMvpInfer.mvp_ctrace) : NestedMvpInfer.mvp_orc :=
    {| NestedMvpInfer.mvp_upb := fun _ _ => false;
       NestedMvpInfer.mvp_tbl := [(cva_natalias, (nmc_nat, tr))];
       NestedMvpInfer.mvp_extb := false; NestedMvpInfer.mvp_fasb := false |}.
  Example up_table :
    (NestedMvpConv.mvp_cv_ext (lookup_global cva_env) NestedMvpInfer.mvp_poly_inst
       (orc := up_tbl_orc [NestedMvpInfer.cs_delta_l]) [] [] Sort.type0 cva_natalias nmc_nat,
     NestedMvpConv.mvp_cv_ext (lookup_global cva_env) NestedMvpInfer.mvp_poly_inst
       (orc := up_tbl_orc []) [] [] Sort.type0 cva_natalias nmc_nat,
     NestedMvpConv.mvp_cv_ext (lookup_global cva_env) NestedMvpInfer.mvp_poly_inst
       (orc := NestedMvpInfer.mvp_orc_none) [] [] Sort.type0 cva_natalias nmc_nat,
     NestedMvpConv.mvp_cv_ext (lookup_global cva_env) NestedMvpInfer.mvp_poly_inst
       (orc := NestedMvpInfer.mvp_orc_none) cva_env [] Sort.type0 cva_natalias nmc_nat)
    = (true, false, false, true).
  Proof. vm_compute. reflexivity. Qed.
  (** E2 stage 1b: a closed key argument with a lift,
      [p : up_pair (tUp Set Type1 nat) Tree].  Accepted at the inputs
      [up_orc] only ([mvp_up_arg_okb], the closed inference with the lift
      case); before stage 1b the copy check refused it at every input. *)
  Example up_key_accepted :
    (up_verdicts up_env (up_tree_block up_set up_nat), up_verdicts up_env (up_tree_block up_nat up_nat))
    = ((false, false, true, false, true), (false, false, true, false, true)).
  Proof. vm_compute. reflexivity. Qed.

  (** Rejected at every input: a key argument whose lift has a false
      inequality ([tUp Type1 Set Set]), a wrong source sort
      ([tUp Type1 Type2 nat]), or the wrong target sort for the parameter
      ([tUp Set Type2 nat] where [Type1] is expected). *)
  Example up_key_rejected :
    (up_verdicts up_env (up_tree_block up_set (tUp Sort.type1 Sort.type0 up_set)),
     up_verdicts up_env (up_tree_block up_set (tUp Sort.type1 e4_type2 nmc_nat)),
     up_verdicts up_env (up_tree_block up_set (tUp Sort.type0 e4_type2 nmc_nat)))
    = ((false, false, false, false, false), (false, false, false, false, false),
       (false, false, false, false, false)).
  Proof. vm_compute. reflexivity. Qed.

  (** The same through the decidable top-level gate: accepted with the
      candidate pairs, rejected without them. *)
  Example up_key_u_gate :
    (mvp_env_okb_u (up_genv ((nm_source, InductiveDecl (up_tree_block up_set up_nat)) :: up_env)) up_pairs [],
     mvp_env_okb_u (up_genv ((nm_source, InductiveDecl (up_tree_block up_set up_nat)) :: up_env)) [] [])
    = (true, false).
  Proof. vm_compute. reflexivity. Qed.

  (** E2 stage 2: types equal up to outer lifts ([mvp_cv_lift], third
      oracle of [mvp_cv_ext]).  [up_raise_block ity i] is
      [T : ity -> Type0 := leaf : T i | node (u : list U) : T i];
      [up_lower_block fty s] is
      [T : nat -> s := leaf : T 0 | node (n : fty) (u : list U) : T n]. *)
  Definition up_lidx_block (ity : term) (isort tsort : Sort.t) (i : term) (node : nested_constructor_view) :=
    nested_declaration_block nm_source Monomorphic_ctx []
      [{| nbv_name := "T"; nbv_captures := [];
          nbv_indices := [{| nb_name := nm_name; nb_sort := isort; nb_type := ity |}];
          nbv_sort := tsort;
          nbv_elimination := IntoAny; nbv_relevance := Relevant;
          nbv_constructors := [("leaf", ncv_result [i]); ("node", node)] |}; idx_u_view] [].
  Definition up_lidx_node (fty : term) (fsort tsort : Sort.t) :=
    ncv_argument nm_name fsort tsort (nfv_constant fty) (ncv_argument nm_name Sort.type0 tsort idx_list_u (ncv_result [tRel 1])).
  Definition up_raise_block (ity : term) (i : term) :=
    up_lidx_block ity Sort.type1 Sort.type0 i (idx_arg idx_list_u (ncv_result [i])).
  Definition up_lower_block (fty : term) (tsort : Sort.t) :=
    up_lidx_block nmc_nat Sort.type0 tsort idx_zero (up_lidx_node fty Sort.type1 tsort).

  Example up_lift_ctrl :
    (up_verdicts up_env (up_raise_block nmc_nat idx_zero), up_verdicts up_env (up_lower_block nmc_nat Sort.type1))
    = ((true, true, true, true, true), (true, true, true, true, true)).
  Proof. vm_compute. reflexivity. Qed.

  (** Accepted since stage 2, at the inputs [up_orc] only.  Raise: the
      index type is [tUp Set Type1 nat] (also under a second lift) and the
      index argument [0 : nat].  Lower: the field is
      [n : tUp Set Type1 nat] and the index, of type [nat], is [n]. *)
  Example up_raise_accepted :
    (up_verdicts up_env (up_raise_block up_nat idx_zero),
     up_verdicts up_env (up_raise_block (tUp Sort.type1 Sort.type1 up_nat) idx_zero))
    = ((false, false, true, false, true), (false, false, true, false, true)).
  Proof. vm_compute. reflexivity. Qed.
  Example up_lower_accepted :
    up_verdicts up_env (up_lower_block up_nat Sort.type1) = (false, false, true, false, true).
  Proof. vm_compute. reflexivity. Qed.

  (** Rejected at every input: the types differ under the lifts
      ([Set : Type1] where [tUp Set Type1 nat] is expected); a layer of the
      expected type is refused by the oracle ([tUp Type1 Set nat]); the
      inferred type has a layer the inference does not type
      ([n : tUp Type1 Type2 nat], wrong source sort) or the oracle refuses
      ([n : tUp Type1 Set nat]). *)
  Example up_lift_rejected :
    (up_verdicts up_env (up_raise_block up_nat up_set),
     up_verdicts up_env (up_raise_block (tUp Sort.type1 Sort.type0 nmc_nat) idx_zero),
     up_verdicts up_env (up_lower_block (tUp Sort.type1 e4_type2 nmc_nat) Sort.type1),
     up_verdicts up_env (up_lower_block (tUp Sort.type1 Sort.type0 nmc_nat) Sort.type1))
    = ((false, false, false, false, false), (false, false, false, false, false),
       (false, false, false, false, false), (false, false, false, false, false)).
  Proof. vm_compute. reflexivity. Qed.

  (** The oracle itself: at the inputs that refuse every lift it accepts
      nothing ([mvp_cv_lift_none]); lifts under a binder are not crossed. *)
  Example up_cv_lift :
    (NestedMvpConv.mvp_cv_lift (lookup_global up_env) NestedMvpInfer.mvp_poly_inst (orc := up_orc) [] Sort.type1 nmc_nat up_nat,
     NestedMvpConv.mvp_cv_lift (lookup_global up_env) NestedMvpInfer.mvp_poly_inst (orc := up_orc) [] Sort.type0 up_nat nmc_nat,
     NestedMvpConv.mvp_cv_lift (lookup_global up_env) NestedMvpInfer.mvp_poly_inst (orc := mvp_orc_none) [] Sort.type1 nmc_nat up_nat,
     NestedMvpConv.mvp_cv_lift (lookup_global up_env) NestedMvpInfer.mvp_poly_inst (orc := up_orc) [] e4_type2
       (tProd nm_name Sort.type0 Sort.type1 nmc_nat up_nat) (tProd nm_name Sort.type0 Sort.type0 nmc_nat nmc_nat))
    = (true, true, false, false).
  Proof. vm_compute. reflexivity. Qed.


  (** E2 stage 3 (K1): a lambda key whose body is a member of the block
      under lifts.  The key of [k1_block c s key] is the family
      [fun _ : nat => tUp Set Type1 U]; the copy of the container is taken
      at the bare occurrence [U], and its field is typed at the source sort
      [Set] of the lift.  Accepted at the inputs [up_orc] only: one binder,
      two binders, and two consecutive lifts ([Set <= Type1 <= Type2]). *)
  Definition k1e := k1_env Sort.type1.
  Definition k1_single := k1_block k1box_name Sort.type1 (k1_lam Sort.type1 (k1_up k1_u)).
  Example k1_env_ok :
    (mvp_env_okb (k1_env Sort.type0), mvp_env_okb k1e, mvp_env_okb (k1_env e4_type2)) = (true, true, true).
  Proof. vm_compute. reflexivity. Qed.
  Example k1_lift_key_accepted :
    (up_verdicts k1e k1_single,
     up_verdicts k1e (k1_block k1box2_name Sort.type1 (k1_lam2 Sort.type1 (k1_up k1_u))),
     up_verdicts (k1_env e4_type2)
       (k1_block k1box_name e4_type2 (k1_lam e4_type2 (tUp Sort.type1 e4_type2 (k1_up k1_u)))))
    = ((false, false, true, false, true), (false, false, true, false, true), (false, false, true, false, true)).
  Proof. vm_compute. reflexivity. Qed.

  (** The copy of the container: sort [Type1], and its field [p] is the
      bare member of the target, at the sort [Set]. *)
  Example k1_lift_key_copy :
    map (fun b => (b.(ind_name), b.(ind_sort) == Sort.type1,
           map (fun c => map (fun d => (d.(decl_type) == tInd (mkInd (mvp_target_name k1e nm_source) 1) [] [],
                                        d.(decl_sort) == Sort.type0)) c.(cstr_args)) b.(ind_ctors)))
      (skipn 2 (mvp_compile k1e nm_source (mvp_target_name k1e nm_source) k1_single).(ind_bodies))
    = [("k1box", true, [[(true, true); (false, true)]])].
  Proof. vm_compute. reflexivity. Qed.

  (** Rejected at every input: a lift at the wrong source sort
      ([tUp Type1 Type1 U] where [U : Set]), a lift to another sort than the
      one of the family ([tUp Set Type2 U] where [Type1] is expected), a
      lifted body that is not a member of the block ([tUp Set Type1 (list U)]),
      and a lifted key body used under a product in the container
      ([k1pfbox], whose field is [forall n, P n]). *)
  Example k1_lift_key_rejected :
    (up_verdicts k1e (k1_block k1box_name Sort.type1 (k1_lam Sort.type1 (tUp Sort.type1 Sort.type1 k1_u))),
     up_verdicts k1e (k1_block k1box_name Sort.type1 (k1_lam Sort.type1 (tUp Sort.type0 e4_type2 k1_u))),
     up_verdicts k1e (k1_block k1box_name Sort.type1 (k1_lam Sort.type1 (k1_up (k1_list k1_u)))),
     up_verdicts k1e (k1_block k1pfbox_name Sort.type1 (k1_lam Sort.type1 (k1_up k1_u))))
    = ((false, false, false, false, false), (false, false, false, false, false),
       (false, false, false, false, false), (false, false, false, false, false)).
  Proof. vm_compute. reflexivity. Qed.

  (** A lift refused by the oracle: [tUp Type1 Set Tree] for [Tree : Type1]
      in a family at [Set].  Rejected at [up_orc]; the capture gate would
      accept the block at inputs answering [true] to every query, so the
      rejection is the oracle's. *)
  Definition k1_bad :=
    k1_block_f k1box_name Sort.type1 Sort.type0 (k1_lam Sort.type0 (tUp Sort.type1 Sort.type0 nrs_tree)).
  Example k1_lift_key_oracle_refuses :
    (up_verdicts (k1_env Sort.type0) k1_bad,
     mvp_nested_cap_okb (orc := k1_lying_orc) (k1_env Sort.type0) nm_source k1_bad)
    = ((false, false, false, false, false), true).
  Proof. vm_compute. reflexivity. Qed.

  (** The sorts of a key lift are universe-closed and declared: the check
      [mvp_ue_sortb] fails without a level set, on a universe variable, and
      holds on the sorts over a declared level. *)
  Example k1_lift_sorts_pin :
    (mvp_ue_sortb None Sort.type0,
     mvp_ue_sortb (Some (LevelSet.singleton Level.lzero)) (sType (Universe.of_level (Level.lvar 0))),
     mvp_ue_sortb (Some (LevelSet.singleton Level.lzero)) Sort.type0,
     mvp_ue_sortb (Some (LevelSet.singleton Level.lzero)) Sort.type1)
    = (false, false, true, true).
  Proof. vm_compute. reflexivity. Qed.

  (** Invariance (instances of [mvp_k1_invariance]): the block above was
      refused by the previous field check; blocks accepted before stage 3
      pass the previous field check and the validity of the previous
      copies, and keep their compiled target. *)
  Example k1_new_block_previously_refused :
    (mvp_fields_okb_s2 k1e nm_source (mvp_target_name k1e nm_source) k1_single,
     mvp_fields_okb k1e nm_source (mvp_target_name k1e nm_source) k1_single) = (false, true).
  Proof. vm_compute. reflexivity. Qed.
  Example k1_previous_targets_unchanged :
    (mvp_fields_okb_s2 p2fbox_env nm_source (mvp_target_name p2fbox_env nm_source) p2ftree_lam_block,
     mvp_copies_validb_s2 p2fbox_env nm_source (mvp_target_name p2fbox_env nm_source) p2ftree_lam_block,
     mvp_compile p2fbox_env nm_source (mvp_target_name p2fbox_env nm_source) p2ftree_lam_block
     == mvp_compile_s2 p2fbox_env nm_source (mvp_target_name p2fbox_env nm_source) p2ftree_lam_block,
     mvp_fields_okb_s2 pbox_env nm_source (mvp_target_name pbox_env nm_source) kidx_pbox_cap_block,
     mvp_copies_validb_s2 pbox_env nm_source (mvp_target_name pbox_env nm_source) kidx_pbox_cap_block,
     mvp_compile pbox_env nm_source (mvp_target_name pbox_env nm_source) kidx_pbox_cap_block
     == mvp_compile_s2 pbox_env nm_source (mvp_target_name pbox_env nm_source) kidx_pbox_cap_block)
    = (true, true, true, true, true, true).
  Proof. vm_compute. reflexivity. Qed.

  (** Option (d) of the real-block plan, step a: a function at a result
      index ([tLambda] case of [mvp_infer_cv]) and the comparison that
      ignores binder names ([mvp_cv_alpha], fourth oracle of [mvp_cv_ext]).
      Both are guarded by the mode flag [mvp_extb], off at [mvp_orc_none]
      and at [mvp_orc_base _], on at [mvp_orc_check _ _] ([up_orc]).
      [lam_idx_block i] is
      [T : (nat -> nat) -> Type0 := leaf : T idx_fn | node (u : list U) : T i].
      Verdicts: (closed gate, capture gate at [mvp_orc_none], capture gate
      at the inputs of [up_orc] with the flag off, capture gate at [up_orc],
      [mvp_env_okb], [mvp_env_okb_x] at [up_orc]). *)
  Definition lam_verdicts env md :=
    (mvp_nested_okb (orc := mvp_orc_none) env nm_source md,
     mvp_nested_cap_okb (orc := mvp_orc_none) env nm_source md,
     mvp_nested_cap_okb (orc := mvp_orc_base up_orc) env nm_source md,
     mvp_nested_cap_okb (orc := up_orc) env nm_source md,
     mvp_env_okb ((nm_source, InductiveDecl md) :: env),
     mvp_env_okb_x (orc := up_orc) ((nm_source, InductiveDecl md) :: env)).
  Definition lam_arrow := tProd nm_name Sort.type0 Sort.type0 nmc_nat nmc_nat.
  Definition lam_x := mkBindAnn (nNamed "x") Relevant.
  Definition lam_irr := mkBindAnn nAnon Irrelevant.
  Definition lam_idx_block (i : term) :=
    nested_declaration_block nm_source Monomorphic_ctx []
      [{| nbv_name := "T"; nbv_captures := [];
          nbv_indices := [{| nb_name := nm_name; nb_sort := Sort.sort_of_product Sort.type0 Sort.type0;
                             nb_type := lam_arrow |}];
          nbv_sort := Sort.type0;
          nbv_elimination := IntoAny; nbv_relevance := Relevant;
          nbv_constructors := [("leaf", ncv_result [tConst idx_fn_name []]);
             ("node", idx_arg idx_list_u (ncv_result [i]))] |}; idx_u_view] [].
  Definition lam_tm (na : aname) (body : term) := tLambda na Sort.type0 Sort.type0 nmc_nat nmc_nat body.
  (** Unchanged: the same block with a constant at the index. *)
  Example lam_ctrl_unchanged :
    lam_verdicts idx_fn_env (lam_idx_block (tConst idx_fn_name [])) = (true, true, true, true, true, true).
  Proof. vm_compute. reflexivity. Qed.
  (** Accepted with the flag on only: [fun _ : nat => 0-th variable] with
      the binder of the declared index type (the lambda case alone), the
      same with a named binder [x] (the inferred product differs from the
      declared one in the binder name: [mvp_cv_alpha]), and
      [fun x : nat => S x]. *)
  Example lam_accepted :
    (lam_verdicts idx_fn_env (lam_idx_block (lam_tm nm_name (tRel 0))),
     lam_verdicts idx_fn_env (lam_idx_block (lam_tm lam_x (tRel 0))),
     lam_verdicts idx_fn_env (lam_idx_block (lam_tm lam_x (idx_succ (tRel 0)))))
    = ((false, false, false, true, false, true), (false, false, false, true, false, true),
       (false, false, false, true, false, true)).
  Proof. vm_compute. reflexivity. Qed.
  (** Rejected at every input: a body of another type
      ([fun x : nat => idx_fn]), a binder whose relevance is not the one of
      its sort, a wrong codomain sort annotation, and a function of another
      type ([fun x : Type0 => 0]). *)
  Example lam_rejected :
    (lam_verdicts idx_fn_env (lam_idx_block (lam_tm lam_x (tConst idx_fn_name []))),
     lam_verdicts idx_fn_env (lam_idx_block (lam_tm lam_irr (tRel 0))),
     lam_verdicts idx_fn_env (lam_idx_block (tLambda lam_x Sort.type0 Sort.type1 nmc_nat nmc_nat (tRel 0))),
     lam_verdicts idx_fn_env (lam_idx_block (tLambda lam_x Sort.type1 Sort.type0 (tSort Sort.type0) nmc_nat idx_zero)))
    = ((false, false, false, false, false, false), (false, false, false, false, false, false),
       (false, false, false, false, false, false), (false, false, false, false, false, false)).
  Proof. vm_compute. reflexivity. Qed.
  (** The oracle alone, [nat -> nat] with a named binder against the
      anonymous one: accepted with the flag on, refused with the flag off;
      refused for binders of different relevance and for another codomain;
      accepted under a binder ([nat -> nat -> nat]). *)
  Definition lam_cv (o : mvp_orc) (T B : term) :=
    NestedMvpConv.mvp_cv_ext (lookup_global idx_fn_env) NestedMvpInfer.mvp_poly_inst (orc := o)
      idx_fn_env [] (Sort.sort_of_product Sort.type0 Sort.type0) T B.
  Definition lam_prod na B := tProd na Sort.type0 Sort.type0 nmc_nat B.
  Example lam_alpha_oracle :
    (lam_cv up_orc (lam_prod lam_x nmc_nat) (lam_prod nm_name nmc_nat),
     lam_cv (mvp_orc_base up_orc) (lam_prod lam_x nmc_nat) (lam_prod nm_name nmc_nat),
     lam_cv up_orc (lam_prod lam_irr nmc_nat) (lam_prod nm_name nmc_nat),
     lam_cv up_orc (lam_prod lam_x nmc_nat) (lam_prod nm_name (tInd (mkInd nmc_list_name 0) [] [nmc_nat])),
     lam_cv up_orc (lam_prod lam_x (lam_prod lam_x nmc_nat)) (lam_prod nm_name (lam_prod nm_name nmc_nat)))
    = (true, false, false, false, true).
  Proof. vm_compute. reflexivity. Qed.
  (** Previous targets: [mvp_compile] has no external-input argument (it
      does not typecheck with one), so the compiled target of a block does
      not depend on the flag and no target changed with this step. *)

  (** *** Gate gap (d1b): one β step at the head of the expected type

      [mvp_cv_beta]: the expected type is a β-redex [(fun x => body) a] and
      the inferred type is its reduct.  Here the type of the index of [T]
      is the redex [(fun _ : nat => nat) 0]; the indices [0] and [1] of the
      constructors infer [nat].  Verdicts as in [lam_verdicts]. *)
  Definition beta_redex (na : aname) (body a : term) :=
    tApp nm_name Sort.type0 Sort.type1 nmc_nat (tSort Sort.type0)
      (tLambda na Sort.type0 Sort.type1 nmc_nat (tSort Sort.type0) body) a.
  Definition beta_idx_block (ity : term) (i : term) :=
    nested_declaration_block nm_source Monomorphic_ctx []
      [{| nbv_name := "T"; nbv_captures := [];
          nbv_indices := [{| nb_name := nm_name; nb_sort := Sort.type0; nb_type := ity |}];
          nbv_sort := Sort.type0;
          nbv_elimination := IntoAny; nbv_relevance := Relevant;
          nbv_constructors := [("leaf", ncv_result [idx_zero]);
             ("node", idx_arg idx_list_u (ncv_result [i]))] |}; idx_u_view] [].
  (** Unchanged: the same block with the reduct as index type. *)
  Example beta_ctrl_unchanged :
    lam_verdicts idx_fn_env (beta_idx_block nmc_nat (idx_succ idx_zero)) = (true, true, true, true, true, true).
  Proof. vm_compute. reflexivity. Qed.
  (** Accepted with the flag on only; the binder name of the lambda need
      not be the one of the application node. *)
  Example beta_accepted :
    (lam_verdicts idx_fn_env (beta_idx_block (beta_redex lam_x nmc_nat idx_zero) (idx_succ idx_zero)),
     lam_verdicts idx_fn_env (beta_idx_block (beta_redex nm_name nmc_nat idx_zero) (idx_succ idx_zero)))
    = ((false, false, false, true, false, true), (false, false, false, true, false, true)).
  Proof. vm_compute. reflexivity. Qed.
  (** Refused neighbour: an index that is not of the reduct type. *)
  Example beta_rejected :
    lam_verdicts idx_fn_env (beta_idx_block (beta_redex lam_x nmc_nat idx_zero) (tConst idx_fn_name []))
    = (false, false, false, false, false, false).
  Proof. vm_compute. reflexivity. Qed.
  (** The oracle alone: accepted; flag off; inferred type not the reduct;
      body not typed at the codomain annotation; another comparison sort. *)
  Definition beta_cv (o : mvp_orc) (s : Sort.t) (T B : term) :=
    NestedMvpConv.mvp_cv_ext (lookup_global idx_fn_env) NestedMvpInfer.mvp_poly_inst (orc := o) idx_fn_env [] s T B.
  Example beta_oracle :
    (beta_cv up_orc Sort.type0 nmc_nat (beta_redex lam_x nmc_nat idx_zero),
     beta_cv (mvp_orc_base up_orc) Sort.type0 nmc_nat (beta_redex lam_x nmc_nat idx_zero),
     beta_cv up_orc Sort.type0 (tInd (mkInd nmc_list_name 0) [] [nmc_nat]) (beta_redex lam_x nmc_nat idx_zero),
     beta_cv up_orc Sort.type0 idx_zero (beta_redex lam_x idx_zero idx_zero),
     beta_cv up_orc Sort.type1 nmc_nat (beta_redex lam_x nmc_nat idx_zero))
    = (true, false, false, false, false).
  Proof. vm_compute. reflexivity. Qed.
  (** Gate gap (d2): a block parameter variable as key argument.  The
      container [nbox (n : nat) (A : Type0) := mk : A -> nbox n A] has a
      value parameter; the block [Tree (n : nat) := leaf | node (h : nbox n
      (Tree n))] passes its own parameter there.  [mvp_par_arg_okb] accepts
      it (the variable is a block parameter whose declared type is,
      syntactically, the closed type of the container parameter), under the
      mode flag only: the six verdicts are those of [lam_verdicts]. *)
  Definition nbox_name : kername := (MPfile [], "nbox").
  Definition nbox_view :=
   {| nbv_name := "nbox"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
      nbv_elimination := IntoAny; nbv_relevance := Relevant;
      nbv_constructors := [("mk", ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant (tRel 0))
          (ncv_result [tRel 2; tRel 1]))] |}.
  Definition nbox_block :=
    nested_declaration_block nbox_name Monomorphic_ctx [ctxbox_n; nmd_parameter] [nbox_view] [].
  Definition nbox_env := (nbox_name, InductiveDecl nbox_block) :: nmc_mix_env.
  Definition par_tree (ps : list term) := tInd (mkInd nm_source 0) [] ps.
  Definition par_block (pars : list nested_binder) (leafres key res : list term) :=
    nested_declaration_block nm_source Monomorphic_ctx pars
     [{| nbv_name := "Tree"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
         nbv_elimination := IntoAny; nbv_relevance := Relevant;
         nbv_constructors := [("leaf", ncv_result leafres);
           ("node", ncv_argument nm_name Sort.type0 Sort.type0
              (nfv_constant (tInd (mkInd nbox_name 0) [] key)) (ncv_result res))] |}] [].
  (** [Tree (n : nat) := leaf | node (h : nbox n (Tree n))] *)
  Definition par_var_block := par_block [ctxbox_n] [tRel 0] [tRel 0; par_tree [tRel 0]] [tRel 1].
  (** [Tree (n : nat) := leaf | node (h : nbox 0 (Tree n))]: a closed key
      argument, accepted before this step. *)
  Definition par_closed_block := par_block [ctxbox_n] [tRel 0] [idx_zero; par_tree [tRel 0]] [tRel 1].
  (** [Tree (A : Type0) := leaf | node (h : nbox A (Tree A))]: the parameter
      has another type than the container parameter. *)
  Definition par_bad_block := par_block [nmd_parameter] [tRel 0] [tRel 0; par_tree [tRel 0]] [tRel 1].
  (** [Tree (n m : nat) := leaf | node (h : nbox #j (Tree n m))] *)
  Definition par_two_block (j : nat) :=
    par_block [ctxbox_n; ctxbox_n] [tRel 1; tRel 0] [tRel j; par_tree [tRel 1; tRel 0]] [tRel 2; tRel 1].
  (** A variable beyond the block parameters. *)
  Definition par_oob_block := par_block [ctxbox_n] [tRel 0] [tRel 1; par_tree [tRel 0]] [tRel 1].

  Example par_env_ok : mvp_env_okb nbox_env = true.
  Proof. vm_compute. reflexivity. Qed.
  Example par_ctrl_unchanged :
    lam_verdicts nbox_env par_closed_block = (true, true, true, true, true, true).
  Proof. vm_compute. reflexivity. Qed.
  (** Run 19: the run 18 parameter-open hole arm ([mvp_hole_arg_p_mb],
      under [params ,,, caps ,, hole], checked with the monomorphic
      oracle) is reached only at [mvp_hx_on]: the plain and frozen gates
      keep their pre-run-18 verdicts (run 18 had widened them to
      [(false, true, true, true, true, true)] each). *)
  Example par_accepted :
    (lam_verdicts nbox_env par_var_block,
     lam_verdicts nbox_env (par_two_block 1),
     lam_verdicts nbox_env (par_two_block 0))
    = ((false, false, false, true, false, true),
       (false, false, false, true, false, true),
       (false, false, false, true, false, true)).
  Proof. vm_compute. reflexivity. Qed.
  (** The arm at [mvp_hx_on]: the capture gate without the universe
      oracle, with the flag-off inputs, and the extended / normalizing
      gates at [mvp_orc_none] (their fifth / new capture alternative),
      against the frozen forms [mvp_env_okb_x_r18], [mvp_env_okb_n_r18]. *)
  Definition hx_verdicts env md :=
    (mvp_nested_cap_okb (orc := mvp_orc_none) (hxf := mvp_hx_on) env nm_source md,
     mvp_nested_cap_okb (orc := mvp_orc_base up_orc) (hxf := mvp_hx_on) env nm_source md,
     mvp_env_okb_x (orc := mvp_orc_none) ((nm_source, InductiveDecl md) :: env),
     mvp_env_okb_n (orc := mvp_orc_none) [] ((nm_source, InductiveDecl md) :: env),
     mvp_env_okb_x_r18 (orc := mvp_orc_none) ((nm_source, InductiveDecl md) :: env),
     mvp_env_okb_n_r18 (orc := mvp_orc_none) [] ((nm_source, InductiveDecl md) :: env)).
  Example par_accepted_hx :
    (hx_verdicts nbox_env par_var_block,
     hx_verdicts nbox_env (par_two_block 1),
     hx_verdicts nbox_env (par_two_block 0))
    = ((true, true, true, true, false, false),
       (true, true, true, true, false, false),
       (true, true, true, true, false, false)).
  Proof. vm_compute. reflexivity. Qed.
  Example par_rejected_hx :
    (hx_verdicts nbox_env par_bad_block, hx_verdicts nbox_env par_oob_block)
    = ((false, false, false, false, false, false), (false, false, false, false, false, false)).
  Proof. vm_compute. reflexivity. Qed.
  Example par_rejected :
    (lam_verdicts nbox_env par_bad_block, lam_verdicts nbox_env par_oob_block)
    = ((false, false, false, false, false, false), (false, false, false, false, false, false)).
  Proof. vm_compute. reflexivity. Qed.
  (** The key-argument check alone, at the three inputs (no inputs, the
      inputs of [up_orc] with the flag off, [up_orc]). *)
  Definition par_args (o : mvp_orc) (md : mutual_inductive_body) :=
    let tg := mvp_target_name nbox_env nm_source in
    map (fun k => match mvp_container nbox_env k with
      | Some cmd =>
        mvp_args_capb (orc := o) (Some (NestedMvpInfer.mvp_levels md cmd)) nbox_env tg md nm_source
          (mvp_key_caps nbox_env nm_source tg md k) k cmd
      | None => false end) (mvp_keys nbox_env nm_source tg md).
  Definition par_args_hx (o : mvp_orc) (md : mutual_inductive_body) :=
    let tg := mvp_target_name nbox_env nm_source in
    map (fun k => match mvp_container nbox_env k with
      | Some cmd =>
        mvp_args_capb (orc := o) (hxf := mvp_hx_on) (Some (NestedMvpInfer.mvp_levels md cmd)) nbox_env tg md nm_source
          (mvp_key_caps nbox_env nm_source tg md k) k cmd
      | None => false end) (mvp_keys nbox_env nm_source tg md).
  Example par_args_flag :
    (par_args mvp_orc_none par_var_block, par_args (mvp_orc_base up_orc) par_var_block,
     par_args up_orc par_var_block, par_args mvp_orc_none par_closed_block)
    = ([false], [false], [true], [true]).
  (* Run 19: restored (run 18 had [[true]] everywhere); at [mvp_hx_on] the
     parameter-open hole arm accepts the key without the universe oracle. *)
  Proof. vm_compute. reflexivity. Qed.
  Example par_args_flag_hx :
    (par_args_hx mvp_orc_none par_var_block, par_args_hx (mvp_orc_base up_orc) par_var_block)
    = ([true], [true]).
  Proof. vm_compute. reflexivity. Qed.

  (** Gate gaps after E2, step 1c (index side of the β keys).  The
      container [pallc ix] is [pall] with the index binder [ix]; the block
      [ptree_idx_in pallc_name] nests it with a β-redex field, so the index
      side of the key ([mvp_beta_idx_okb]) is exercised.  With the index
      binder [cva_natalias] (a constant unfolding to [nat]) the lead of the
      specialised constructors agrees with the copy only up to δ: the
      syntactic check [mvp_blead_okb] refuses it, the trace-checked
      [mvp_blead_cvb] (flag on) accepts it. *)
  Definition pallc_name : kername := (MPfile [], "pallc").
  Definition idxc_alias_binder :=
    {| nb_name := nm_name; nb_sort := Sort.type0; nb_type := cva_natalias |}.
  Definition idxc_list_binder :=
    {| nb_name := nm_name; nb_sort := Sort.type0; nb_type := tInd (mkInd nmc_list_name 0) [] [nmc_nat] |}.
  Definition pallc_view (ix : nested_binder) :=
    {| nbv_name := "pallc"; nbv_captures := []; nbv_indices := [ix]; nbv_sort := Sort.type0;
       nbv_elimination := IntoAny; nbv_relevance := Relevant;
       nbv_constructors := [("pall0", ncv_result [tRel 0; idx_zero]);
         ("pallS", idx_arg (nfv_constant nmc_nat) (idx_arg (nfv_constant (pbox_app 1))
            (idx_arg (nfv_recursive 0 [tRel 2; tRel 1]) (ncv_result [tRel 3; idx_succ (tRel 2)]))))] |}.
  Definition pallc_block ix :=
    nested_declaration_block pallc_name Monomorphic_ctx [pbox_param] [pallc_view ix] [].
  Definition pallc_env ix := (pallc_name, InductiveDecl (pallc_block ix)) ::
    (cva_natalias_name, ConstantDecl (cva_const (tSort Sort.type0) (Some nmc_nat))) :: nmc_mix_env.
  Definition pallc_lam_block := ptree_idx_in pallc_name.
  Example bidx_env_ok :
    (mvp_env_okb (pallc_env idx_nat_binder), mvp_env_okb (pallc_env idxc_alias_binder)) = (true, true).
  Proof. vm_compute. reflexivity. Qed.
  (** Previously accepted blocks keep their verdicts ([pall] itself, and
      [pallc] with the syntactic index binder). *)
  Example bidx_ctrl_unchanged :
    (lam_verdicts pall_env pall_lam_block, lam_verdicts (pallc_env idx_nat_binder) pallc_lam_block)
    = ((false, true, true, true, true, true), (false, true, true, true, true, true)).
  Proof. vm_compute. reflexivity. Qed.
  Example bidx_accepted :
    lam_verdicts (pallc_env idxc_alias_binder) pallc_lam_block = (false, false, false, true, false, true).
  Proof. vm_compute. reflexivity. Qed.
  (** Refused neighbour: an index binder that is not convertible to the
      one of the block. *)
  Example bidx_rejected :
    lam_verdicts (pallc_env idxc_list_binder) pallc_lam_block = (false, false, false, false, false, false).
  Proof. vm_compute. reflexivity. Qed.
  (** The index side alone: no inputs, the inputs of [up_orc] with the
      flag off, [up_orc], and [up_orc] in closed mode ([None]). *)
  Definition bidx_parts env md :=
    let tg := mvp_target_name env nm_source in
    map (fun k => match mvp_container env k with
      | Some cmd =>
        [mvp_beta_idx_okb (orc := mvp_orc_none) env tg (Some []) k cmd;
         mvp_beta_idx_okb (orc := mvp_orc_base up_orc) env tg (Some []) k cmd;
         mvp_beta_idx_okb (orc := up_orc) env tg (Some []) k cmd;
         mvp_beta_idx_okb (orc := up_orc) env tg None k cmd]
      | None => [] end) (mvp_keys env nm_source tg md).
  Example bidx_parts_flag :
    (bidx_parts pall_env pall_lam_block,
     bidx_parts (pallc_env idxc_alias_binder) pallc_lam_block,
     bidx_parts (pallc_env idxc_list_binder) pallc_lam_block)
    = ([[true; true; true; false]], [[false; false; true; false]], [[false; false; false; false]]).
  Proof. vm_compute. reflexivity. Qed.

  (** Gate gaps after E2, step 1c (c1): a closed constant as domain
      annotation of a β-field redex.  [pboxc D (P : D -> Type0) : Type0 :=
      pb (n : D) (p : P n)] and [Tree := leaf | node (b : pboxc D (fun _ : D
      => Tree))]: the copy of [pb] has the β-field [(fun _ : D => Tree) n],
      whose domain annotation is [D].  With [D := nat] nothing changes; with
      [D] a declared constant (with or without body) the field is accepted
      in capture mode when the flag is on; an undeclared constant and a
      domain which is itself a redex stay refused. *)
  Definition pboxc_name : kername := (MPfile [], "pboxc").
  Definition pboxc_param (D : term) := {| nb_name := nm_name; nb_sort := Sort.type1;
    nb_type := tProd nm_name Sort.type0 Sort.type1 D (tSort Sort.type0) |}.
  Definition pboxc_view (D : term) :=
   {| nbv_name := "pboxc"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
      nbv_elimination := IntoAny; nbv_relevance := Relevant;
      nbv_constructors := [("pb", idx_arg (nfv_constant D)
        (idx_arg (nfv_constant (tApp nm_name Sort.type0 Sort.type1 D (tSort Sort.type0) (tRel 1) (tRel 0)))
          (ncv_result [tRel 2])))] |}.
  Definition pboxc_block D := nested_declaration_block pboxc_name Monomorphic_ctx [pboxc_param D] [pboxc_view D] [].
  Definition pboxc_env D := (pboxc_name, InductiveDecl (pboxc_block D)) ::
    (cva_natax_name, ConstantDecl (cva_const (tSort Sort.type0) None)) ::
    (cva_natalias_name, ConstantDecl (cva_const (tSort Sort.type0) (Some nmc_nat))) :: nmc_mix_env.
  Definition ptreec_block (D : term) := nested_declaration_block nm_source Monomorphic_ctx []
   [{| nbv_name := "Tree"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
      nbv_elimination := IntoAny; nbv_relevance := Relevant;
      nbv_constructors := [("leaf", ncv_result []);
        ("node", idx_arg (nfv_constant (tInd (mkInd pboxc_name 0) []
            [tLambda nm_name Sort.type0 Sort.type1 D (tSort Sort.type0) nrs_tree])) (ncv_result []))] |}] [].
  Definition bdom_natax := tConst cva_natax_name [].
  Definition bdom_unknown := tConst (MPfile [], "no_such_constant") [].
  Definition bdom_redex := tApp nm_name Sort.type1 Sort.type1 (tSort Sort.type0) (tSort Sort.type0)
    (tLambda nm_name Sort.type1 Sort.type1 (tSort Sort.type0) (tSort Sort.type0) (tRel 0)) nmc_nat.
  Definition bdom_verdicts D := lam_verdicts (pboxc_env D) (ptreec_block D).
  (** The container check of each key: no inputs, the inputs of [up_orc]
      with the flag off, [up_orc]. *)
  Definition bdom_parts D :=
    let env := pboxc_env D in let md := ptreec_block D in
    let tg := mvp_target_name env nm_source in
    map (fun k => match mvp_container env k with
      | Some cmd =>
        [mvp_container_capb_at (orc := mvp_orc_none) None env nm_source k cmd tg md;
         mvp_container_capb_at (orc := mvp_orc_base up_orc) None env nm_source k cmd tg md;
         mvp_container_capb_at (orc := up_orc) None env nm_source k cmd tg md]
      | None => [] end) (mvp_keys env nm_source tg md).
  Example bdom_ctrl_unchanged :
    (lam_verdicts pbox_env ptree_lam_block, bdom_verdicts nmc_nat, bdom_parts nmc_nat)
    = ((false, true, true, true, true, true), (false, true, true, true, true, true), [[true; true; true]]).
  Proof. vm_compute. reflexivity. Qed.
  Example bdom_accepted :
    (bdom_verdicts cva_natalias, bdom_parts cva_natalias, bdom_verdicts bdom_natax, bdom_parts bdom_natax)
    = ((false, false, false, true, false, true), [[false; false; true]],
       (false, false, false, true, false, true), [[false; false; true]]).
  Proof. vm_compute. reflexivity. Qed.
  Example bdom_rejected :
    (bdom_verdicts bdom_unknown, bdom_parts bdom_unknown, bdom_verdicts bdom_redex, bdom_parts bdom_redex)
    = ((false, false, false, false, false, false), [[false; false; false]],
       (false, false, false, false, false, false), [[false; false; false]]).
  Proof. vm_compute. reflexivity. Qed.

  (** *** Gate gaps after E2, step 2b: the structural comparison [mvp_xcv]

      Sixth oracle of [mvp_cv_ext], read only when the mode flag is on: one
      δβ step at the head of the expected type ([c a] with [c] a constant
      whose body is a lambda), then congruence under an inductive at the
      SAME universe instance, under a lambda, and the stacked lift.
      [xfam : nat -> Type0 := fun _ : nat => list nat]; the index of [T] has
      type [xfam 0] and the indices of the constructors infer [list nat].
      Verdicts as in [lam_verdicts]. *)
  Definition xfam_name : kername := (MPfile [], "xfam").
  Definition xfam_ty := tProd nm_name Sort.type0 Sort.type1 nmc_nat (tSort Sort.type0).
  Definition xfam_lam (na : aname) (D body : term) := tLambda na Sort.type0 Sort.type1 D (tSort Sort.type0) body.
  Definition xlist_nat := tInd (mkInd nmc_list_name 0) [] [nmc_nat].
  Definition xnil := tConstruct (mkInd nmc_list_name 0) 0 [] [nmc_nat].
  Definition xfam_env (body : option term) := (xfam_name, ConstantDecl (cva_const xfam_ty body)) :: pbox_env.
  Definition xfam_app (a : term) :=
    tApp nm_name Sort.type0 Sort.type1 nmc_nat (tSort Sort.type0) (tConst xfam_name []) a.
  Definition xfam_idx_block (ity i : term) := nested_declaration_block nm_source Monomorphic_ctx []
      [{| nbv_name := "T"; nbv_captures := [];
          nbv_indices := [{| nb_name := nm_name; nb_sort := Sort.type0; nb_type := ity |}];
          nbv_sort := Sort.type0; nbv_elimination := IntoAny; nbv_relevance := Relevant;
          nbv_constructors := [("leaf", ncv_result [xnil]); ("node", idx_arg idx_list_u (ncv_result [i]))] |};
       idx_u_view] [].
  Definition xbody := Some (xfam_lam nm_name nmc_nat xlist_nat).
  Example xcv_env_ok : (mvp_env_okb (xfam_env xbody), mvp_env_okb (xfam_env None)) = (true, true).
  Proof. vm_compute. reflexivity. Qed.
  (** Unchanged: the same block with the unfolded index type. *)
  Example xcv_ctrl_unchanged :
    lam_verdicts (xfam_env xbody) (xfam_idx_block xlist_nat xnil) = (true, true, true, true, true, true).
  Proof. vm_compute. reflexivity. Qed.
  (** Accepted with the flag on only. *)
  Example xcv_accepted :
    lam_verdicts (xfam_env xbody) (xfam_idx_block (xfam_app idx_zero) xnil)
    = (false, false, false, true, false, true).
  Proof. vm_compute. reflexivity. Qed.
  (** Refused neighbours: an index that is not of the unfolded type; a
      constant without body; a body whose lambda carries another binder name
      than the application node (the δβ step asks the same binder); an
      argument that is not typed at the domain. *)
  Example xcv_rejected :
    (lam_verdicts (xfam_env xbody) (xfam_idx_block (xfam_app idx_zero) idx_zero),
     lam_verdicts (xfam_env None) (xfam_idx_block (xfam_app idx_zero) xnil),
     lam_verdicts (xfam_env (Some (xfam_lam lam_x nmc_nat xlist_nat))) (xfam_idx_block (xfam_app idx_zero) xnil),
     lam_verdicts (xfam_env xbody) (xfam_idx_block (xfam_app xnil) xnil))
    = ((false, false, false, false, false, false), (false, false, false, false, false, false),
       (false, false, false, false, false, false), (false, false, false, false, false, false)).
  Proof. vm_compute. reflexivity. Qed.
  (** The oracle alone, under an inductive and a lambda:
      [pbox (fun x => list nat)] against [pbox (fun x => xfam x)].  Accepted;
      flag off; another binder name on the left (same relevance: accepted);
      an irrelevant binder; another domain; equal bodies under binders of
      different names (refused: the bodies must differ); a closed argument
      of the constant (accepted). *)
  Definition xcv_cv (o : mvp_orc) (T B : term) :=
    NestedMvpConv.mvp_cv_ext (lookup_global (xfam_env xbody)) NestedMvpInfer.mvp_poly_inst (orc := o)
      (xfam_env xbody) [] Sort.type0 T B.
  Definition xpbox (P : term) := tInd (mkInd pbox_name 0) [] [P].
  Example xcv_oracle :
    (xcv_cv up_orc (xpbox (xfam_lam lam_x nmc_nat xlist_nat)) (xpbox (xfam_lam lam_x nmc_nat (xfam_app (tRel 0)))),
     xcv_cv (mvp_orc_base up_orc) (xpbox (xfam_lam lam_x nmc_nat xlist_nat))
       (xpbox (xfam_lam lam_x nmc_nat (xfam_app (tRel 0)))),
     xcv_cv up_orc (xpbox (xfam_lam nm_name nmc_nat xlist_nat)) (xpbox (xfam_lam lam_x nmc_nat (xfam_app (tRel 0)))),
     xcv_cv up_orc (xpbox (xfam_lam lam_irr nmc_nat xlist_nat)) (xpbox (xfam_lam lam_x nmc_nat (xfam_app (tRel 0)))),
     xcv_cv up_orc (xpbox (xfam_lam lam_x nmc_nat xlist_nat)) (xpbox (xfam_lam lam_x xlist_nat (xfam_app (tRel 0)))),
     xcv_cv up_orc (xpbox (xfam_lam lam_x nmc_nat xlist_nat)) (xpbox (xfam_lam nm_name nmc_nat xlist_nat)),
     xcv_cv up_orc (xpbox (xfam_lam lam_x nmc_nat xlist_nat)) (xpbox (xfam_lam lam_x nmc_nat (xfam_app idx_zero))))
    = (true, false, true, false, false, false, true).
  Proof. vm_compute. reflexivity. Qed.
  (** The stacked lift, [tUp s s'' A] against [tUp s' s'' (tUp s s' A)]:
      accepted; refused without lift oracle, for another base, for a wrong
      middle sort, and at another comparison type. *)
  Definition xcv_t2 := Sort.super Sort.type1.
  Definition xcv_up (o : mvp_orc) (Ty T B : term) :=
    NestedMvpConv.mvp_xcv (lookup_global (xfam_env xbody)) NestedMvpInfer.mvp_poly_inst (orc := o) T [] Ty B.
  Example xcv_stacked_lift :
    (xcv_up up_orc (tSort xcv_t2) (tUp Sort.type0 xcv_t2 nmc_nat)
       (tUp Sort.type1 xcv_t2 (tUp Sort.type0 Sort.type1 nmc_nat)),
     xcv_up mvp_orc_none (tSort xcv_t2) (tUp Sort.type0 xcv_t2 nmc_nat)
       (tUp Sort.type1 xcv_t2 (tUp Sort.type0 Sort.type1 nmc_nat)),
     xcv_up up_orc (tSort xcv_t2) (tUp Sort.type0 xcv_t2 nmc_nat)
       (tUp Sort.type1 xcv_t2 (tUp Sort.type0 Sort.type1 xlist_nat)),
     xcv_up up_orc (tSort xcv_t2) (tUp Sort.type0 xcv_t2 nmc_nat)
       (tUp Sort.type1 xcv_t2 (tUp Sort.type0 Sort.type0 nmc_nat)),
     xcv_up up_orc (tSort Sort.type1) (tUp Sort.type0 xcv_t2 nmc_nat)
       (tUp Sort.type1 xcv_t2 (tUp Sort.type0 Sort.type1 nmc_nat)))
    = (true, false, false, false, false).
  Proof. vm_compute. reflexivity. Qed.
  (** Previous targets: as for the other oracle steps, [mvp_compile] has no
      external-input argument, so no compiled target depends on this step. *)

  (** M0 of the normalizing gate [mvp_env_okb_n].  The verdicts are, in
      order: the four alternatives of [mvp_env_okb_x] on the block, the
      normalizing arm [mvp_nested_norm_okb], the gate [mvp_env_okb_x] and the
      gate [mvp_env_okb_n] on the whole environment. *)
  Definition nn_verdicts ncs env md :=
    (mvp_block_okb_x env nm_source md, mvp_nested_norm_okb ncs env nm_source md,
     mvp_env_okb_x ((nm_source, InductiveDecl md) :: env), mvp_env_okb_n ncs ((nm_source, InductiveDecl md) :: env)).
  Example nn_env_ok : mvp_env_okb nn_env = true.
  Proof. vm_compute. reflexivity. Qed.
  (** The pass: the normalized block is literally the block declared with the
      normal form, [nmc_listtree_block]. *)
  Example nn_pass : mvp_norm_block (mvp_norm_lk nn_env nm_source (nn_block nn_field)) nn_ncs nm_source (nn_block nn_field)
     = Some nmc_listtree_block.
  Proof. vm_compute. reflexivity. Qed.
  (** Accepted: refused by every alternative of [mvp_env_okb_x], accepted by
      the normalizing arm. *)
  Example nn_m0_accepted : nn_verdicts nn_ncs nn_env (nn_block nn_field) = (false, true, false, true).
  Proof. vm_compute. reflexivity. Qed.
  (** Refused neighbours: no certificate (the field is kept, and it is not a
      shape of the cap gate); a certificate for another field; a certificate
      that does not replay ([nc_beta] on a constant head); a certificate that
      stops at the beta-redex; the constant without body. *)
  Example nn_m0_no_cert : nn_verdicts [] nn_env (nn_block nn_field) = (false, false, false, false).
  Proof. vm_compute. reflexivity. Qed.
  Example nn_m0_other_key : nn_verdicts [(nn_nat_field, nn_cert)] nn_env (nn_block nn_field) = (false, false, false, false).
  Proof. vm_compute. reflexivity. Qed.
  Example nn_m0_bad_cert : nn_verdicts [(nn_field, nc_beta)] nn_env (nn_block nn_field) = (false, false, false, false).
  Proof. vm_compute. reflexivity. Qed.
  Example nn_m0_partial_cert : nn_verdicts [(nn_field, nc_fun nc_delta)] nn_env (nn_block nn_field) = (false, false, false, false).
  Proof. vm_compute. reflexivity. Qed.
  Example nn_m0_opaque : nn_verdicts nn_ncs nn_env_opaque (nn_block nn_field) = (false, false, false, false).
  Proof. vm_compute. reflexivity. Qed.
  (** Previously accepted blocks keep their path whatever the table says:
      the block declared with the normal form, and a block whose field
      [nn_wrap nat] does not mention the block (a plain block), are accepted
      by [mvp_env_okb_x]; [genv_checked_n] then takes the step of
      [genv_checked] ([genv_checked_n_x], [mvp_env_okb_n_of_x]). *)
  Example nn_m0_direct : nn_verdicts nn_ncs nn_env nmc_listtree_block = (true, true, true, true)
    /\ nn_verdicts [] nn_env nmc_listtree_block = (true, true, true, true).
  Proof. split; vm_compute; reflexivity. Qed.
  Example nn_m0_plain : nn_verdicts [(nn_nat_field, nn_cert)] nn_env (nn_block nn_nat_field) = (true, true, true, true)
    /\ nn_verdicts [] nn_env (nn_block nn_nat_field) = (true, true, true, true).
  Proof. split; vm_compute; reflexivity. Qed.
  Example nn_m0_direct_same : genv_checked_n nn_ncs ((nm_source, InductiveDecl nmc_listtree_block) :: nn_env)
    = genv_checked ((nm_source, InductiveDecl nmc_listtree_block) :: nn_env).
  Proof. apply genv_checked_n_x. vm_compute. reflexivity. Qed.
  (** Previous targets: the target the normalizing arm compiles is the target
      of the block declared with the normal form, and the constant in the
      environment does not change it. *)
  Example nn_m0_target :
    mvp_compile nn_env nm_source (mvp_target_name nn_env nm_source) nmc_listtree_block
    = mvp_compile nmc_ln_env nm_source (mvp_target_name nmc_ln_env nm_source) nmc_listtree_block.
  Proof. vm_compute. reflexivity. Qed.

  (** Run 9 stage 1 (O2, the flat multi-level compile): a container
      occurrence as key argument of a container occurrence, [list (list T)].
      The recogniser [mvp_iocc] sees it (the previous one, [mvp_iocc_r9],
      does not); the compile enumerates the inner key first and emits, up to
      the names of bodies and constructors, the target of the hand un-nested
      mutual block [T := lnode : list L1 -> T; L1 := lnil | lcons : T -> L1 -> L1]. *)
  Definition r9_view (nm : string) ctors :=
   {| nbv_name := nm; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
      nbv_elimination := IntoAny; nbv_relevance := Relevant; nbv_constructors := ctors |}.
  Definition r9_arg t rest := ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant t) rest.
  Definition r9_block F := nested_declaration_block nm_source Monomorphic_ctx []
    [r9_view "ListTree" [("lnode", r9_arg F (ncv_result []))]] [].
  Definition r9_T := tInd (mkInd nm_source 0) [] [].
  Definition r9_L1 := tInd (mkInd nm_source 1) [] [].
  Definition r9_K := r9_block (cvc_list (cvc_list r9_T)).
  Definition r9_hand := nested_declaration_block nm_source Monomorphic_ctx []
    [r9_view "ListTree" [("lnode", r9_arg (cvc_list r9_L1) (ncv_result []))];
     r9_view "L1" [("lnil", ncv_result []); ("lcons", r9_arg r9_T (r9_arg r9_L1 (ncv_result [])))]] [].
  Definition r9_shape (md : mutual_inductive_body) :=
    (md.(ind_npars), md.(ind_params), md.(ind_universes),
     map (fun b => (b.(ind_indices), b.(ind_sort), b.(ind_type), b.(ind_kelim), b.(ind_relevance),
        map (fun c => (c.(cstr_args), c.(cstr_indices), c.(cstr_type), c.(cstr_arity))) b.(ind_ctors))) md.(ind_bodies)).
  Definition r9_tg := mvp_target_name pbox_env nm_source.
  Definition r9_compile md := mvp_compile pbox_env nm_source r9_tg md.
  Definition r9_compile_prev md := mvp_compile_r9 pbox_env nm_source r9_tg md.
  Definition r9_verdicts md :=
    (mvp_nested_cap_okb pbox_env nm_source md, mvp_env_okb_x ((nm_source, InductiveDecl md) :: pbox_env),
     mvp_env_okb_n [] ((nm_source, InductiveDecl md) :: pbox_env)).

  Example r9_K_recognised : NestedMvpIContainer.mvp_iocc pbox_env nm_source (cvc_list (cvc_list r9_T)) = true
    /\ NestedMvpIContainer.mvp_iocc_r9 pbox_env nm_source (cvc_list (cvc_list r9_T)) = false
    /\ mvp_fields_okb pbox_env nm_source r9_tg r9_K = true.
  Proof. repeat split; vm_compute; reflexivity. Qed.
  (** Inner key first: [list T] then [list <copy of list T>]. *)
  Example r9_K_keys : mvp_keys pbox_env nm_source r9_tg r9_K
    = [(nmc_list_name, [], [tInd (mkInd r9_tg 0) [] []]); (nmc_list_name, [], [tInd (mkInd r9_tg 1) [] []])].
  Proof. vm_compute. reflexivity. Qed.
  Example r9_K_target_hand : eqb (r9_shape (r9_compile r9_K)) (r9_shape (r9_compile r9_hand)) = true.
  Proof. vm_compute. reflexivity. Qed.
  Example r9_K_target_checks : mvp_copies_validb pbox_env nm_source r9_tg r9_K = true
    /\ E.TauCorr.tau_block_okb r9_tg (r9_compile r9_K) = true.
  Proof. split; vm_compute; reflexivity. Qed.
  (** Previous targets unchanged: blocks without an inner occurrence compile
      as before ([mvp_compile_eq_r9] is the general statement); the block [K]
      is the first whose target differs from the previous compiler's. *)
  Example r9_prev_targets : r9_compile (r9_block (cvc_list r9_T)) = r9_compile_prev (r9_block (cvc_list r9_T))
    /\ r9_compile r9_hand = r9_compile_prev r9_hand
    /\ r9_compile nmc_listtree_block = r9_compile_prev nmc_listtree_block
    /\ eqb (r9_compile r9_K) (r9_compile_prev r9_K) = false.
  Proof. repeat split; vm_compute; reflexivity. Qed.
  Example r9_hand_accepted : r9_verdicts r9_hand = (true, true, true)
    /\ r9_verdicts (r9_block (cvc_list r9_T)) = (true, true, true).
  Proof. split; vm_compute; reflexivity. Qed.
  (** Stage 2: the gate accepts [K].  The per-key-argument check has the
      new class [mvp_copyref_arg_mb] (a reference to an earlier,
      capture-free and index-free copy).  The closed-mode block gate
      [mvp_nested_okb] has no such class and still refuses [K]; the
      environment gates accept it through the capture-mode arm. *)
  Definition r9_lam body := tLambda nm_name Sort.type0 Sort.type1 nmc_nat (tSort Sort.type0) body.
  Definition r9_block2 F G := nested_declaration_block nm_source Monomorphic_ctx []
    [r9_view "ListTree" [("lnode", r9_arg F (r9_arg G (ncv_result [])))]] [].
  Example r9_K_accepted : r9_verdicts r9_K = (true, true, true)
    /\ mvp_copy_capb pbox_env nm_source r9_tg r9_K = true
    /\ mvp_env_okb ((nm_source, InductiveDecl r9_K) :: pbox_env) = true
    /\ mvp_nested_okb pbox_env nm_source r9_K = false.
  Proof. repeat split; vm_compute; reflexivity. Qed.
  (** The inner key shared with an outer key, in both orders, and the same
      occurrence twice. *)
  Example r9_K_shared : r9_verdicts (r9_block2 (cvc_list (cvc_list r9_T)) (cvc_list r9_T)) = (true, true, true)
    /\ r9_verdicts (r9_block2 (cvc_list r9_T) (cvc_list (cvc_list r9_T))) = (true, true, true)
    /\ r9_verdicts (r9_block2 (cvc_list (cvc_list r9_T)) (cvc_list (cvc_list r9_T))) = (true, true, true).
  Proof. repeat split; vm_compute; reflexivity. Qed.
  (** Previously accepted neighbours keep their verdict and their target:
      a block-free nested argument is no inner occurrence. *)
  Example r9_prev_accepted : r9_verdicts (r9_block (cvc_list (cvc_list nmc_nat))) = (true, true, true)
    /\ r9_verdicts (r9_block (kidx_pbox (r9_lam r9_T))) = (true, true, true)
    /\ r9_compile (r9_block (cvc_list (cvc_list nmc_nat))) = r9_compile_prev (r9_block (cvc_list (cvc_list nmc_nat)))
    /\ r9_compile (r9_block (kidx_pbox (r9_lam r9_T))) = r9_compile_prev (r9_block (kidx_pbox (r9_lam r9_T))).
  Proof. repeat split; vm_compute; reflexivity. Qed.

  (** Stage 3 (ML1): a key lambda whose body is a container occurrence,
      [T := lnode : pbox (fun _ : nat => list T) -> T].  The inner key
      [list T] comes first; the key of [pbox] is the lambda over the
      reference to that copy; the field of the copy of [pbox] is the
      beta-reduct, a reference to the copy of [list]
      ([mvp_beta_copyb]).  The target is the one of the hand un-nested
      block. *)
  Definition r9_ML1 := r9_block (kidx_pbox (r9_lam (cvc_list r9_T))).
  Definition r9_ML1_hand := nested_declaration_block nm_source Monomorphic_ctx []
    [r9_view "ListTree" [("lnode", r9_arg (kidx_pbox (r9_lam r9_L1)) (ncv_result []))];
     r9_view "L1" [("lnil", ncv_result []); ("lcons", r9_arg r9_T (r9_arg r9_L1 (ncv_result [])))]] [].
  Example r9_ML1_keys : mvp_keys pbox_env nm_source r9_tg r9_ML1
    = [(nmc_list_name, [], [tInd (mkInd r9_tg 0) [] []]);
       (pbox_name, [], [r9_lam (tInd (mkInd r9_tg 1) [] [])])].
  Proof. vm_compute. reflexivity. Qed.
  Example r9_ML1_accepted : r9_verdicts r9_ML1 = (true, true, true)
    /\ r9_verdicts r9_ML1_hand = (true, true, true)
    /\ eqb (r9_shape (r9_compile r9_ML1)) (r9_shape (r9_compile r9_ML1_hand)) = true
    /\ r9_compile r9_ML1_hand = r9_compile_prev r9_ML1_hand
    /\ mvp_nested_okb pbox_env nm_source r9_ML1 = false.
  Proof. repeat split; vm_compute; reflexivity. Qed.
  (** The inner key shared with an outer key in both orders, next to [K],
      and a block-free body (accepted before, same target). *)
  Example r9_ML1_shared :
    r9_verdicts (r9_block2 (kidx_pbox (r9_lam (cvc_list r9_T))) (cvc_list r9_T)) = (true, true, true)
    /\ r9_verdicts (r9_block2 (cvc_list r9_T) (kidx_pbox (r9_lam (cvc_list r9_T)))) = (true, true, true)
    /\ r9_verdicts (r9_block2 (cvc_list (cvc_list r9_T)) (kidx_pbox (r9_lam (cvc_list r9_T)))) = (true, true, true)
    /\ r9_verdicts (r9_block (kidx_pbox (r9_lam (cvc_list nmc_nat)))) = (true, true, true)
    /\ r9_compile (r9_block (kidx_pbox (r9_lam (cvc_list nmc_nat))))
       = r9_compile_prev (r9_block (kidx_pbox (r9_lam (cvc_list nmc_nat)))).
  Proof. repeat split; vm_compute; reflexivity. Qed.
  (** The stage 2 targets are those of stage 2: [K] still has the target of
      its hand block ([r9_K_target_hand] above), and its keys are unchanged
      ([r9_K_keys]). *)


  (** ** Run 9 stage 4: general-depth key enumeration (D1).

      The inner occurrences of a key argument are now recognised at any
      depth (recursive [mvp_inner_occ]), and the keys are enumerated by an
      append-only traversal, inner keys first.  ML2 [list (pbox (fun _ =>
      list T))], [list (list (list T))] and [pbox (fun _ => list (list T))]
      are accepted, each with the target of its fully un-nested hand block
      (equal up to names); the neighbours stay refused. *)
  Definition r9_I j := tInd (mkInd nm_source j) [] [].
  Definition r9_ML2 := r9_block (cvc_list (kidx_pbox (r9_lam (cvc_list r9_T)))).
  Definition r9_ML2_hand := nested_declaration_block nm_source Monomorphic_ctx []
    [r9_view "ListTree" [("lnode", r9_arg (r9_I 3) (ncv_result []))];
     r9_view "L1" [("lnil", ncv_result []); ("lcons", r9_arg r9_T (r9_arg (r9_I 1) (ncv_result [])))];
     r9_view "P" [("pb", r9_arg nmc_nat (r9_arg (r9_I 1) (ncv_result [])))];
     r9_view "L2" [("lnil2", ncv_result []); ("lcons2", r9_arg (r9_I 2) (r9_arg (r9_I 3) (ncv_result [])))]] [].
  Definition r9_D3 := r9_block (cvc_list (cvc_list (cvc_list r9_T))).
  Definition r9_D3_hand := nested_declaration_block nm_source Monomorphic_ctx []
    [r9_view "ListTree" [("lnode", r9_arg (r9_I 3) (ncv_result []))];
     r9_view "L1" [("lnil", ncv_result []); ("lcons", r9_arg r9_T (r9_arg (r9_I 1) (ncv_result [])))];
     r9_view "L2" [("lnil2", ncv_result []); ("lcons2", r9_arg (r9_I 1) (r9_arg (r9_I 2) (ncv_result [])))];
     r9_view "L3" [("lnil3", ncv_result []); ("lcons3", r9_arg (r9_I 2) (r9_arg (r9_I 3) (ncv_result [])))]] [].
  Definition r9_PL2 := r9_block (kidx_pbox (r9_lam (cvc_list (cvc_list r9_T)))).
  Definition r9_PL2_hand := nested_declaration_block nm_source Monomorphic_ctx []
    [r9_view "ListTree" [("lnode", r9_arg (r9_I 3) (ncv_result []))];
     r9_view "L1" [("lnil", ncv_result []); ("lcons", r9_arg r9_T (r9_arg (r9_I 1) (ncv_result [])))];
     r9_view "L2" [("lnil2", ncv_result []); ("lcons2", r9_arg (r9_I 1) (r9_arg (r9_I 2) (ncv_result [])))];
     r9_view "P" [("pb", r9_arg nmc_nat (r9_arg (r9_I 2) (ncv_result [])))]] [].
  Example r9_ML2_keys : mvp_keys pbox_env nm_source r9_tg r9_ML2
    = [(nmc_list_name, [], [tInd (mkInd r9_tg 0) [] []]);
       (pbox_name, [], [r9_lam (tInd (mkInd r9_tg 1) [] [])]);
       (nmc_list_name, [], [tInd (mkInd r9_tg 2) [] []])].
  Proof. vm_compute; reflexivity. Qed.
  Example r9_ML2_accepted : r9_verdicts r9_ML2 = (true, true, true)
    /\ r9_verdicts r9_ML2_hand = (true, true, true)
    /\ eqb (r9_shape (r9_compile r9_ML2)) (r9_shape (r9_compile r9_ML2_hand)) = true
    /\ r9_compile r9_ML2_hand = r9_compile_prev r9_ML2_hand
    /\ mvp_copies_validb pbox_env nm_source r9_tg r9_ML2 = true
    /\ E.TauCorr.tau_block_okb r9_tg (r9_compile r9_ML2) = true
    /\ mvp_nested_okb pbox_env nm_source r9_ML2 = false.
  Proof. repeat split; vm_compute; reflexivity. Qed.
  Example r9_D3_accepted : r9_verdicts r9_D3 = (true, true, true)
    /\ r9_verdicts r9_D3_hand = (true, true, true)
    /\ eqb (r9_shape (r9_compile r9_D3)) (r9_shape (r9_compile r9_D3_hand)) = true
    /\ r9_compile r9_D3_hand = r9_compile_prev r9_D3_hand
    /\ mvp_keys pbox_env nm_source r9_tg r9_D3
       = [(nmc_list_name, [], [tInd (mkInd r9_tg 0) [] []]);
          (nmc_list_name, [], [tInd (mkInd r9_tg 1) [] []]);
          (nmc_list_name, [], [tInd (mkInd r9_tg 2) [] []])].
  Proof. repeat split; vm_compute; reflexivity. Qed.
  Example r9_PL2_accepted : r9_verdicts r9_PL2 = (true, true, true)
    /\ r9_verdicts r9_PL2_hand = (true, true, true)
    /\ eqb (r9_shape (r9_compile r9_PL2)) (r9_shape (r9_compile r9_PL2_hand)) = true
    /\ r9_compile r9_PL2_hand = r9_compile_prev r9_PL2_hand.
  Proof. repeat split; vm_compute; reflexivity. Qed.
  (** Sharing at depth: deep keys shared with shallower fields, in either order. *)
  Example r9_deep_shared :
    r9_verdicts (r9_block2 (cvc_list (kidx_pbox (r9_lam (cvc_list r9_T)))) (cvc_list r9_T)) = (true, true, true)
    /\ r9_verdicts (r9_block2 (cvc_list (cvc_list r9_T)) (cvc_list (cvc_list (cvc_list r9_T)))) = (true, true, true)
    /\ r9_verdicts (r9_block2 (kidx_pbox (r9_lam (cvc_list r9_T))) (cvc_list (kidx_pbox (r9_lam (cvc_list r9_T))))) = (true, true, true)
    /\ mvp_keys pbox_env nm_source r9_tg (r9_block2 (cvc_list (cvc_list r9_T)) (cvc_list (cvc_list (cvc_list r9_T))))
       = mvp_keys pbox_env nm_source r9_tg r9_D3.
  Proof. repeat split; vm_compute; reflexivity. Qed.
  (** Refused neighbours: a direct occurrence under a lambda inside a list
      ([list (pbox (fun _ => T))]), a lambda directly under a lambda
      (two pbox levels and two binders), and index/parameter misuse. *)
  Example r9_s4_refused :
    r9_verdicts (r9_block (kidx_pbox (r9_lam (r9_lam (cvc_list r9_T))))) = (false, false, false).
  Proof. repeat split; vm_compute; reflexivity. Qed.
  (** Run 11 (C1/C4 widening of [mvp_inner_occ]): three run 9 refused
      neighbours are now accepted, since a lambda telescope over a direct
      occurrence ([lam_occ_arg]) is an argument of an inner occurrence:
      [list (pbox (fun _ => T))], [pbox (fun _ => pbox (fun _ => T))] and
      [list (pbox (fun _ => pbox (fun _ => T)))].  The first one compiles to
      the hand un-nested block
      [ListTree := lnode (L) | P := pb (n : nat) (T) | L := lnil | lcons P L]
      up to names. *)
  Definition r11_LP_hand := nested_declaration_block nm_source Monomorphic_ctx []
    [r9_view "ListTree" [("lnode", r9_arg (r9_I 2) (ncv_result []))];
     r9_view "P" [("pb", r9_arg nmc_nat (r9_arg r9_T (ncv_result [])))];
     r9_view "L" [("lnil", ncv_result []); ("lcons", r9_arg (r9_I 1) (r9_arg (r9_I 2) (ncv_result [])))]] [].
  Example r11_s4_neighbours_accepted :
    r9_verdicts (r9_block (cvc_list (kidx_pbox (r9_lam r9_T)))) = (true, true, true)
    /\ r9_verdicts (r9_block (kidx_pbox (r9_lam (kidx_pbox (r9_lam r9_T))))) = (true, true, true)
    /\ r9_verdicts (r9_block (cvc_list (kidx_pbox (r9_lam (kidx_pbox (r9_lam r9_T)))))) = (true, true, true)
    /\ r9_verdicts r11_LP_hand = (true, true, true)
    /\ eqb (r9_shape (r9_compile (r9_block (cvc_list (kidx_pbox (r9_lam r9_T))))))
          (r9_shape (r9_compile r11_LP_hand)) = true.
  Proof. repeat split; vm_compute; reflexivity. Qed.
  (** Previous targets unchanged: on the stage 2/3 blocks the traversal
      yields the stage 3 inner keys ([mvp_inner_keys_eq_s3] in the large),
      and the stage 2/3 hand-block equalities above still hold. *)
  Example r9_s4_prev :
    mvp_inner_keys pbox_env nm_source r9_tg r9_K = mvp_inner_keys_s3 pbox_env nm_source r9_tg r9_K
    /\ mvp_inner_keys pbox_env nm_source r9_tg r9_ML1 = mvp_inner_keys_s3 pbox_env nm_source r9_tg r9_ML1
    /\ mvp_inner_keys pbox_env nm_source r9_tg (r9_block2 (kidx_pbox (r9_lam (cvc_list r9_T))) (cvc_list (cvc_list r9_T)))
       = mvp_inner_keys_s3 pbox_env nm_source r9_tg (r9_block2 (kidx_pbox (r9_lam (cvc_list r9_T))) (cvc_list (cvc_list r9_T)))
    /\ eqb (r9_shape (r9_compile r9_K)) (r9_shape (r9_compile r9_hand)) = true
    /\ eqb (r9_shape (r9_compile r9_ML1)) (r9_shape (r9_compile r9_ML1_hand)) = true
    /\ r9_compile (r9_block (kidx_pbox (r9_lam r9_T))) = r9_compile_prev (r9_block (kidx_pbox (r9_lam r9_T))).
  Proof. repeat split; vm_compute; reflexivity. Qed.


  (** Run 10, captures below the first level.  Shapes refused at HEAD
      [df5edc8d0] while their level-1 analogues are accepted:
      - [r10_C1]: [node (n : nat) (h : list (ctxbox (fun _ => T) n))], the
        inner container [ctxbox] has an open data argument (the earlier
        field [n], [All_local_env]-style over a context variable);
      - [r10_C2]: [node (n : nat) (l : list (list (T n))) : T (S n)], the inner
        key [list (T n)] captures the field [n];
      - [r10_C3]: [node (b : pbox (fun k => list (T k))) : T 1], the inner
        key captures the variable of the outer lambda;
      - [r10_C4]: [node (n : nat) (h : pbox (fun _ => ctxbox (fun _ => T) n))]. *)
  Definition r10_env := (ctxbox_name, InductiveDecl ctxbox_block) :: pbox_env.
  Definition r10_verdicts md :=
    (mvp_nested_cap_okb r10_env nm_source md, mvp_env_okb_x ((nm_source, InductiveDecl md) :: r10_env),
     mvp_env_okb_n [] ((nm_source, InductiveDecl md) :: r10_env)).
  Definition r10_ctx (l i : term) := tInd (mkInd ctxbox_name 0) [] [l; i].
  Definition r10_blk F := nested_declaration_block nm_source Monomorphic_ctx []
    [r9_view "T" [("leaf", ncv_result []); ("node", r9_arg nmc_nat (r9_arg F (ncv_result [])))]] [].
  Definition r10_B1 := r10_blk (r10_ctx (r9_lam r9_T) (tRel 0)).
  Definition r10_C1 := r10_blk (cvc_list (r10_ctx (r9_lam r9_T) (tRel 0))).
  Definition r10_C2a := kidx_block (idx_arg (nfv_constant nmc_nat)
    (idx_arg (kidx_list (kidx_at (tRel 0))) (ncv_result [idx_succ (tRel 1)]))).
  Definition r10_C2 := kidx_block (idx_arg (nfv_constant nmc_nat)
    (idx_arg (kidx_list (cvc_list (kidx_at (tRel 0)))) (ncv_result [idx_succ (tRel 1)]))).
  Definition r10_C3a := kidx_block (idx_arg (nfv_constant (kidx_pbox (r9_lam (kidx_at (tRel 0)))))
    (ncv_result [idx_succ idx_zero])).
  Definition r10_C3 := kidx_block (idx_arg (nfv_constant (kidx_pbox (r9_lam (cvc_list (kidx_at (tRel 0))))))
    (ncv_result [idx_succ idx_zero])).
  Definition r10_C4 := r10_blk (kidx_pbox (r9_lam (r10_ctx (r9_lam r9_T) (tRel 1)))).
  Example r10_level1_accepted : r10_verdicts r10_B1 = (true, true, true)
    /\ r10_verdicts r10_C2a = (true, true, true) /\ r10_verdicts r10_C3a = (true, true, true).
  Proof. repeat split; vm_compute; reflexivity. Qed.
  (** Run 10 stage 3: [r10_C2] (an inner occurrence capturing an earlier
      field) is now accepted; its target is the hand un-nested block
      [T n | L1 n := lnil | lcons (T n) (L1 n) | L2 n := lnil2 | lcons2 (L1 n) (L2 n)]
      up to names. *)
  Definition r10_ibody nm ctors := {| nbv_name := nm; nbv_captures := []; nbv_indices := [idx_nat_binder];
    nbv_sort := Sort.type0; nbv_elimination := IntoAny; nbv_relevance := Relevant; nbv_constructors := ctors |}.
  Definition r10_C2_hand := nested_declaration_block nm_source Monomorphic_ctx []
    [r10_ibody "T" [("leaf", ncv_result [idx_zero]);
       ("node", idx_arg (nfv_constant nmc_nat) (idx_arg (nfv_recursive 2 [tRel 0]) (ncv_result [idx_succ (tRel 1)])))];
     r10_ibody "L1" [("lnil", idx_arg (nfv_constant nmc_nat) (ncv_result [tRel 0]));
       ("lcons", idx_arg (nfv_constant nmc_nat) (idx_arg (nfv_recursive 0 [tRel 0])
          (idx_arg (nfv_recursive 1 [tRel 1]) (ncv_result [tRel 2]))))];
     r10_ibody "L2" [("lnil2", idx_arg (nfv_constant nmc_nat) (ncv_result [tRel 0]));
       ("lcons2", idx_arg (nfv_constant nmc_nat) (idx_arg (nfv_recursive 1 [tRel 0])
          (idx_arg (nfv_recursive 2 [tRel 1]) (ncv_result [tRel 2]))))]] [].
  Example r10_C2_accepted : r10_verdicts r10_C2 = (true, true, true)
    /\ r9_verdicts r10_C2 = (true, true, true)
    /\ r9_verdicts r10_C2_hand = (true, true, true)
    /\ eqb (r9_shape (r9_compile r10_C2)) (r9_shape (r9_compile r10_C2_hand)) = true
    /\ mvp_copies_validb pbox_env nm_source r9_tg r10_C2 = true
    /\ E.TauCorr.tau_block_okb r9_tg (r9_compile r10_C2) = true.
  Proof. repeat split; vm_compute; reflexivity. Qed.
  (** Run 27: [r10_C3] is accepted by the run 27 C3 arm of the [_n] gate
      only (third component); the plain and [_x] gates still refuse it. *)
  Example r10_captures_refused : r10_verdicts r10_C3 = (false, false, true).
  Proof. repeat split; vm_compute; reflexivity. Qed.
  (** Run 11 stage 1 (C1): an inner occurrence may take an open block-free
      argument (an earlier field, [rel_occ_arg]) or a lambda over a direct
      occurrence ([lam_occ_arg]).  [r10_C1] =
      [node (n : nat) (h : list (ctxbox (fun _ => T) n))] is accepted; its
      target is the hand un-nested block
      [T := leaf | node (n : nat) (L n) | C n := mk (T) | L n := lnil | lcons (C n) (L n)]
      up to names.  Refused neighbour: an index-shaped argument that is
      neither closed nor a bare variable ([ctxbox (fun _ => T) (S n)]). *)
  Definition r11_tg := mvp_target_name r10_env nm_source.
  Definition r11_compile md := mvp_compile r10_env nm_source r11_tg md.
  Definition r11_C1_hand := nested_declaration_block nm_source Monomorphic_ctx []
    [r9_view "T" [("leaf", ncv_result []);
       ("node", idx_arg (nfv_constant nmc_nat) (idx_arg (nfv_recursive 2 [tRel 0]) (ncv_result [])))];
     r10_ibody "C" [("mk", idx_arg (nfv_constant nmc_nat) (idx_arg (nfv_recursive 0 []) (ncv_result [tRel 1])))];
     r10_ibody "L" [("lnil", idx_arg (nfv_constant nmc_nat) (ncv_result [tRel 0]));
       ("lcons", idx_arg (nfv_constant nmc_nat) (idx_arg (nfv_recursive 1 [tRel 0])
          (idx_arg (nfv_recursive 2 [tRel 1]) (ncv_result [tRel 2]))))]] [].
  Example r11_C1_accepted : r10_verdicts r10_C1 = (true, true, true)
    /\ r10_verdicts r11_C1_hand = (true, true, true)
    /\ eqb (r9_shape (r11_compile r10_C1)) (r9_shape (r11_compile r11_C1_hand)) = true
    /\ r10_verdicts (r10_blk (cvc_list (cvc_list (r10_ctx (r9_lam r9_T) (tRel 0))))) = (true, true, true)
    /\ r10_verdicts (r10_blk (cvc_list (r10_ctx (r9_lam (cvc_list r9_T)) (tRel 0)))) = (true, true, true).
  Proof. repeat split; vm_compute; reflexivity. Qed.
  (** Run 11 stage 2 (C4): a lambda argument of an inner occurrence may
      capture an earlier field (not its own variable, C3).  [r10_C4] =
      [node (n : nat) (p : pbox (fun _ => ctxbox (fun _ => T) n))]; the
      compiled block equals the hand un-nested block
      [T := leaf | node (n : nat) (p : P n)], [C n := mk : T -> C n],
      [P n := pb : nat -> C n -> P n] (copies in key order). *)
  Definition r11_C4_hand := nested_declaration_block nm_source Monomorphic_ctx []
    [r9_view "T" [("leaf", ncv_result []);
       ("node", idx_arg (nfv_constant nmc_nat) (idx_arg (nfv_recursive 2 [tRel 0]) (ncv_result [])))];
     r10_ibody "C" [("mk", idx_arg (nfv_constant nmc_nat) (idx_arg (nfv_recursive 0 []) (ncv_result [tRel 1])))];
     r10_ibody "P" [("pb", idx_arg (nfv_constant nmc_nat) (idx_arg (nfv_constant nmc_nat)
        (idx_arg (nfv_recursive 1 [tRel 1]) (ncv_result [tRel 2]))))]] [].
  Example r11_C4_accepted : r10_verdicts r10_C4 = (true, true, true)
    /\ r10_verdicts r11_C4_hand = (true, true, true)
    /\ eqb (r9_shape (r11_compile r10_C4)) (r9_shape (r11_compile r11_C4_hand)) = true
    /\ mvp_copies_validb r10_env nm_source r11_tg r10_C4 = true
    /\ E.TauCorr.tau_block_okb r11_tg (r11_compile r10_C4) = true
    /\ r10_verdicts (r10_blk (cvc_list (kidx_pbox (r9_lam (r10_ctx (r9_lam r9_T) (tRel 1)))))) = (true, true, true)
    /\ r10_verdicts (r10_blk (kidx_pbox (r9_lam (r10_ctx (r9_lam (cvc_list r9_T)) (tRel 1))))) = (true, true, true).
  Proof. repeat split; vm_compute; reflexivity. Qed.
  (** Refused neighbour: the captured index is not a variable. *)
  Example r11_C4_refused :
    r10_verdicts (r10_blk (kidx_pbox (r9_lam (r10_ctx (r9_lam r9_T) (idx_succ (tRel 1)))))) = (false, false, false).
  Proof. vm_compute; reflexivity. Qed.
  (** Previous targets unchanged: on the fields of the run 9/10 blocks no
      inner-occurrence argument is a key argument outside [nested_arg]
      ([mvp_r10_args]), so the recogniser is the run 10 one there
      ([mvp_inner_occ_eq_r10]); the run 9/10 target tests above are rerun
      unchanged against the widened recogniser. *)
  Example r11_prev_recogniser :
    forallb (NestedMvpIContainer.mvp_r10_args nm_source)
      [cvc_list (cvc_list (kidx_at (tRel 0))); cvc_list (kidx_pbox (r9_lam (cvc_list r9_T)));
       cvc_list (cvc_list (cvc_list r9_T)); kidx_pbox (r9_lam (cvc_list r9_T))] = true
    /\ NestedMvpIContainer.mvp_r10_args nm_source (cvc_list (kidx_pbox (r9_lam r9_T))) = false
    /\ NestedMvpIContainer.mvp_r10_args nm_source (cvc_list (r10_ctx (r9_lam r9_T) (tRel 0))) = false.
  Proof. repeat split; vm_compute; reflexivity. Qed.
  Example r11_C1_refused : r10_verdicts (r10_blk (cvc_list (r10_ctx (r9_lam r9_T) (idx_succ (tRel 0))))) = (false, false, false).
  Proof. vm_compute; reflexivity. Qed.

  (** Run 26 (C3, intermediate): the capture-argument check of the copy
      gate accepts the lambda's own variable as a copy index only under
      [mvp_cx] ([mvp_lccap_typeb]); the β-reduct check
      ([mvp_beta_redccb]) still refuses the index (it points at an
      earlier field of the [pbox] copy, below [o]), so [r10_C3] stays
      refused; [mvp_hkx_on] is the switch-off neighbour. *)
  Definition r26_args_capb (h : NestedMvpIContainer.mvp_hxf) (md : mutual_inductive_body) : bool :=
    let tg := mvp_target_name r10_env nm_source in
    forallb (fun k => match mvp_container r10_env k with
      | Some cmd => mvp_args_capb (hxf := h) None r10_env tg md nm_source
                      (mvp_key_caps (hxf := h) r10_env nm_source tg md k) k cmd
      | None => true end) (mvp_keys (hxf := h) r10_env nm_source tg md).
  Definition r26_copy_capb (h : NestedMvpIContainer.mvp_hxf) (md : mutual_inductive_body) : bool :=
    mvp_copy_capb (hxf := h) r10_env nm_source (mvp_target_name r10_env nm_source) md.
  Example r26_C3_args_cx : r26_args_capb NestedMvpIContainer.mvp_hkcx_on r10_C3 = true.
  Proof. vm_compute. reflexivity. Qed.
  Example r26_C3_args_off : r26_args_capb NestedMvpIContainer.mvp_hkx_on r10_C3 = false.
  Proof. vm_compute. reflexivity. Qed.
  (** Run 27: the β-reduct check accepts the index pointing at the earlier
      field [n : nat] ([mvp_beta_lccopyb]: the binder's type [nat] is
      closed, block-free and equal to the expected index type), so the copy
      gate accepts [r10_C3] under [mvp_hkcx_on]; at [mvp_hkx_on] it is
      still refused. *)
  Example r27_C3_copy_cx : r26_copy_capb NestedMvpIContainer.mvp_hkcx_on r10_C3 = true.
  Proof. vm_compute. reflexivity. Qed.
  Example r27_C3_copy_off : r26_copy_capb NestedMvpIContainer.mvp_hkx_on r10_C3 = false.
  Proof. vm_compute. reflexivity. Qed.
  (** Run 27, S1: [r10_C3] =
      [node (b : pbox (fun k => list (T k))) : T 1] is accepted by the
      [_n] gate through its third alternative, the C3 arm at
      [mvp_hkcx_on] ([mvp_nested_fc_okb]); the run 25 gate (frozen as
      [mvp_env_okb_n_r25], whose arms run at [mvp_cx = false]) refuses it,
      so the switch-off neighbour is that gate.
      Also accepted (same arm): [fun k => list (T (S k))]; the inner key
      [T (S k)] is abstracted over the captured variable [k], so the copy
      reference passes [k] itself (index [tRel 0], binder [k : nat]) and
      the β-reduct index is the earlier field [n : nat] as for [r10_C3].
      Refused neighbours:
      - the capture goes under two lambdas
        ([pbox (fun k => pbox (fun j => list (T k)))]: index [tRel 1],
        only the innermost variable [tRel 0] is admitted);
      - the index type differs from the binder type: [lbox] =
        [lbox (P : list nat -> Type0) := lb (l : list nat) (p : P l)] and
        [node (b : lbox (fun k : list nat => list (T k)))] (the binder
        [k : list nat] is used at the index type [nat]; the source is
        ill-typed, the gate must refuse it).
      [r10_C3a] (no inner container) keeps its verdicts. *)
  Definition r27_lbox_name : kername := (MPfile [], "lbox").
  Definition r27_lnat := cvc_list nmc_nat.
  Definition r27_lbox_param := {| nb_name := nm_name; nb_sort := Sort.type1;
    nb_type := tProd nm_name Sort.type0 Sort.type1 r27_lnat (tSort Sort.type0) |}.
  Definition r27_lbox_view :=
   {| nbv_name := "lbox"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
      nbv_elimination := IntoAny; nbv_relevance := Relevant;
      nbv_constructors := [("lb", ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant r27_lnat)
        (ncv_argument nm_name Sort.type0 Sort.type0
          (nfv_constant (tApp nm_name Sort.type0 Sort.type1 r27_lnat (tSort Sort.type0) (tRel 1) (tRel 0)))
          (ncv_result [tRel 2])))] |}.
  Definition r27_lbox_block := nested_declaration_block r27_lbox_name Monomorphic_ctx [r27_lbox_param] [r27_lbox_view] [].
  Definition r27_env := (r27_lbox_name, InductiveDecl r27_lbox_block) :: r10_env.
  Definition r27_n md := mvp_env_okb_n [] ((nm_source, InductiveDecl md) :: r10_env).
  Definition r27_n_r25 md := mvp_env_okb_n_r25 [] ((nm_source, InductiveDecl md) :: r10_env).
  Definition r27_C3_blk lam := kidx_block (idx_arg (nfv_constant lam) (ncv_result [idx_succ idx_zero])).
  Definition r27_C3_succ := r27_C3_blk (kidx_pbox (r9_lam (cvc_list (kidx_at (idx_succ (tRel 0)))))).
  Definition r27_C3_two := r27_C3_blk (kidx_pbox (r9_lam (kidx_pbox (r9_lam (cvc_list (kidx_at (tRel 1))))))).
  Definition r27_C3_ty := r27_C3_blk (tInd (mkInd r27_lbox_name 0) []
    [tLambda nm_name Sort.type0 Sort.type1 r27_lnat (tSort Sort.type0) (cvc_list (kidx_at (tRel 0)))]).
  Example r27_C3_accepted : r27_n r10_C3 = true /\ r27_n_r25 r10_C3 = false
    /\ mvp_nested_fc_okb [] r10_env nm_source r10_C3 = true
    /\ r10_verdicts r27_C3_succ = (false, false, true) /\ r27_n_r25 r27_C3_succ = false.
  Proof. repeat split; vm_compute; reflexivity. Qed.
  Example r27_C3_neighbours_refused :
    r10_verdicts r27_C3_two = (false, false, false)
    /\ mvp_env_okb_n [] ((nm_source, InductiveDecl r27_C3_ty) :: r27_env) = false
    /\ mvp_env_okb_x ((nm_source, InductiveDecl r27_C3_ty) :: r27_env) = false
    /\ r10_verdicts r10_C3a = (true, true, true).
  Proof. repeat split; vm_compute; reflexivity. Qed.


  (** ** Run 12 (D): dependent containers.  A key argument is checked
      against the parameter type instantiated by the earlier arguments
      ([mvp_dargs_capb]); that type must be closed and block-free, so an
      earlier argument occurring in a later parameter type is a closed
      argument ([mvp_dsafe_argb]).  [m_sigT (A : Type0) (P : A -> Type0)]. *)
  Definition r12_t0 := Sort.type0. Definition r12_t1 := Sort.type1.
  Definition r12_prod_name : kername := (MPfile [], "m_prod").
  Definition r12_sig_name : kername := (MPfile [], "m_sigT").
  Definition r12_P0 := {| nb_name := nm_name; nb_sort := r12_t1; nb_type := tSort r12_t0 |}.
  Definition r12_prod_block := nested_declaration_block r12_prod_name Monomorphic_ctx [r12_P0; r12_P0]
    [{| nbv_name := "prod"; nbv_captures := []; nbv_indices := []; nbv_sort := r12_t0;
        nbv_elimination := IntoAny; nbv_relevance := Relevant;
        nbv_constructors := [("pair", ncv_argument nm_name r12_t0 r12_t0 (nfv_constant (tRel 1))
          (ncv_argument nm_name r12_t0 r12_t0 (nfv_constant (tRel 1)) (ncv_result [tRel 3; tRel 2])))] |}] [].
  Definition r12_PP := {| nb_name := nm_name; nb_sort := r12_t1;
    nb_type := tProd nm_name r12_t0 r12_t1 (tRel 0) (tSort r12_t0) |}.
  Definition r12_sig_block := nested_declaration_block r12_sig_name Monomorphic_ctx [r12_P0; r12_PP]
    [{| nbv_name := "sigT"; nbv_captures := []; nbv_indices := []; nbv_sort := r12_t0;
        nbv_elimination := IntoAny; nbv_relevance := Relevant;
        nbv_constructors := [("existT", ncv_argument nm_name r12_t0 r12_t0 (nfv_constant (tRel 1))
          (ncv_argument nm_name r12_t0 r12_t0
             (nfv_constant (tApp nm_name r12_t0 r12_t1 (tRel 2) (tSort r12_t0) (tRel 1) (tRel 0)))
             (ncv_result [tRel 3; tRel 2])))] |}] [].
  Definition r12_env := (r12_sig_name, InductiveDecl r12_sig_block) :: (r12_prod_name, InductiveDecl r12_prod_block) :: pbox_env.
  Definition r12_prodt a b := tInd (mkInd r12_prod_name 0) [] [a; b].
  Definition r12_sigt a p := tInd (mkInd r12_sig_name 0) [] [a; p].
  Definition r12_T := tInd (mkInd nm_source 0) [] [].
  Definition r12_lam b := tLambda nm_name r12_t0 r12_t1 nmc_nat (tSort r12_t0) b.
  Definition r12_view nm ctors := {| nbv_name := nm; nbv_captures := []; nbv_indices := []; nbv_sort := r12_t0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant; nbv_constructors := ctors |}.
  Definition r12_arg F rest := ncv_argument nm_name r12_t0 r12_t0 F rest.
  Definition r12_blk F := nested_declaration_block nm_source Monomorphic_ctx []
    [r12_view "T" [("leaf", ncv_result []); ("node", r12_arg (nfv_constant F) (ncv_result []))]] [].
  Definition r12_verdicts md :=
    (mvp_block_okb_x r12_env nm_source md, mvp_env_okb_x ((nm_source, InductiveDecl md) :: r12_env),
     mvp_env_okb_n [] ((nm_source, InductiveDecl md) :: r12_env)).
  Definition r12_tg := mvp_target_name r12_env nm_source.
  Definition r12_compile md := mvp_compile r12_env nm_source r12_tg md.
  Example r12_env_ok : mvp_env_okb r12_env = true.
  Proof. vm_compute; reflexivity. Qed.
  (** [node (s : m_sigT nat (fun _ => T))] and its hand un-nested block. *)
  Definition r12_D1 := r12_blk (r12_sigt nmc_nat (r12_lam r12_T)).
  Definition r12_D1_hand := nested_declaration_block nm_source Monomorphic_ctx []
    [r12_view "T" [("leaf", ncv_result []); ("node", r12_arg (nfv_recursive 1 []) (ncv_result []))];
     r12_view "S" [("existT", r12_arg (nfv_constant nmc_nat) (r12_arg (nfv_recursive 0 []) (ncv_result [])))]] [].
  Example r12_D1_accepted : r12_verdicts r12_D1 = (true, true, true)
    /\ r12_verdicts r12_D1_hand = (true, true, true)
    /\ eqb (r9_shape (r12_compile r12_D1)) (r9_shape (r12_compile r12_D1_hand)) = true.
  Proof. repeat split; vm_compute; reflexivity. Qed.
  (** A dependent container inside another container: [m_prod nat (m_sigT
      nat (fun _ => T))]; the inner copy comes first in the target. *)
  Definition r12_D2 := r12_blk (r12_prodt nmc_nat (r12_sigt nmc_nat (r12_lam r12_T))).
  Definition r12_D2_hand := nested_declaration_block nm_source Monomorphic_ctx []
    [r12_view "T" [("leaf", ncv_result []); ("node", r12_arg (nfv_recursive 2 []) (ncv_result []))];
     r12_view "S" [("existT", r12_arg (nfv_constant nmc_nat) (r12_arg (nfv_recursive 0 []) (ncv_result [])))];
     r12_view "P" [("pair", r12_arg (nfv_constant nmc_nat) (r12_arg (nfv_recursive 1 []) (ncv_result [])))]] [].
  Example r12_D2_accepted : r12_verdicts r12_D2 = (true, true, true)
    /\ r12_verdicts r12_D2_hand = (true, true, true)
    /\ eqb (r9_shape (r12_compile r12_D2)) (r9_shape (r12_compile r12_D2_hand)) = true
    /\ r12_verdicts (r12_blk (cvc_list (r12_sigt nmc_nat (r12_lam r12_T)))) = (true, true, true)
    /\ r12_verdicts (r12_blk (r12_sigt nmc_nat (r12_lam (cvc_list r12_T)))) = (true, true, true).
  Proof. repeat split; vm_compute; reflexivity. Qed.
  (** Refused neighbours: the first argument mentions the block and occurs
      in the type of the second parameter. *)
  Example r12_D_refused :
    r12_verdicts (r12_blk (r12_sigt r12_T (r12_lam r12_T))) = (false, false, false)
    /\ r12_verdicts (r12_blk (r12_sigt (cvc_list r12_T) (r12_lam nmc_nat))) = (false, false, false).
  Proof. repeat split; vm_compute; reflexivity. Qed.

  (** *** Run 13: lifted container fields (U), the lift-dropping arm

      A field [tUp s s' X] whose body [X] is a container occurrence that
      mentions the block is compiled as the field [X] at sort [s]: the
      strip pass runs after the normalizing pass and before the cap gate.
      Verdicts: (block_okb_x, norm arm, strip arm, env_okb_x, env_okb_n). *)
  Definition r13_blk bs fs F := nested_declaration_block nm_source Monomorphic_ctx []
    [{| nbv_name := "T"; nbv_captures := []; nbv_indices := []; nbv_sort := bs;
        nbv_elimination := IntoAny; nbv_relevance := Relevant;
        nbv_constructors := [("leaf", ncv_result []);
          ("node", ncv_argument nm_name fs fs (nfv_constant F) (ncv_result []))] |}] [].
  Definition r13_verdicts md :=
    (mvp_block_okb_x pbox_env nm_source md, mvp_nested_norm_okb [] pbox_env nm_source md,
     mvp_nested_strip_okb [] pbox_env nm_source md,
     mvp_env_okb_x ((nm_source, InductiveDecl md) :: pbox_env),
     mvp_env_okb_n [] ((nm_source, InductiveDecl md) :: pbox_env)).
  Definition r13_X := cvc_list (kidx_pbox (r12_lam r12_T)).
  Definition r13_strip md := match mvp_norm_block (mvp_norm_lk pbox_env nm_source md) [] nm_source md with
    | Some md1 => mvp_strip_block nm_source md1 | None => None end.

  (** The hand un-nested block, accepted by every arm. *)
  Example r13_hand : r13_verdicts (r13_blk r12_t0 r12_t0 r13_X) = (true, true, true, true, true).
  Proof. vm_compute. reflexivity. Qed.

  (** The lifted field, accepted by the strip arm only; the stripped block
      is the hand un-nested block, syntactically. *)
  Example r13_U_typed : r13_verdicts (r13_blk r12_t0 r12_t0 (tUp r12_t0 r12_t0 r13_X)) = (false, false, true, false, true)
    /\ r13_strip (r13_blk r12_t0 r12_t0 (tUp r12_t0 r12_t0 r13_X)) = Some (r13_blk r12_t0 r12_t0 r13_X).
  Proof. split; vm_compute; reflexivity. Qed.

  (** The requested shape [tUp type0 type1 X] as a field at [type1]: in a
      [type0] block the gate accepts (the block itself fails constructor
      smallness, so the theorems do not apply to it); in a [type1] block the
      container argument is at the wrong sort and the cap gate refuses. *)
  Example r13_U_requested :
    r13_verdicts (r13_blk r12_t0 r12_t1 (tUp r12_t0 r12_t1 r13_X)) = (false, false, true, false, true)
    /\ r13_verdicts (r13_blk r12_t1 r12_t1 (tUp r12_t0 r12_t1 r13_X)) = (false, false, false, false, false).
  Proof. split; vm_compute; reflexivity. Qed.

  (** Refused neighbours: a lift around the block itself, around a
      non-container mentioning the block, from a propositional sort, and a
      field sort other than the lift target. *)
  Example r13_refused :
    r13_verdicts (r13_blk r12_t0 r12_t0 (tUp r12_t0 r12_t0 r12_T)) = (false, false, false, false, false)
    /\ r13_verdicts (r13_blk r12_t0 r12_t0 (tUp r12_t0 r12_t0 (tProd nm_name r12_t0 r12_t0 nmc_nat r12_T)))
       = (false, false, false, false, false)
    /\ r13_verdicts (r13_blk r12_t0 r12_t0 (tUp Sort.sProp r12_t0 r13_X)) = (false, false, false, false, false)
    /\ r13_verdicts (r13_blk r12_t0 r12_t1 (tUp r12_t0 r12_t0 r13_X)) = (false, false, false, false, false).
  Proof. repeat split; vm_compute; reflexivity. Qed.

  (** M1 (run 11 stage 3 spec): a β-redex field whose normal form is
      [tUp (prod nat (sigT nat (fun _ => T)))] (lift at equal sorts, the
      typed form, see [r13_U_requested]).  Normalized by the certificate,
      then the lift is dropped: accepted by the strip arm only. *)
  Definition r13_M1_nf := r12_prodt nmc_nat (r12_sigt nmc_nat (r12_lam r12_T)).
  Definition r13_M1_red := tApp nm_name r12_t1 r12_t1 (tSort r12_t0) (tSort r12_t0)
    (tLambda nm_name r12_t1 r12_t1 (tSort r12_t0) (tSort r12_t0) (tUp r12_t0 r12_t0 (r12_prodt nmc_nat (tRel 0))))
    (r12_sigt nmc_nat (r12_lam r12_T)).
  Definition r13_verdicts_M ncs md :=
    (mvp_block_okb_x r12_env nm_source md, mvp_nested_norm_okb ncs r12_env nm_source md,
     mvp_nested_strip_okb ncs r12_env nm_source md,
     mvp_env_okb_x ((nm_source, InductiveDecl md) :: r12_env),
     mvp_env_okb_n ncs ((nm_source, InductiveDecl md) :: r12_env)).
  Example r13_M1 :
    r13_verdicts_M [(r13_M1_red, nc_beta)] (r13_blk r12_t0 r12_t0 r13_M1_red) = (false, false, true, false, true)
    /\ r13_verdicts_M [] (r13_blk r12_t0 r12_t0 (tUp r12_t0 r12_t0 r13_M1_nf)) = (false, false, true, false, true)
    /\ r13_verdicts_M [] (r13_blk r12_t0 r12_t0 r13_M1_nf) = (true, true, true, true, true)
    /\ r13_verdicts_M [] (r13_blk r12_t0 r12_t0 r13_M1_red) = (false, false, false, false, false).
  Proof. repeat split; vm_compute; reflexivity. Qed.

  (** Run 14 (X): closed copy-field arguments.  [zbox (P : nat -> Type0) := zb : P O -> zbox P]
      applies its parameter to the constructor [O]; the source [T := leaf | node (zbox (fun _ => T))]
      gets the copy field [(fun _ => T) O], a beta-field whose argument is closed.  The old
      [mvp_beta_key_okb_r13] (no [xok]) rejects it; the closed-argument oracle [mvp_xokb]
      accepts it, and the whole gate then passes. *)
  Definition r14_zbox_name : kername := (MPfile [], "zbox").
  Definition r14_zbox_view :=
   {| nbv_name := "zbox"; nbv_captures := []; nbv_indices := []; nbv_sort := r12_t0;
      nbv_elimination := IntoAny; nbv_relevance := Relevant;
      nbv_constructors := [("zb", ncv_argument nm_name r12_t0 r12_t0
          (nfv_constant (tApp nm_name r12_t0 r12_t1 nmc_nat (tSort r12_t0) (tRel 0)
             (tConstruct (mkInd nmc_nat_name 0) 0 [] [])))
          (ncv_result [tRel 1]))] |}.
  Definition r14_zbox_block := nested_declaration_block r14_zbox_name Monomorphic_ctx [pbox_param] [r14_zbox_view] [].
  Definition r14_envZ := (r14_zbox_name, InductiveDecl r14_zbox_block) :: nmc_mix_env.
  Definition r14_T := tInd (mkInd nm_source 0) [] [].
  Definition r14_blk F := nested_declaration_block nm_source Monomorphic_ctx []
    [{| nbv_name := "T"; nbv_captures := []; nbv_indices := []; nbv_sort := r12_t0;
      nbv_elimination := IntoAny; nbv_relevance := Relevant;
      nbv_constructors := [("leaf", ncv_result []);
        ("node", ncv_argument nm_name r12_t0 r12_t0 (nfv_constant F) (ncv_result []))] |}] [].
  Definition r14_zt k := tInd (mkInd r14_zbox_name 0) [] [k].
  Definition r14_M2b := r14_blk (r14_zt (tLambda nm_name r12_t0 r12_t1 nmc_nat (tSort r12_t0) r14_T)).
  Definition r14_tg := mvp_target_name r14_envZ nm_source.
  Definition r14_k0 : mvp_key := hd (r14_zbox_name, [], []) (mvp_keys r14_envZ nm_source r14_tg r14_M2b).
  Definition r14_caps := mvp_key_caps r14_envZ nm_source r14_tg r14_M2b r14_k0.
  Definition r14_alt := mvp_beta_alt None r14_envZ r14_tg r14_M2b nm_source r14_caps r14_k0 r14_zbox_block.
  Example r14_X_key :
    (mvp_beta_key_okb_r13 None r14_envZ r14_tg r14_M2b r14_alt (Some []) #|r14_caps| (mvp_cap_doms r14_caps) r14_k0 r14_zbox_block,
     mvp_beta_key_okb None r14_envZ r14_tg r14_M2b r14_alt (Some []) #|r14_caps| (mvp_cap_doms r14_caps) r14_k0 r14_zbox_block)
    = (false, true).
  Proof. vm_compute; reflexivity. Qed.
  Example r14_X_M2beta :
    (mvp_env_okb r14_envZ, mvp_block_okb_x r14_envZ nm_source r14_M2b,
     mvp_env_okb_x ((nm_source, InductiveDecl r14_M2b) :: r14_envZ),
     mvp_env_okb_n [] ((nm_source, InductiveDecl r14_M2b) :: r14_envZ)) = (true, true, true, true).
  Proof. vm_compute; reflexivity. Qed.

  (** Run 15 (K'): the opaque key [fun j => match j with O => T | S _ => nat end]
      passes the capture check through the hole arm ([mvp_hole_arg_mb],
      typed by [mvp_check_x]); the old check refuses it. The copy-validity
      conjunct still fails (the copy field [key' O] needs iota, decision 3). *)
  Definition r15_jcase := tCase (mk_case_info (mkInd nmc_nat_name 0) 0 Relevant)
    {| puinst := []; psort := r12_t1; pparams := []; pindices := [];
       pcontext := [vass nm_name r12_t0 nmc_nat]; preturn := tSort r12_t0 |}
    (tRel 0) [{| bcontext := []; bbody := r14_T |}; {| bcontext := [vass nm_name r12_t0 nmc_nat]; bbody := nmc_nat |}].
  Definition r15_M2 := r14_blk (r14_zt (tLambda nm_name r12_t0 r12_t1 nmc_nat (tSort r12_t0) r15_jcase)).
  Definition r15_k0 : mvp_key := hd (r14_zbox_name, [], []) (mvp_keys r14_envZ nm_source r14_tg r15_M2).
  Definition r15_caps := mvp_key_caps r14_envZ nm_source r14_tg r15_M2 r15_k0.
  Example r15_K_M2 :
    (forallb2 (fun a p => mvp_arg_r14_capb None r14_envZ r14_tg r15_M2 nm_source r15_caps r15_k0.1.2 a p)
       r15_k0.2 (List.rev r14_zbox_block.(ind_params)),
     mvp_args_capb None r14_envZ r14_tg r15_M2 nm_source r15_caps r15_k0 r14_zbox_block,
     mvp_copy_capb r14_envZ nm_source r14_tg r15_M2,
     mvp_copies_validb r14_envZ nm_source r14_tg r15_M2) = (false, true, true, false).
  Proof. vm_compute; reflexivity. Qed.

  (** Run 16: the copy-field table arm of [mvp_env_okb_n].  The single
      container field [f O] of [zbox], specialised at the key, is
      [(fun j => match j with O => T | S _ => nat end) O]; [mvp_beta] does not
      reduce it ([None]), the table entry [nc_seq nc_beta nc_iota] reduces it
      to the target occurrence.  Accepted with the entry, refused without. *)
  Definition r16_fld : term :=
    match r14_zbox_block.(ind_bodies) with
    | b :: _ => match b.(ind_ctors) with
      | c :: _ => match c.(cstr_args) with d :: _ => d.(decl_type) | [] => tRel 0 end
      | [] => tRel 0 end
    | [] => tRel 0 end.
  Definition r16_sfld := subst (List.rev r15_k0.2) 0 (subst_instance r15_k0.1.2 r16_fld).
  Definition r16_ncs : list (term × mvp_nc) := [(r16_sfld, nc_seq nc_beta nc_iota)].
  Example r16_M2_tbl :
    (mvp_beta r14_tg r16_sfld,
     mvp_nested_tbl_okb r16_ncs r14_envZ nm_source r15_M2,
     mvp_nested_tbl_okb [] r14_envZ nm_source r15_M2,
     mvp_block_okb_n_r15 r16_ncs r14_envZ nm_source r15_M2,
     mvp_block_okb_n_r15 [] r14_envZ nm_source r15_M2) = (None, true, false, false, false).
  Proof. vm_compute; reflexivity. Qed.
  Example r16_M2_env :
    (mvp_env_okb_n r16_ncs ((nm_source, InductiveDecl r15_M2) :: r14_envZ),
     mvp_env_okb_n [] ((nm_source, InductiveDecl r15_M2) :: r14_envZ),
     mvp_env_okb_n r16_ncs r14_envZ) = (true, false, true).
  Proof. vm_compute; reflexivity. Qed.

  (** *** Run 17 (M3a): the copy-field table replayed under earlier fields

      The container [zall (A : Type0) (P : A -> Type0) : list A -> Type0]
      has the dependent constructor field [P a] (open in the earlier field
      [a : A]).  The block [T := leaf | node (l : list nat)
      (v : zall nat (fun d => odt (fun _ => T) 0 d) l)], with the constant
      [odt := fun P k d => P k], specialises it to
      [(fun d => odt (fun _ => T) 0 d) a]: [mvp_beta] leaves it alone, the
      table entry [r17_cert] reduces it to the target occurrence, and the
      replay runs under the hole and the closed domain [nat] of [a].  The run
      16 per-table replay (closed terms only) refuses it. *)
  Definition r17_t0 := Sort.type0. Definition r17_t1 := Sort.type1.
  Definition r17_zero := tConstruct (mkInd nmc_nat_name 0) 0 [] [].
  Definition r17_natT := tProd nm_name r17_t0 r17_t1 nmc_nat (tSort r17_t0).
  Definition r17_sN := Sort.sort_of_product r17_t0 r17_t1.
  Definition r17_sN2 := Sort.sort_of_product r17_t0 r17_sN.
  Definition r17_nat2T := tProd nm_name r17_t0 r17_sN nmc_nat r17_natT.
  Definition r17_zall_name : kername := (MPfile [], "zall").
  Definition r17_lst t := tInd (mkInd nmc_list_name 0) [] [t].
  Definition r17_lnil t := tConstruct (mkInd nmc_list_name 0) 0 [] [t].
  Definition r17_lcons t a l := tConstruct (mkInd nmc_list_name 0) 1 [] [t; a; l].
  Definition r17_arg := ncv_argument nm_name r17_t0 r17_t0.
  Definition r17_zall_view :=
   {| nbv_name := "zall"; nbv_captures := [];
      nbv_indices := [{| nb_name := nm_name; nb_sort := r17_t0; nb_type := r17_lst (tRel 1) |}];
      nbv_sort := r17_t0; nbv_elimination := IntoAny; nbv_relevance := Relevant;
      nbv_constructors := [("znil", ncv_result [tRel 1; tRel 0; r17_lnil (tRel 1)]);
        ("zcons", r17_arg (nfv_constant (tRel 1))
          (r17_arg (nfv_constant (tApp nm_name r17_t0 r17_t1 (tRel 2) (tSort r17_t0) (tRel 1) (tRel 0)))
          (r17_arg (nfv_constant (r17_lst (tRel 3)))
            (r17_arg (nfv_recursive 0 [tRel 4; tRel 3; tRel 0])
              (ncv_result [tRel 5; tRel 4; r17_lcons (tRel 5) (tRel 3) (tRel 1)])))))] |}.
  Definition r17_zP := {| nb_name := nm_name; nb_sort := r17_t1; nb_type := tProd nm_name r17_t0 r17_t1 (tRel 0) (tSort r17_t0) |}.
  Definition r17_zall_block := nested_declaration_block r17_zall_name Monomorphic_ctx [nmd_parameter; r17_zP] [r17_zall_view] [].
  Definition r17_odt_name : kername := (MPfile [], "odt").
  Definition r17_odt_body := tLambda nm_name r17_sN r17_sN2 r17_natT r17_nat2T (tLambda nm_name r17_t0 r17_sN nmc_nat r17_natT
    (tLambda nm_name r17_t0 r17_t1 nmc_nat (tSort r17_t0) (tApp nm_name r17_t0 r17_t1 nmc_nat (tSort r17_t0) (tRel 2) (tRel 1)))).
  Definition r17_odt_ty := tProd nm_name r17_sN r17_sN2 r17_natT r17_nat2T.
  Definition r17_odt_decl := ConstantDecl {| cst_type := r17_odt_ty; cst_body := Some r17_odt_body;
    cst_universes := Monomorphic_ctx; cst_relevance := Relevant; cst_quot := None ; cst_height := 0 ; cst_abbrev := false; cst_opaque := false |}.
  Definition r17_env := (r17_zall_name, InductiveDecl r17_zall_block) :: (r17_odt_name, r17_odt_decl) :: nmc_mix_env.
  Definition r17_okey F k := tLambda nm_name r17_t0 r17_t1 nmc_nat (tSort r17_t0)
    (tApp nm_name r17_t0 r17_t1 nmc_nat (tSort r17_t0)
      (tApp nm_name r17_t0 r17_sN nmc_nat r17_natT (tApp nm_name r17_sN r17_sN2 r17_natT r17_nat2T (tConst r17_odt_name []) F) k) (tRel 0)).
  Definition r17_zallT k l := tInd (mkInd r17_zall_name 0) [] [nmc_nat; k; l].
  Definition r17_blk key ps res := nested_declaration_block nm_source Monomorphic_ctx ps
    [{| nbv_name := "T"; nbv_captures := []; nbv_indices := []; nbv_sort := r17_t0;
      nbv_elimination := IntoAny; nbv_relevance := Relevant;
      nbv_constructors := [("leaf", ncv_result res);
        ("node", r17_arg (nfv_constant (r17_lst nmc_nat)) (r17_arg (nfv_constant (r17_zallT key (tRel 0))) (ncv_result (map (lift0 2) res))))] |}] [].
  Definition r17_M3a := r17_blk (r17_okey (tLambda nm_name r17_t0 r17_t1 nmc_nat (tSort r17_t0) (tInd (mkInd nm_source 0) [] [])) r17_zero) [] [].
  (** M3b (key open in the block parameter [n]), probed for the next stage. *)
  Definition r17_M3b := r17_blk (r17_okey (tLambda nm_name r17_t0 r17_t1 nmc_nat (tSort r17_t0) (tInd (mkInd nm_source 0) [] [tRel 3])) (tRel 2))
    [idx_nat_binder] [tRel 0].
  Definition r17_tg := mvp_target_name r17_env nm_source.
  Definition r17_key md : mvp_key := hd (r17_zall_name, [], []) (mvp_keys r17_env nm_source r17_tg md).
  Definition r17_sf (k : mvp_key) := subst (List.rev k.2) 1
    (subst_instance k.1.2 (tApp nm_name r17_t0 r17_t1 (tRel 2) (tSort r17_t0) (tRel 1) (tRel 0))).
  Definition r17_cert := nc_seq nc_beta (nc_seq (nc_fun (nc_fun (nc_fun nc_delta)))
    (nc_seq (nc_fun (nc_fun nc_beta)) (nc_seq (nc_fun nc_beta) (nc_seq nc_beta nc_beta)))).
  Definition r17_ncs := [(r17_sf (r17_key r17_M3a), r17_cert)].
  Definition r17_ft ncs := {| mvp_ftl := ncs ; mvp_ftx := false |}.

  (** The per-field replay accepts the field the run 16 replay refuses. *)
  Example r17_M3a_tbl :
    (mvp_beta r17_tg (r17_sf (r17_key r17_M3a)),
     mvp_tbl_fok (ft := r17_ft r17_ncs) r17_env r17_tg r17_M3a nm_source,
     mvp_tbl_okb (ft := r17_ft r17_ncs) r17_env r17_tg r17_M3a,
     mvp_nested_tbl_okb r17_ncs r17_env nm_source r17_M3a,
     mvp_nested_tbl_okb [] r17_env nm_source r17_M3a,
     mvp_nested_tbl_okb_r16 r17_ncs r17_env nm_source r17_M3a) = (None, true, false, true, false, false).
  Proof. vm_compute; reflexivity. Qed.

  (** Accepted with the entry, refused without it or under the run 16 gate;
      the environment below is accepted; a wrong certificate is refused. *)
  Example r17_M3a_env :
    (mvp_env_okb_n r17_ncs ((nm_source, InductiveDecl r17_M3a) :: r17_env),
     mvp_env_okb_n [] ((nm_source, InductiveDecl r17_M3a) :: r17_env),
     mvp_env_okb_n_r16 r17_ncs ((nm_source, InductiveDecl r17_M3a) :: r17_env),
     mvp_env_okb_n r17_ncs r17_env,
     mvp_env_okb_n [(r17_sf (r17_key r17_M3a), nc_seq nc_beta nc_beta)] ((nm_source, InductiveDecl r17_M3a) :: r17_env))
    = (true, false, false, true, false).
  Proof. vm_compute; reflexivity. Qed.

  (** Neighbours: the run 16 target is unchanged under both gates. *)
  Example r17_neighbours :
    (mvp_env_okb_n_r16 r16_ncs ((nm_source, InductiveDecl r15_M2) :: r14_envZ),
     mvp_env_okb_n r16_ncs ((nm_source, InductiveDecl r15_M2) :: r14_envZ)) = (true, true).
  Proof. vm_compute; reflexivity. Qed.

  (** Run 17 (M3b, stage 1): the parameter-open opaque key recogniser
      ([mvp_opq_arg_p]) finds the key of [r17_M3b] and the field check
      passes. *)
  Example r17_M3b_keys :
    (#|mvp_keys r17_env nm_source r17_tg r17_M3b|, mvp_fields_okb r17_env nm_source r17_tg r17_M3b,
     #|mvp_keys r17_env nm_source r17_tg r17_M3a|) = (1, true, 1).
  Proof. vm_compute; reflexivity. Qed.

  (** Run 18 (M3b, stage 2): the key open in the block parameter [n].  The
      capture check passes through the parameter-open hole arm
      ([mvp_hole_arg_p_mb]); the field table is replayed under the block
      parameters ([mvp_tbl_dpredb]).  Accepted with the entry; refused
      without it, with a wrong certificate, and under the run 16 gate. *)
  Definition r18_ncs := [(r17_sf (r17_key r17_M3b), r17_cert)].
  Definition r18_E md := (nm_source, InductiveDecl md) :: r17_env.

  Example r18_M3b_tbl :
    (mvp_beta r17_tg (r17_sf (r17_key r17_M3b)),
     mvp_tbl_fok (ft := r17_ft r18_ncs) (hxf := mvp_hx_on) r17_env r17_tg r17_M3b nm_source,
     mvp_tbl_fok (ft := r17_ft []) (hxf := mvp_hx_on) r17_env r17_tg r17_M3b nm_source,
     mvp_nested_tbl_x_okb r18_ncs r17_env nm_source r17_M3b,
     mvp_nested_tbl_x_okb [] r17_env nm_source r17_M3b) = (None, true, true, true, false).
  (* [mvp_tbl_fok] only replays the certificates present (vacuous on the
     empty table); the empty table is refused by the capture check, read in
     the last component. *)
  Proof. vm_compute; reflexivity. Qed.

  Example r18_M3b_env :
    (mvp_env_okb_n r18_ncs (r18_E r17_M3b),
     mvp_env_okb_n [] (r18_E r17_M3b),
     mvp_env_okb_n [(r17_sf (r17_key r17_M3b), nc_seq nc_beta nc_beta)] (r18_E r17_M3b),
     mvp_env_okb_n_r16 r18_ncs (r18_E r17_M3b),
     mvp_env_okb_n_r18 r18_ncs (r18_E r17_M3b),
     mvp_nested_tbl_okb r18_ncs r17_env nm_source r17_M3b) = (true, false, false, false, false, false).
  (* Run 19: the run 18 arms are reached at [mvp_hx_on] only, so the frozen
     run 18 table arm [mvp_nested_tbl_okb] (at [mvp_hx_off]) refuses M3b;
     the new arm [mvp_nested_tbl_x_okb] of [mvp_env_okb_n] accepts it. *)
  Proof. vm_compute; reflexivity. Qed.

  (** M2 and M3a are still accepted (M3a also with the M3b entry present). *)
  Example r18_previous :
    (mvp_env_okb_n r16_ncs ((nm_source, InductiveDecl r15_M2) :: r14_envZ),
     mvp_env_okb_n r17_ncs (r18_E r17_M3a),
     mvp_env_okb_n (r17_ncs ++ r18_ncs) (r18_E r17_M3a)) = (true, true, true).
  Proof. vm_compute; reflexivity. Qed.

  (** Neighbour of M3b: the key open in the earlier field [l] (instead of
      the parameter [n]) is recognised and passes the field check, but the
      table replay refuses the certificate and the block is refused. *)
  Definition r18_M3b_open := r17_blk (r17_okey (tLambda nm_name r17_t0 r17_t1 nmc_nat (tSort r17_t0) (tInd (mkInd nm_source 0) [] [tRel 3])) (tRel 1))
    [idx_nat_binder] [tRel 0].
  Example r18_M3b_neighbours :
    (#|mvp_keys r17_env nm_source r17_tg r18_M3b_open|,
     mvp_fields_okb r17_env nm_source r17_tg r18_M3b_open,
     mvp_tbl_fok (ft := r17_ft [(r17_sf (r17_key r18_M3b_open), r17_cert)]) (hxf := mvp_hx_on) r17_env r17_tg r18_M3b_open nm_source,
     mvp_nested_tbl_x_okb [(r17_sf (r17_key r18_M3b_open), r17_cert)] r17_env nm_source r18_M3b_open,
     mvp_env_okb_n [(r17_sf (r17_key r18_M3b_open), r17_cert)] (r18_E r18_M3b_open)) = (1, true, false, false, false).
  Proof. vm_compute; reflexivity. Qed.

End ModelNestedEnvTests.
