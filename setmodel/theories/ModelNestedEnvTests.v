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
     cst_universes := Monomorphic_ctx; cst_relevance := Relevant; cst_quot := None |}.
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
  {| cst_type := ty; cst_body := body; cst_universes := Monomorphic_ctx; cst_relevance := Relevant; cst_quot := None |}.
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
Definition ue3_s := sType (Universe.make' ue3_level).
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
    (closedu_instance 0 k.1.2, mvp_args_capb ue env tg md caps k cmd,
     mvp_ctors_allb cmd (mvp_rec_fields_okb k.1.1 cmd 0), mvp_ctors_allb cmd (mvp_rec_sorts_okb k.1.1 cmd 0),
     NestedMvpILead.mvp_copy_lead_okb true env k.1.1 cmd, NestedMvpILead.mvp_copy_indices_capb env cmd,
     NestedMvpILead.mvp_copy_indices_keyb ue env k cmd,
     mvp_beta_key_okb ue env tg md (mvp_beta_alt ue env tg md caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd).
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
  Definition e1_tr tr s T B := NestedMvpConv.mvp_conv_trb (lookup_global cva_env) NestedMvpInfer.mvp_poly_inst tr s T B.
  Example cva_traces_ok :
    (e1_tr [NestedMvpConv.cs_delta_l] Sort.type0 cva_natalias nmc_nat,
     e1_tr [NestedMvpConv.cs_delta_r] Sort.type0 nmc_nat cva_natalias,
     e1_tr [NestedMvpConv.cs_delta_l; NestedMvpConv.cs_delta_l] Sort.type0 (tConst cva_natalias2_name []) nmc_nat,
     e1_tr [NestedMvpConv.cs_delta_l] Sort.type0 (tConst cva_natalias2_name []) cva_natalias,
     e1_tr [NestedMvpConv.cs_delta_l] Sort.type1 (tConst cva_natalias1_name []) nmc_nat)
    = (true, true, true, true, true).
  Proof. vm_compute. reflexivity. Qed.
  Example cva_traces_refused :
    (e1_tr [] Sort.type0 cva_natalias nmc_nat,
     e1_tr [NestedMvpConv.cs_delta_r] Sort.type0 cva_natalias nmc_nat,
     e1_tr [NestedMvpConv.cs_delta_l; NestedMvpConv.cs_delta_l] Sort.type0 cva_natalias nmc_nat,
     e1_tr [NestedMvpConv.cs_delta_l] Sort.type0 (tConst cva_natalias1_name []) nmc_nat,
     e1_tr [NestedMvpConv.cs_delta_l] Sort.type1 cva_natalias nmc_nat,
     e1_tr [NestedMvpConv.cs_delta_l] Sort.type0 (tConst cva_natax_name []) nmc_nat,
     e1_tr [NestedMvpConv.cs_delta_l] Sort.type0 (tConst cva_listalias_name []) nmc_nat)
    = (false, false, false, false, false, false, false).
  Proof. vm_compute. reflexivity. Qed.
  (** The untrusted generator, and the table oracle (the entry point for
      externally produced traces): a wrong trace in the table is refused. *)
  Example cva_delta_gen :
    (NestedMvpConv.mvp_delta_gen cva_env (tConst cva_natalias2_name []) nmc_nat,
     NestedMvpConv.mvp_delta_gen cva_env nmc_nat cva_natalias,
     NestedMvpConv.mvp_delta_gen cva_env (tConst cva_natax_name []) nmc_nat)
    = ([NestedMvpConv.cs_delta_l; NestedMvpConv.cs_delta_l], [NestedMvpConv.cs_delta_r], []).
  Proof. vm_compute. reflexivity. Qed.
  Example cva_table :
    (NestedMvpConv.mvp_cv_table (lookup_global cva_env) NestedMvpInfer.mvp_poly_inst
       [(cva_natalias, (nmc_nat, [NestedMvpConv.cs_delta_l]))] Sort.type0 cva_natalias nmc_nat,
     NestedMvpConv.mvp_cv_table (lookup_global cva_env) NestedMvpInfer.mvp_poly_inst
       [(cva_natalias, (nmc_nat, []))] Sort.type0 cva_natalias nmc_nat,
     NestedMvpConv.mvp_cv_table (lookup_global cva_env) NestedMvpInfer.mvp_poly_inst [] Sort.type0 cva_natalias nmc_nat)
    = (true, false, false).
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
  (** Rejected: a dependent lambda telescope (not even a key shape). *)
  Example pdbox_lam_fields_rejected : mvp_fields_okb pdbox_env nm_source (mvp_target_name pdbox_env nm_source) pdtree_lam_block = false.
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
End ModelNestedEnvTests.
