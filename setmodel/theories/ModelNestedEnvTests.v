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
    mvp_late_okb nmc_ln_env nm_source (mvp_target_name nmc_ln_env nm_source) idx_late_dep_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example idx_late_dep_rejected : mvp_nested_okb nmc_ln_env nm_source idx_late_dep_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example idx_late_dep_rejected_cap : mvp_nested_cap_okb nmc_ln_env nm_source idx_late_dep_block = false.
  Proof. vm_compute. reflexivity. Qed.
  Example idx_late_app_late_rejected :
    mvp_late_okb nmc_ln_env nm_source (mvp_target_name nmc_ln_env nm_source) idx_late_app_block = false.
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
  Example kidx_cap_lam_copy_cap_rejected : mvp_copy_capb pfbox_env nm_source (mvp_target_name pfbox_env nm_source) kidx_cap_lam_block = false.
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
  Example kidx_lam_copy_cap_rejected : mvp_copy_capb pfbox_env nm_source (mvp_target_name pfbox_env nm_source) kidx_lam_block = false.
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
  Example pbox_lam_rejected_cap : mvp_nested_cap_okb pbox_env nm_source ptree_lam_block = false.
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
End ModelNestedEnvTests.
