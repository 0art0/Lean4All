(* Distributed under the terms of the MIT license. *)
(** Run 84: tests of the born keys up to moved (index) arguments
    ([NestedMvpBornIx.v]; not read by any gate).

    - Nonuniform container [N (A : Type0) (n : nat) := c : A -> N A (S n) -> N A n]
      under [Tree := node (n : nat) (N Tree n)]: the copy of [N Tree n]
      (capture [n]) has the field [N Tree (S n)].  Run 57: [S n] is a key
      argument, a new key per round, the closure check fails (2 entries,
      not closed).  Run 84: [S n] is target-free and mentions the copy-local
      [n], it MOVES: the born key is [N Tree #0] over the moved binder
      [nat], which is the existing key; one entry, closed.
    - Refused neighbour [N2 (A B : Type0) := c : B -> N2 A (B -> A) -> N2 A B]
      under [Tree := node (N2 Tree nat)]: the varying argument [nat -> Tree]
      mentions the target (it is recursive), it is NOT moved (no
      induction-induction): the keys still grow, not closed, as in run 57.
    - Regression: on the run 56/57 environments (Rose over Box, Rose2,
      ill-ordered, ListTree, W2, W4, W3) the run 84 table is literally the
      run 57 table. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SetModel Require Import NestedMutualSyntax NestedMutualSyntaxTests NestedMutualDeclarations
  NestedMutualDeclarationsTests NestedMutualBoxTests NestedMvpIContainer NestedMvpCompile NestedMvpTarget
  NestedRepeatedSpecializationTests NestedMvpCompileTests NestedMvpBorn ModelNestedBornTests NestedMvpBornIx.
Local Open Scope bs_scope.
#[local] Instance r84_hxf : mvp_hxf := @mvp_hkcusxwnoplcitbdergya_on config.prop_checker_flags.
Definition r84_S x := tConstruct (mkInd nmc_nat_name 0) 1 [] [x].
Definition r84_n_name : kername := (MPfile [], "N").
(* N (A : Type0) (n : nat) := c : A -> N A (S n) -> N A n *)
Definition r84_n_block := nested_declaration_block r84_n_name Monomorphic_ctx [nmd_parameter; r57_nat_param]
  [r57_view "N" [("c", ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant (tRel 1))
     (ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant (tInd (mkInd r84_n_name 0) [] [tRel 2; r84_S (tRel 1)]))
       (ncv_result [tRel 4; tRel 3])))]] [].
Definition r84_E := (r84_n_name, InductiveDecl r84_n_block) :: r57_E.
(* Tree := node (n : nat) (N Tree n) *)
Definition r84_tree := nested_declaration_block nm_source Monomorphic_ctx []
  [r57_view "Tree" [("node", ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant nmc_nat)
     (ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant (tInd (mkInd r84_n_name 0) [] [nrs_tree; tRel 0])) (ncv_result [])))]] [].
Definition r84_n2_name : kername := (MPfile [], "N2").
(* N2 (A B : Type0) := c : B -> N2 A (B -> A) -> N2 A B : the moved candidate (B -> A) mentions the target once A := Tree *)
Definition r84_n2_block := nested_declaration_block r84_n2_name Monomorphic_ctx [nmd_parameter; nmd_parameter]
  [r57_view "N2" [("c", ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant (tRel 0))
     (ncv_argument nm_name Sort.type0 Sort.type0
        (nfv_constant (tInd (mkInd r84_n2_name 0) [] [tRel 2; tProd nm_name Sort.type0 Sort.type0 (tRel 1) (tRel 3)]))
       (ncv_result [tRel 4; tRel 3])))]] [].
Definition r84_E2 := (r84_n2_name, InductiveDecl r84_n2_block) :: r57_E.
(* Tree := node (N2 Tree nat) *)
Definition r84_tree2 := nested_declaration_block nm_source Monomorphic_ctx []
  [r57_view "Tree" [("node", ncv_argument nm_name Sort.type0 Sort.type0
     (nfv_constant (tInd (mkInd r84_n2_name 0) [] [nrs_tree; nmc_nat])) (ncv_result []))]] [].
Definition r84_line (E : global_declarations) (md : mutual_inductive_body) :=
  let To := mvp_btab_born E nm_source nmb_target md in
  let Tn := mvp_btab_bix E nm_source nmb_target md in
  (#|To|, mvp_born_closedb E nmb_target md To, #|Tn|, mvp_bix_closedb E nmb_target md Tn,
   map (fun e : mvp_key * list nested_binder => (e.1.1.1.2, #|e.2|)) Tn).

Definition r84_expected :=
  [(2, false, 1, true, [("N", 1)]); (2, false, 2, false, [("N2", 0); ("N2", 0)])].

Example r84_bix_nonuniform : map (fun x => r84_line x.1 x.2) [(r84_E, r84_tree); (r84_E2, r84_tree2)] = r84_expected.
Proof. vm_cast_no_check (@eq_refl _ r84_expected). Qed.

(** The run 84 table is the run 57 table on every earlier test (keys and
    capture telescopes; binders compared by name-free type and sort). *)
Definition r84_tab_view (T : mvp_btab) :=
  map (fun e : mvp_key * list nested_binder => (e.1, map (fun nb => (nb.(nb_type), nb.(nb_sort))) e.2)) T.
Example r84_bix_regression :
  forallb (fun x => r84_tab_view (mvp_btab_bix x.1 nm_source nmb_target x.2) ==
                    r84_tab_view (mvp_btab_born x.1 nm_source nmb_target x.2))
    ([(r56_E1, nrs_tree_block); (r56_E2, r56_tree2_block); (r56_Ebad, r56_tree2_block);
      (nmc_list_env, nmc_listtree_block)] ++ map (fun W => (r57_E, r57_tree W)) [r57_w2_name; r57_w4_name; r57_w3_name])
  = true.
Proof. vm_cast_no_check (@eq_refl _ true). Qed.
