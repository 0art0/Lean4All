(* Distributed under the terms of the MIT license. *)
(** Actual automatic-catalog emissions are read, assembled and checked by the
    general backend. No fixture-specific typing or positivity proof is used. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedFiniteTarget NestedFiniteTargetReading
 NestedEnvironmentCatalogTests NestedRepeatedSpecializationTests NestedMutualSyntaxTests
 NestedNumberedCompilation NestedExpansionNumbering NestedMutualDeclarations
 NestedPolynomialOpeningTests NestedMutualDeclarationsTests.
From Stdlib Require Import ssreflect.
Set Default Goal Selector "!".
Section ActualOutput.
Context {cf : checker_flags} {gc : GuardChecker}.
Definition nft_main_output :=
 match nec_numbered with
 | Some f => match nested_compile_numbered_field nrs_target [] 0 nec_calls nec_bindings f with
   | Some field => Some [nrs_family 0; tProd nm_name Sort.type0 Sort.type0 field (nrs_family 0)]
   | None => None end
 | None => None end.
Definition nft_outputs := nft_main_output :: nec_emitted.
Definition nft_labels : list (ident * list ident) :=
 [("Tree",["leaf";"node"]);("RoseTree",["leaf";"node"]);("BoxRoseTree",["box"])].
Definition nft_families :=
 [{|ff_name:="Tree";ff_constructors:=[("leaf",[]);("node",[(nm_name,1)])]|};
  {|ff_name:="RoseTree";ff_constructors:=[("leaf",[(nm_name,0)]);("node",[(nm_name,2)])]|};
  {|ff_name:="BoxRoseTree";ff_constructors:=[("box",[(nm_name,1)])]|}].
Example nft_read_actual_output : read_finite_emissions nrs_target nft_labels nft_outputs = Some nft_families.
Proof. reflexivity. Qed.
Lemma nft_bounded : finite_target_bounded nft_families.
Proof. exact (proj1 (read_finite_emissions_sound _ _ _ _ nft_read_actual_output)). Qed.
Theorem nft_actual_output_checked Σ : on_inductive (lift_typing typing) Σ nrs_target (finite_target nrs_target nft_families).
Proof. apply (finite_target_checked nrs_target); exact nft_bounded. Qed.
Example nft_same_metadata : finite_target nrs_target nft_families = nrs_mutual.
Proof. reflexivity. Qed.
Example nft_no_dropped_emission : read_finite_emissions nrs_target nft_labels [nft_main_output;None;last nec_emitted None] = None.
Proof. reflexivity. Qed.
Example nft_no_dropped_constructor : name_finite_emissions [("Tree",["leaf";"node"])] [Some [nrs_family 0]] = None.
Proof. reflexivity. Qed.
Definition nft_list_main_output :=
 match npo_numbered with
 | Some f => match nested_compile_numbered_field nm_target [] 0 npo_calls npo_bindings f with
   | Some field => Some [tProd nm_name Sort.type0 Sort.type0 field (tInd (mkInd nm_target 0) [] [])]
   | None => None end
 | None => None end.
Definition nft_list_outputs := nft_list_main_output :: npo_emitted.
Definition nft_list_labels : list (ident * list ident) := [("tree",["node"]);("tree_list",["nil";"cons"])].
Definition nft_list_families :=
 [{|ff_name:="tree";ff_constructors:=[("node",[(nm_name,1)])]|};
  {|ff_name:="tree_list";ff_constructors:=[("nil",[]);("cons",[(nm_name,0);(nm_name,1)])]|}].
Example nft_read_list_output : read_finite_emissions nm_target nft_list_labels nft_list_outputs = Some nft_list_families.
Proof. reflexivity. Qed.
Example nft_list_metadata : finite_target nm_target nft_list_families = nmd_rose.
Proof. reflexivity. Qed.
Theorem nft_list_output_checked Σ : on_inductive (lift_typing typing) Σ nm_target (finite_target nm_target nft_list_families).
Proof.
 apply (finite_target_checked nm_target).
 exact (proj1 (read_finite_emissions_sound _ _ _ _ nft_read_list_output)).
Qed.
End ActualOutput.
Definition nft_good_field := tProd nm_name Sort.type0 Sort.type0 (nrs_family 0) (nrs_family 0).
Example nft_reject_out_of_range : read_finite_constructor nrs_target 1 0
 (tProd nm_name Sort.type0 Sort.type0 (nrs_family 1) (nrs_family 0)) = None.
Proof. reflexivity. Qed.
Example nft_reject_wrong_result : read_finite_constructor nrs_target 2 0 (nrs_family 1) = None.
Proof. reflexivity. Qed.
Example nft_reject_foreign_head : read_finite_constructor nrs_target 1 0
 (tProd nm_name Sort.type0 Sort.type0 nrs_tree (nrs_family 0)) = None.
Proof. reflexivity. Qed.
Example nft_reject_nonempty_instance : read_finite_constructor nrs_target 1 0
 (tInd (mkInd nrs_target 0) [Universe.zero] []) = None.
Proof. reflexivity. Qed.
Example nft_reject_residual_argument : read_finite_constructor nrs_target 1 0
 (tInd (mkInd nrs_target 0) [] [tRel 0]) = None.
Proof. reflexivity. Qed.
Example nft_reject_wrong_sort : read_finite_constructor nrs_target 1 0
 (tProd nm_name Sort.sProp Sort.type0 (nrs_family 0) (nrs_family 0)) = None.
Proof. reflexivity. Qed.
Example nft_reject_wrong_result_sort : read_finite_constructor nrs_target 1 0
 (tProd nm_name Sort.type0 Sort.sProp (nrs_family 0) (nrs_family 0)) = None.
Proof. reflexivity. Qed.
Example nft_reject_irrelevant_field : read_finite_constructor nrs_target 1 0
 (tProd {|binder_name:=nAnon;binder_relevance:=Irrelevant|} Sort.type0 Sort.type0 (nrs_family 0) (nrs_family 0)) = None.
Proof. reflexivity. Qed.
Example nft_reject_constructor_let : read_finite_constructor nrs_target 1 0
 (tLetIn nm_name Sort.type0 (nrs_family 0) (tSort Sort.type0) (nrs_family 0) (tSort Sort.type0)) = None.
Proof. reflexivity. Qed.
