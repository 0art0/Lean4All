(* Distributed under the terms of the MIT license. *)
(** Regressions for lexical copy numbering. In particular, siblings may use
    identical fresh markers, while an inner opening may refer to its ancestor. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedPositivityExpansion NestedExpansionNumbering
 NestedMutualSyntaxTests NestedMutualDeclarationsTests NestedMutualCheckingTests.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Definition nnn_outer := mkInd (MPfile [], "number_outer") 0.
Definition nnn_inner := mkInd (MPfile [], "number_inner") 0.
Definition nnn_field A B := nec_field nm_name Sort.type0 Sort.type0 A B.
Definition nnn_self marker := nnn_field (nef_active marker [] []) (nec_result []).
Definition nnn_open marker cs := nef_open nm_list [] [] marker cs.
Definition nnn_siblings := nnn_field (nnn_open nnn_outer [nnn_self nnn_outer])
 (nnn_field (nnn_open nnn_outer [nnn_self nnn_outer]) (nec_result [])).
Definition nnn_nested := nnn_field
 (nnn_open nnn_outer [nnn_field
   (nnn_open nnn_inner [nnn_field (nef_active nnn_outer [] []) (nnn_self nnn_inner)])
   (nnn_self nnn_outer)]) (nec_result []).

Definition nnn_inventory sources next :=
 match nested_number_constructors sources [] next with
 | Some (existT numbered _) => Some (map fst (nested_numbered_constructors_copies numbered))
 | None => None
 end.
Definition nnn_references sources next :=
 match nested_number_constructors sources [] next with
 | Some (existT numbered _) => Some (nested_numbered_constructors_references numbered)
 | None => None
 end.

Example nnn_sibling_indices : nnn_inventory [nnn_siblings] 7 = Some [7;8].
Proof. vm_compute. reflexivity. Qed.
Example nnn_sibling_references : nnn_references [nnn_siblings] 7 =
 Some [((nnn_outer,[]),7); ((nnn_outer,[]),8)].
Proof. vm_compute. reflexivity. Qed.
Example nnn_nested_indices : nnn_inventory [nnn_nested] 0 = Some [0;1].
Proof. vm_compute. reflexivity. Qed.
Example nnn_ancestor_references : nnn_references [nnn_nested] 0 =
 Some [((nnn_outer,[]),0); ((nnn_inner,[]),1); ((nnn_outer,[]),0)].
Proof. vm_compute. reflexivity. Qed.
Example nnn_constructor_counter : nnn_inventory [nnn_siblings;nnn_nested] 0 = Some [0;1;2;3].
Proof. vm_compute. reflexivity. Qed.
Example nnn_product_counter :
 nnn_inventory [nnn_field (nef_product nm_name Sort.type0 Sort.type0 (tSort Sort.type0)
   (nnn_open nnn_outer [nnn_self nnn_outer])) (nec_result [])] 3 = Some [3].
Proof. vm_compute. reflexivity. Qed.
Example nnn_unbound_rejected : nested_number_field (nef_active nnn_outer [] []) [] 0 = None.
Proof. reflexivity. Qed.
Example nnn_instance_mismatch_rejected :
 nested_number_field (nef_active nnn_outer (Instance.of_level_instance [Level.lzero]) [])
   [((nnn_outer,[]),0)] 1 = None.
Proof. vm_compute. reflexivity. Qed.

(** The production-checking interface does not require hand-selected trees. *)
Section Checked.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext).
Example nnn_checked_rose :
 ∑ expanded numbered,
 (All2 (fun source c => nested_container_expansion Σ nm_target nmd_rose [] []
    (mkInd nm_target source.1) (abstract_ind_instance nmd_rose) source.2.(cstr_type) c)
    (nested_block_constructor_sources nmd_rose) expanded *
  nested_constructors_numbering [] 0 expanded numbered)%type.
Proof. exact (nested_number_checked_block Σ nm_target nmd_rose (nmc_rose_checked Σ)). Qed.
End Checked.
