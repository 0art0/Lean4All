(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICNestedPositivity
  PCUICNestedPositivityTests PCUICPositivityReduction.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

(** An [All]-shaped proof container: its predicate is recursive, but the
    index is a list of data whose type is independent of that predicate. *)
Definition indexed_unit := tInd (nested_test_ind "unit") [] [].
Definition indexed_units := nested_test_list indexed_unit.
Definition indexed_nil := tConstruct (nested_test_ind "nil") 0 [] [indexed_unit].
Definition indexed_predicate_type :=
  tProd nested_test_name Sort.type0 Sort.type1 indexed_unit (tSort Sort.type0).
Definition indexed_parameters := [vass nested_test_name Sort.type1 indexed_predicate_type].
Definition indexed_ctor fields indices : constructor_body :=
  {| cstr_name := "ctor"; cstr_args := fields; cstr_indices := indices;
     cstr_type := tSort Sort.type0; cstr_arity := context_assumptions fields |}.
Definition indexed_all_nil := indexed_ctor [] [indexed_nil].
Definition indexed_all_cons := indexed_ctor
  [vass nested_test_name Sort.type0 (tInd (nested_test_ind "AllUnit") [] [tRel 3; tRel 1]);
   vass nested_test_name Sort.type0
     (tApp nested_test_name Sort.type0 Sort.type1 indexed_unit (tSort Sort.type0)
       (tRel 2) (tRel 1));
   vass nested_test_name Sort.type0 indexed_units;
   vass nested_test_name Sort.type0 indexed_unit]
  [tConstruct (nested_test_ind "cons") 0 [] [indexed_unit; tRel 3; tRel 2]].
Definition indexed_all_body_with_indices indices : one_inductive_body :=
  {| ind_name := "AllUnit";
     ind_indices := indices;
     ind_sort := Sort.type0;
     ind_type := it_mkProd_or_LetIn indexed_parameters Sort.type1
       (tProd nested_test_name Sort.type0 Sort.type1 indexed_units (tSort Sort.type0));
     ind_type_sort := Sort.type1; ind_kelim := Some IntoAny;
     ind_ctors := [indexed_all_nil; indexed_all_cons]; ind_projs := [];
     ind_relevance := Relevant |}.
Definition indexed_all_body := indexed_all_body_with_indices
  [vass nested_test_name Sort.type0 indexed_units].
Definition indexed_all_block := nested_test_block indexed_parameters indexed_all_body.
Definition indexed_recursive_predicate :=
  tLambda nested_test_name Sort.type0 Sort.type1 indexed_unit (tSort Sort.type0) nested_test_self.

Example indexed_predicate_is_independent :
  nested_indices_nonrecursive (nested_test_kn "rose") [] indexed_parameters
    [indexed_recursive_predicate] indexed_all_body = true.
Proof. vm_compute; reflexivity. Qed.

(** Substitution must also expose recursion in index domains and local
    definitions; checking only actual index values would miss these cases. *)
Example recursive_index_domain_rejected :
  nested_indices_nonrecursive (nested_test_kn "rose") [] indexed_parameters
    [indexed_recursive_predicate]
    (indexed_all_body_with_indices
      [vass nested_test_name Sort.type0
        (tApp nested_test_name Sort.type0 Sort.type1 indexed_unit (tSort Sort.type0)
          (tRel 0) (tConstruct (nested_test_ind "tt") 0 [] []))]) = false.
Proof. vm_compute; reflexivity. Qed.

Example recursive_index_definition_rejected :
  nested_indices_nonrecursive (nested_test_kn "rose") [] indexed_parameters
    [indexed_recursive_predicate]
    (indexed_all_body_with_indices
      [vdef nested_test_name Sort.type1 (tRel 0) indexed_predicate_type]) = false.
Proof. vm_compute; reflexivity. Qed.

(** The local parameter definition shifts the reference to [A]. Expand it
    before substituting [A := I], or that dependency would be missed. *)
Definition indexed_parameters_with_let :=
  [vdef nested_test_name Sort.type1 indexed_unit (tSort Sort.type0);
   vass nested_test_name Sort.type1 (tSort Sort.type0)].

Example parameter_let_does_not_hide_recursive_index :
  nested_indices_nonrecursive (nested_test_kn "rose") [] indexed_parameters_with_let
    [nested_test_self]
    (indexed_all_body_with_indices [vass nested_test_name Sort.type0 (tRel 1)]) = false.
Proof. vm_compute; reflexivity. Qed.

Example parameter_let_preserves_data_index :
  nested_indices_nonrecursive (nested_test_kn "rose") [] indexed_parameters_with_let
    [nested_test_self]
    (indexed_all_body_with_indices [vass nested_test_name Sort.type0 (tRel 0)]) = true.
Proof. vm_compute; reflexivity. Qed.

Ltac no_occurrence := vm_compute; reflexivity.
Ltac abstract_list_constructor :=
  vm_compute;
  repeat first [apply anc_product | apply anc_closed; no_occurrence |
    apply anc_recursive;
      [repeat first [apply All2_nil | apply All2_cons; [eexists; split; [apply up_reduct_red; constructor|apply up_of_refl]|]]
      |repeat constructor; no_occurrence]].
Ltac direct_rose :=
  eapply npa_recursive with (body := nested_test_outer_body);
  [reflexivity | constructor | split; reflexivity].

Section Positivity.
Context (Σ : global_env_ext).
Hypothesis declared_all : declared_inductive Σ (nested_test_ind "AllUnit")
  indexed_all_block indexed_all_body.

Example all_recursive_predicate :
  nested_positive_cstr_arg Σ (nested_test_kn "rose") nested_test_outer []
    (tInd (nested_test_ind "AllUnit") [] [indexed_recursive_predicate; indexed_nil]).
Proof.
  eapply npa_nested with (container := indexed_all_block)
    (body := indexed_all_body) (nrec := 1);
    [exact declared_all | reflexivity | exact indexed_predicate_is_independent |
     reflexivity | discriminate | reflexivity | cbn; lia | reflexivity |
     repeat constructor; no_occurrence | no_occurrence | vm_compute; reflexivity |].
  intros marker _ _ _ _ _ _.
  constructor.
  - eexists; split; [abstract_list_constructor|].
    vm_compute. apply npc_conclusion. repeat constructor; no_occurrence.
  - constructor; [|constructor].
    eexists; split; [abstract_list_constructor|].
    vm_compute.
    apply npc_product; [apply npa_closed; no_occurrence|].
    apply npc_product; [apply npa_closed; no_occurrence|].
    apply npc_product.
    + eapply npa_reduction with (reduct := nested_test_self).
      * lazymatch goal with
        | |- positivity_red ?env ?ctx ?source ?target =>
          change (positivity_reduction env ctx source target)
        end.
        eapply pos_red_step; [apply pos_beta|constructor].
      * direct_rose.
    + apply npc_product.
      * apply npa_head; [left; reflexivity|repeat constructor; no_occurrence].
      * apply npc_conclusion. repeat constructor; no_occurrence.
Qed.
End Positivity.
