(* Distributed under the terms of the MIT license. *)
(** Syntactic specialization regressions. The arity layouts are used to check
    generated fields/constructors, not claimed to be well-formed environments.
    The All example retains a capture through multiple constructor binders. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SupportedSpec NestedMutualSyntax.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Definition nm_name := mkBindAnn nAnon Relevant.
Definition nm_source : kername := (MPfile [], "nested_source").
Definition nm_target : kername := (MPfile [], "nested_mutual").
Definition nm_list : inductive := mkInd (MPfile [], "list") 0.
Definition nm_all : inductive := mkInd (MPfile [], "All") 0.
Definition nm_type := tConst (MPfile [], "type") [].
Definition nm_term := tConst (MPfile [], "term") [].
Definition nm_terms := tInd nm_list [] [nm_term].
Fixpoint nm_arity n :=
 match n with 0 => tSort Sort.type0 | S k => tProd nm_name Sort.type0 Sort.type0 nm_type (nm_arity k) end.
Definition nm_body n :=
 {| ind_name := "family"; ind_indices := repeat (vass nm_name Sort.type0 nm_type) n;
    ind_sort := Sort.type0; ind_type := nm_arity n; ind_type_sort := Sort.type1;
    ind_kelim := Some IntoAny; ind_ctors := []; ind_projs := []; ind_relevance := Relevant |}.
Definition nm_layout n :=
 {| ind_finite := Finite; ind_npars := 0; ind_npars_rec := 0; ind_params := [];
    ind_bodies := [nm_body n; nm_body n]; ind_universes := Monomorphic_ctx; ind_variance := None |}.
Definition nm_tree := tInd (mkInd nm_source 0) [] [].
Definition nm_trees := nfv_container nm_list [] [nm_tree] [] [] 0.
Definition nm_node := ncv_argument nm_name Sort.type0 Sort.type0 nm_trees (ncv_result []).
Definition nm_nil := ncv_result [].
Definition nm_cons := ncv_argument nm_name Sort.type0 Sort.type0 (nfv_recursive 0 [])
 (ncv_argument nm_name Sort.type0 Sort.type0 nm_trees (ncv_result [])).

Lemma nm_trees_valid Γ : nested_field_valid nm_source nm_target (nm_layout 0) 1 Γ nm_trees.
Proof. apply nfv_valid_container with (body := nm_body 0); try reflexivity; [discriminate|constructor]. Qed.
Lemma nm_rose_views_valid Γ :
 (nested_constructor_valid nm_source nm_target (nm_layout 0) 1 Γ nm_node *
  nested_constructor_valid nm_source nm_target (nm_layout 0) 1 Γ nm_nil *
  nested_constructor_valid nm_source nm_target (nm_layout 0) 1 Γ nm_cons)%type.
Proof.
 repeat split.
 - apply ncv_valid_argument; [apply nm_trees_valid|constructor; constructor].
 - constructor; constructor.
 - apply ncv_valid_argument.
   + apply nfv_valid_recursive with (body := nm_body 0); try reflexivity; [constructor|constructor].
   + apply ncv_valid_argument; [apply nm_trees_valid|constructor; constructor].
Qed.
Example nm_node_rewrites_nested_list :
 nested_constructor_target nm_target [] 1 0 nm_node =
 tProd nm_name Sort.type0 Sort.type0 (tInd (mkInd nm_target 1) [] []) (tInd (mkInd nm_target 0) [] []).
Proof. reflexivity. Qed.
Theorem nm_rose_mutual_positive {cf : checker_flags} {gc : GuardChecker} Σ :
 (comparison_positive_constructor (cumulSpec0 typing) Σ nm_target (nm_layout 0) 0 []
    (nested_constructor_target nm_target [] 1 0 nm_node) *
  comparison_positive_constructor (cumulSpec0 typing) Σ nm_target (nm_layout 0) 1 []
    (nested_constructor_target nm_target [] 1 1 nm_nil) *
  comparison_positive_constructor (cumulSpec0 typing) Σ nm_target (nm_layout 0) 1 []
    (nested_constructor_target nm_target [] 1 1 nm_cons))%type.
Proof.
 destruct (nm_rose_views_valid []) as [[node nil] cons]. repeat split;
 eapply nested_constructor_target_production; eassumption.
Qed.

Definition nm_predicate capture := tLambda nm_name Sort.type0 Sort.type0 nm_term (tSort sProp)
 (tInd (mkInd nm_source 0) [] [tRel 0; tRel (S capture)]).
Definition nm_all_field capture index := nfv_container nm_all [] [nm_predicate capture] [tRel capture] [tRel index] 0.
Example nm_all_retains_return_type :
 nested_field_target nm_target [] 1 (nm_all_field 1 0) = tInd (mkInd nm_target 1) [] [tRel 1; tRel 0].
Proof. reflexivity. Qed.
Example nm_all_source_captures_return_type :
 nested_field_source nm_source [] (nm_all_field 1 0) = tInd nm_all [] [nm_predicate 1; tRel 0].
Proof. reflexivity. Qed.
Definition nm_cons_value x xs := tConstruct nm_list 1 [] [nm_term; x; xs].
Definition nm_all_cons :=
 ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant nm_type)
 (ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant nm_term)
 (ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant nm_terms)
 (ncv_argument nm_name Sort.type0 Sort.type0 (nfv_recursive 0 [tRel 1; tRel 2])
 (ncv_argument nm_name Sort.type0 Sort.type0 (nm_all_field 3 1)
 (ncv_result [tRel 4; nm_cons_value (tRel 3) (tRel 2)]))))).
Lemma nm_all_cons_valid : nested_constructor_valid nm_source nm_target (nm_layout 2) 1 [] nm_all_cons.
Proof.
 repeat (apply ncv_valid_argument; [apply nfv_valid_constant; reflexivity|]).
 apply ncv_valid_argument.
 - apply nfv_valid_recursive with (body := nm_body 2); try reflexivity.
   + constructor.
   + repeat constructor.
 - apply ncv_valid_argument.
   + apply nfv_valid_container with (body := nm_body 2); try reflexivity.
     * discriminate.
     * repeat constructor.
   + constructor. repeat constructor.
Qed.
Theorem nm_all_mutual_positive {cf : checker_flags} {gc : GuardChecker} Σ :
 comparison_positive_constructor (cumulSpec0 typing) Σ nm_target (nm_layout 2) 1 []
 (nested_constructor_target nm_target [] 1 1 nm_all_cons).
Proof. eapply nested_constructor_target_production. exact nm_all_cons_valid. Qed.
Example nm_all_recursive_fields_independent :
 rec_args_ok nm_target [] (nested_constructor_fields nm_target [] 1 nm_all_cons) = true.
Proof. reflexivity. Qed.
Example nm_recursive_capture_rejected Γ : nested_retained nm_source nm_target Γ nm_tree = false.
Proof. unfold nested_retained, no_block_occ, nm_tree. cbn. reflexivity. Qed.
Example nm_capture_substitution_under_product value :
 nested_field_target nm_target [] 1
   (nested_field_subst [value] 0 (nfv_product nm_name Sort.type0 Sort.type0 nm_term (nm_all_field 1 0))) =
 tProd nm_name Sort.type0 Sort.type0 nm_term (tInd (mkInd nm_target 1) [] [lift0 1 value; tRel 0]).
Proof. reflexivity. Qed.
