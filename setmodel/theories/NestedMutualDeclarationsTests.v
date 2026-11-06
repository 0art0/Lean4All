(* Distributed under the terms of the MIT license. *)
(** Complete generated records, including common parameters and captured
    index types. These regressions certify shape/positivity, not global typing. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedMutualSyntax NestedMutualSyntaxTests NestedMutualDeclarations.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Definition nmd_tree_view :=
 {| nbv_name := "tree"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant; nbv_constructors := [("node",nm_node)] |}.
Definition nmd_list_view :=
 {| nbv_name := "tree_list"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("nil",nm_nil);("cons",nm_cons)] |}.
Definition nmd_rose := nested_declaration_block nm_target Monomorphic_ctx [] [nmd_tree_view] [nmd_list_view].
Lemma nmd_trees_valid Γ : nested_field_valid nm_source nm_target nmd_rose 1 Γ nm_trees.
Proof.
 apply nfv_valid_container with (body := nested_declaration_body nm_target [] 1 [] 1 nmd_list_view);
 try reflexivity; [discriminate|constructor].
Qed.
Lemma nmd_rose_constructor_views Γ :
 (nested_constructor_valid nm_source nm_target nmd_rose 1 Γ nm_node *
  nested_constructor_valid nm_source nm_target nmd_rose 1 Γ nm_nil *
  nested_constructor_valid nm_source nm_target nmd_rose 1 Γ nm_cons)%type.
Proof.
 repeat split.
 - apply ncv_valid_argument; [apply nmd_trees_valid|constructor; constructor].
 - constructor; constructor.
 - apply ncv_valid_argument.
   + apply nfv_valid_recursive with (body := nested_declaration_body nm_target [] 1 [] 0 nmd_tree_view);
       try reflexivity; constructor.
   + apply ncv_valid_argument; [apply nmd_trees_valid|constructor; constructor].
Qed.
Example nmd_rose_constructor_metadata :
 map (fun b => map (fun c => (cstr_arity c, #|cstr_indices c|)) (ind_ctors b)) (ind_bodies nmd_rose) =
 [[(1,0)];[(0,0);(2,0)]].
Proof. reflexivity. Qed.
Theorem nmd_rose_positive {cf : checker_flags} {gc : GuardChecker} Σ :
 Alli (fun i body => All (fun c => comparison_positive_constructor (cumulSpec0 typing) Σ nm_target nmd_rose i [] c.(cstr_type)) body.(ind_ctors)) 0 nmd_rose.(ind_bodies).
Proof.
 destruct (nmd_rose_constructor_views []) as [[node nil] cons].
 repeat first [apply Alli_cons | apply Alli_nil | apply All_cons | apply All_nil].
 all: eapply nested_declaration_constructor_production; [constructor|eassumption].
Qed.
Definition nmd_bind A := {| nb_name := nm_name; nb_sort := Sort.type0; nb_type := A |}.
Definition nmd_typing_view :=
 {| nbv_name := "typing"; nbv_captures := []; nbv_indices := [nmd_bind nm_term;nmd_bind nm_type];
    nbv_sort := sProp; nbv_elimination := IntoProp; nbv_relevance := Irrelevant; nbv_constructors := [] |}.
Definition nmd_all_view :=
 {| nbv_name := "All_typing"; nbv_captures := [nmd_bind nm_type]; nbv_indices := [nmd_bind nm_terms];
    nbv_sort := sProp; nbv_elimination := IntoProp; nbv_relevance := Irrelevant;
    nbv_constructors := [("All_cons",nm_all_cons)] |}.
Definition nmd_all_block := nested_declaration_block nm_target Monomorphic_ctx [] [nmd_typing_view] [nmd_all_view].
Lemma nmd_all_arity_valid : nested_binders_valid nm_source nm_target []
 (nmd_all_view.(nbv_captures) ++ nmd_all_view.(nbv_indices)).
Proof. repeat constructor. Qed.
Example nmd_all_arity_nonrecursive :
 no_ind_occ nm_source (ind_type (nested_declaration_body nm_target [] 1 [] 1 nmd_all_view)) /\
 no_ind_occ nm_target (ind_type (nested_declaration_body nm_target [] 1 [] 1 nmd_all_view)).
Proof. eapply nested_declaration_body_nonrecursive. exact nmd_all_arity_valid. Qed.
Example nmd_all_arity_closed : closedn 0 (ind_type (nested_declaration_body nm_target [] 1 [] 1 nmd_all_view)).
Proof. eapply nested_declaration_body_scoped. exact nmd_all_arity_valid. Qed.
Example nmd_recursive_capture_type_rejected :
 nested_binders_valid nm_source nm_target [] [nmd_bind nm_tree] -> False.
Proof. intro bad. inversion bad; subst. cbn in *. discriminate. Qed.

Definition nmd_parameter := {| nb_name := nm_name; nb_sort := Sort.type1; nb_type := tSort Sort.type0 |}.
Definition nmd_parameter_constructor := ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant (tRel 0)) (ncv_result [tRel 1]).
Definition nmd_parameter_view :=
 {| nbv_name := "parameter_box"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("box",nmd_parameter_constructor)] |}.
Definition nmd_parameter_block := nested_declaration_block nm_target Monomorphic_ctx [nmd_parameter] [nmd_parameter_view] [].
Definition nmd_parameter_ctor := nested_declaration_constructor nm_target [] 1 [nmd_parameter] 0 Sort.type0 ("box",nmd_parameter_constructor).
Example nmd_parameter_preserved : nmd_parameter_block.(ind_npars) = 1 /\ nmd_parameter_ctor.(cstr_arity) = 1 /\ nmd_parameter_ctor.(cstr_indices) = [].
Proof. repeat split. Qed.
Example nmd_parameter_uniform : nested_constructor_parameters nm_target [] 1 [nmd_parameter] nmd_parameter_constructor.
Proof. reflexivity. Qed.
Example nmd_parameter_constructor_shape :
 nmd_parameter_ctor.(cstr_type) = it_mkProd_or_LetIn nmd_parameter_block.(ind_params)
   (it_sort_of_prod nmd_parameter_ctor.(cstr_args) Sort.type0)
   (it_mkProd_or_LetIn nmd_parameter_ctor.(cstr_args) Sort.type0 (cstr_concl nm_target nmd_parameter_block 0 nmd_parameter_ctor)).
Proof. apply (nested_declaration_constructor_shape nm_target nmd_parameter_block 1 [nmd_parameter] 0 Sort.type0 ("box", nmd_parameter_constructor)); [reflexivity|exact nmd_parameter_uniform]. Qed.
Example nmd_parameter_wrong_result_rejected :
 ~ nested_constructor_parameters nm_target [] 1 [nmd_parameter]
    (ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant (tRel 0)) (ncv_result [tRel 0])).
Proof. discriminate. Qed.

Lemma nmd_all_constructor_view_valid :
 nested_constructor_valid nm_source nm_target nmd_all_block 1 [] nm_all_cons.
Proof.
 repeat (apply ncv_valid_argument; [apply nfv_valid_constant; reflexivity|]).
 apply ncv_valid_argument.
 - apply nfv_valid_recursive with (body := nested_declaration_body nm_target [] 1 [] 0 nmd_typing_view); try reflexivity.
   + constructor.
   + repeat constructor.
 - apply ncv_valid_argument.
   + apply nfv_valid_container with (body := nested_declaration_body nm_target [] 1 [] 1 nmd_all_view); try reflexivity.
     * discriminate.
     * repeat constructor.
   + constructor. repeat constructor.
Qed.
Theorem nmd_all_positive {cf : checker_flags} {gc : GuardChecker} Σ :
 Alli (fun i body => All (fun c => comparison_positive_constructor (cumulSpec0 typing) Σ nm_target nmd_all_block i [] c.(cstr_type)) body.(ind_ctors)) 0 nmd_all_block.(ind_bodies).
Proof.
 repeat first [apply Alli_cons | apply Alli_nil | apply All_cons | apply All_nil].
 eapply nested_declaration_constructor_production; [constructor|exact nmd_all_constructor_view_valid].
Qed.
Theorem nmd_parameter_positive {cf : checker_flags} {gc : GuardChecker} Σ :
 comparison_positive_constructor (cumulSpec0 typing) Σ nm_target nmd_parameter_block 0 [] nmd_parameter_ctor.(cstr_type).
Proof.
 apply (nested_declaration_constructor_production nm_source nm_target nmd_parameter_block 1 Σ [nmd_parameter] 0 Sort.type0 ("box", nmd_parameter_constructor)).
 - repeat constructor.
 - apply ncv_valid_argument; [constructor; reflexivity|constructor; repeat constructor].
Qed.
