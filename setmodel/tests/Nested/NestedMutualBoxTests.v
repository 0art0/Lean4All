(* Distributed under the terms of the MIT license. *)
(** The paper's mutual starting point for Tree = leaf | node (Box Tree). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICWfUniverses PCUICUnivSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedRepeatedSpecializationTests
 NestedMutualSyntax NestedMutualSyntaxTests NestedMutualDeclarations
 NestedMutualChecking SupportedSpec SupportedDec ConsistencySpec.
Import MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Definition nmb_target : kername := (MPfile [],"MutualBoxTree").
Definition nmb_family i := tInd (mkInd nmb_target i) [] [].
Definition nmb_ref i := match i with
 | 0 => nfv_recursive 0 []
 | S copy => nfv_container nrs_box [] [] [] [] copy
 end.
Definition nmb_arg i := ncv_argument nm_name Sort.type0 Sort.type0 (nmb_ref i) (ncv_result []).
Definition nmb_main := nrs_view "TreeM" [("leafM",ncv_result []);("nodeM",nmb_arg 1)].
Definition nmb_copy := nrs_view "BoxTreeM" [("wrapM",nmb_arg 0)].
Definition nmb_block := nested_declaration_block nmb_target Monomorphic_ctx [] [nmb_main] [nmb_copy].
Definition nmb_tree_body := nested_declaration_body nmb_target [] 1 [] 0 nmb_main.
Definition nmb_box_body := nested_declaration_body nmb_target [] 1 [] 1 nmb_copy.
Lemma nmb_ref_target i : nested_field_target nmb_target [] 1 (nmb_ref i) = nmb_family i.
Proof. destruct i; reflexivity. Qed.
Lemma nmb_ref_valid Γ i : i < 2 -> nested_field_valid nm_source nmb_target nmb_block 1 Γ (nmb_ref i).
Proof.
 intro small. destruct i as [|[|i]]; [| |lia].
 - apply nfv_valid_recursive with (body := nmb_tree_body); try reflexivity; constructor.
 - apply nfv_valid_container with (body := nmb_box_body); try reflexivity; [discriminate|constructor].
Qed.
Lemma nmb_arg_valid Γ i : i < 2 -> nested_constructor_valid nm_source nmb_target nmb_block 1 Γ (nmb_arg i).
Proof. intro small. apply ncv_valid_argument; [now apply nmb_ref_valid|constructor; constructor]. Qed.
Section Checking.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext).
Let staged := arities_env Σ nmb_target nmb_block.
Lemma nmb_family_typed Γ i : i < 2 -> wf_local staged Γ -> staged ⨾ Γ ⊢ nmb_family i : tSort Sort.type0.
Proof.
 intros small hw. replace Sort.type0 with (subst_instance_sort [] Sort.type0) by
   (apply closedu_subst_instance_univ; reflexivity).
 destruct i as [|[|i]]; [| |lia].
 - eapply type_Ind with (u := []) (mdecl := arities_decl nmb_block) (idecl := arities_body nmb_tree_body);
   [exact hw|split; [left; reflexivity|reflexivity]|reflexivity|constructor].
 - eapply type_Ind with (u := []) (mdecl := arities_decl nmb_block) (idecl := arities_body nmb_box_body);
   [exact hw|split; [left; reflexivity|reflexivity]|reflexivity|constructor].
Qed.
Lemma nmb_field_typed Γ i : i < 2 -> wf_local staged Γ ->
 lift_typing typing staged Γ (j_vass_s nm_name (nmb_family i) Sort.type0).
Proof. intros small hw. split; [exact tt|]. exists Sort.type0. split; [now apply nmb_family_typed|constructor; split; reflexivity]. Qed.
Lemma nmb_arg_typed Γ i result : i < 2 -> result < 2 -> wf_local staged Γ ->
 nested_constructor_typed staged nmb_target [] 1 result Sort.type0 Γ (nmb_arg i).
Proof.
 intros small result_small hw. apply nct_argument.
 - rw nmb_ref_target. now apply nmb_field_typed.
 - apply nct_result. apply nmb_family_typed; [exact result_small|].
   apply localenv_cons_abs; [exact hw|]. rw nmb_ref_target. now apply nmb_field_typed.
Qed.
Lemma nmb_bodies_checked : Alli (nested_body_check Σ nm_source nmb_target nmb_block 1 []) 0 [nmb_main;nmb_copy].
Proof.
 constructor; [|constructor; [|constructor]].
 all: constructor.
 all: try (apply type_Sort; [constructor|apply wf_sort_type0]).
 all: try reflexivity.
 all: try (split; [constructor; left; reflexivity|constructor]; unfold check_constructors_smaller;
   repeat first [apply Forall_nil | apply Forall_cons]; right; reflexivity).
 - constructor; [|constructor; [|constructor]].
   + constructor; [constructor; constructor|reflexivity| |constructor].
     apply nct_result. apply nmb_family_typed; [lia|constructor].
   + constructor; [apply nmb_arg_valid; lia|reflexivity|apply nmb_arg_typed; [lia|lia|constructor]|constructor].
 - constructor; [|constructor].
   constructor; [apply nmb_arg_valid; lia|reflexivity|apply nmb_arg_typed; [lia|lia|constructor]|constructor].
Qed.
Theorem nmb_checked : on_inductive (lift_typing typing) Σ nmb_target nmb_block.
Proof.
 apply (nested_declaration_block_checked Σ nm_source nmb_target Monomorphic_ctx [] [nmb_main] [nmb_copy]);
 [repeat constructor|constructor; constructor|constructor; constructor|exact nmb_bodies_checked].
Qed.
End Checking.
Theorem nmb_supported : supported_decl nmb_target nmb_block /\ plain_decl nmb_target nmb_block.
Proof. split; [apply (proj1 (supported_declb_spec nmb_target nmb_block))|
 apply (proj1 (plain_declb_spec nmb_target nmb_block))]; reflexivity. Qed.
