(* Distributed under the terms of the MIT license. *)
(** Full production checking for the three-family block whose copied
    constructor types equal the actual repeated-specialization output. *)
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
Lemma nrs_ref_target i : nested_field_target nrs_target [] 1 (nrs_ref i) = nrs_family i.
Proof. destruct i as [|[|i]]; reflexivity. Qed.
Lemma nrs_ref_valid Γ i : i < 3 -> nested_field_valid nm_source nrs_target nrs_mutual 1 Γ (nrs_ref i).
Proof.
 intro small. destruct i as [|[|[|i]]]; [| | |lia].
 - apply nfv_valid_recursive with (body := nested_declaration_body nrs_target [] 1 [] 0 nrs_main_view);
   try reflexivity; constructor.
 - apply nfv_valid_container with (body := nested_declaration_body nrs_target [] 1 [] 1 nrs_copy_rose_view);
   try reflexivity; [discriminate|constructor].
 - apply nfv_valid_container with (body := nested_declaration_body nrs_target [] 1 [] 2 nrs_copy_box_view);
   try reflexivity; [discriminate|constructor].
Qed.
Lemma nrs_arg_valid Γ i : i < 3 -> nested_constructor_valid nm_source nrs_target nrs_mutual 1 Γ (nrs_arg i).
Proof. intro small. apply ncv_valid_argument; [now apply nrs_ref_valid|constructor; constructor]. Qed.
Section Checking.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext).
Let staged := arities_env Σ nrs_target nrs_mutual.
Lemma nrs_family_typed Γ i : i < 3 -> wf_local staged Γ ->
 staged ⨾ Γ ⊢ nrs_family i : tSort Sort.type0.
Proof.
 intros small hw. replace Sort.type0 with (subst_instance_sort [] Sort.type0) by
   (apply closedu_subst_instance_univ; reflexivity).
 destruct i as [|[|[|i]]]; [| | |lia].
 - eapply type_Ind with (u := []) (mdecl := arities_decl nrs_mutual)
   (idecl := arities_body (nested_declaration_body nrs_target [] 1 [] 0 nrs_main_view));
   [exact hw|split; [left; reflexivity|reflexivity]|reflexivity|constructor].
 - eapply type_Ind with (u := []) (mdecl := arities_decl nrs_mutual)
   (idecl := arities_body (nested_declaration_body nrs_target [] 1 [] 1 nrs_copy_rose_view));
   [exact hw|split; [left; reflexivity|reflexivity]|reflexivity|constructor].
 - eapply type_Ind with (u := []) (mdecl := arities_decl nrs_mutual)
   (idecl := arities_body (nested_declaration_body nrs_target [] 1 [] 2 nrs_copy_box_view));
   [exact hw|split; [left; reflexivity|reflexivity]|reflexivity|constructor].
Qed.
Lemma nrs_field_typed Γ i : i < 3 -> wf_local staged Γ ->
 lift_typing typing staged Γ (j_vass_s nm_name (nrs_family i) Sort.type0).
Proof.
 intros small hw. split; [exact tt|]. exists Sort.type0. split; [now apply nrs_family_typed|constructor; split; reflexivity].
Qed.
Lemma nrs_arg_typed Γ i result : i < 3 -> result < 3 -> wf_local staged Γ ->
 nested_constructor_typed staged nrs_target [] 1 result Sort.type0 Γ (nrs_arg i).
Proof.
 intros small result_small hw. apply nct_argument.
 - rw nrs_ref_target. now apply nrs_field_typed.
 - apply nct_result. apply nrs_family_typed; [exact result_small|].
   apply localenv_cons_abs; [exact hw|]. rw nrs_ref_target. now apply nrs_field_typed.
Qed.
Lemma nrs_bodies_checked : Alli (nested_body_check Σ nm_source nrs_target nrs_mutual 1 []) 0
 [nrs_main_view;nrs_copy_rose_view;nrs_copy_box_view].
Proof.
 constructor; [|constructor; [|constructor; [|constructor]]].
 all: constructor.
 all: try (apply type_Sort; [constructor|apply wf_sort_type0]).
 all: try reflexivity.
 all: try (split; [constructor; left; reflexivity|constructor]; unfold check_constructors_smaller;
   repeat first [apply Forall_nil | apply Forall_cons]; right; reflexivity).
 - constructor; [|constructor; [|constructor]].
   + constructor; [constructor; constructor|reflexivity| |constructor].
     apply nct_result. apply nrs_family_typed; [lia|constructor].
   + constructor; [apply nrs_arg_valid; lia|reflexivity|apply nrs_arg_typed; [lia|lia|constructor]|constructor].
 - constructor; [|constructor; [|constructor]].
   + constructor; [apply nrs_arg_valid; lia|reflexivity|apply nrs_arg_typed; [lia|lia|constructor]|constructor].
   + constructor; [apply nrs_arg_valid; lia|reflexivity|apply nrs_arg_typed; [lia|lia|constructor]|constructor].
 - constructor; [|constructor].
   constructor; [apply nrs_arg_valid; lia|reflexivity|apply nrs_arg_typed; [lia|lia|constructor]|constructor].
Qed.
Theorem nrs_mutual_checked : on_inductive (lift_typing typing) Σ nrs_target nrs_mutual.
Proof.
 apply (nested_declaration_block_checked Σ nm_source nrs_target Monomorphic_ctx []
   [nrs_main_view] [nrs_copy_rose_view;nrs_copy_box_view]);
 [repeat constructor|constructor; constructor|constructor; constructor|exact nrs_bodies_checked].
Qed.
End Checking.
Theorem nrs_mutual_supported : supported_decl nrs_target nrs_mutual /\ plain_decl nrs_target nrs_mutual.
Proof.
 split; [apply (proj1 (supported_declb_spec nrs_target nrs_mutual))|
   apply (proj1 (plain_declb_spec nrs_target nrs_mutual))]; reflexivity.
Qed.
