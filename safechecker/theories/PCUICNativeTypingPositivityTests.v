(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst.
From MetaRocq.PCUIC Require Import PCUICNestedPositivity.
From MetaRocq.SafeChecker Require Import PCUICNativeTypingReification.
From MetaRocq.SafeChecker Require Export
 PCUICNativeTypingBasicPositivityTests PCUICNativeTypingCasePositivityTests
 PCUICNativeTypingRecursivePositivityTests PCUICNativeTypingConversionPositivityTests.
From MetaRocq.SafeChecker Require Import PCUICNativeTypingMetadataReadback.

(** Coverage is the actual quoted constructor list, so a newly added constructor
    cannot silently escape this certificate. *)
Theorem native_typing_all_constructors_positive :
 All (fun cd => nested_positive_constructor typing_sigma
   native_owner.(inductive_mind) typing_block 0 [] cd.(NEP.cstr_type))
 (NEP.ind_ctors (List.hd
   (NEP.Build_one_inductive_body "" [] witness_sort witness_type witness_sort None [] [] Relevant)
   typing_block.(NEP.ind_bodies))).
Proof.
 apply All_cons; [exact typing_type_Rel_positive|].
 apply All_cons; [exact typing_type_Sort_positive|].
 apply All_cons; [exact typing_type_Prod_positive|].
 apply All_cons; [exact typing_type_Lambda_positive|].
 apply All_cons; [exact typing_type_LetIn_positive|].
 apply All_cons; [exact typing_type_App_positive|].
 apply All_cons; [exact typing_type_Const_positive|].
 apply All_cons; [exact typing_type_Ind_positive|].
 apply All_cons; [exact typing_type_Construct_positive|].
 apply All_cons; [exact typing_type_Case_positive|].
 apply All_cons; [exact typing_type_Proj_positive|].
 apply All_cons; [exact typing_type_Fix_positive|].
 apply All_cons; [exact typing_type_CoFix_positive|].
 apply All_cons; [exact typing_type_Prim_positive|].
 apply All_cons; [exact typing_type_Cumul_positive|].
 apply All_cons; [exact typing_type_Up_positive|].
 apply All_cons; [exact typing_type_Raise_positive|].
 apply All_cons; [exact typing_type_Lower_positive|].
 apply All_nil.
Qed.
