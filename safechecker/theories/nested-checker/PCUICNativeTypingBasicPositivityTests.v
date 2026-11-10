(* Distributed under the terms of the MIT license. *)

(** * PCUICNativeTypingBasicPositivityTests *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst.
From MetaRocq.PCUIC Require Import PCUICNestedPositivity.
From MetaRocq.SafeChecker Require Import PCUICNativeTypingData PCUICNativeTypingTactics.

Lemma typing_type_Rel_positive : nested_positive_constructor
 typing_sigma native_owner.(inductive_mind) typing_block 0 [] (typing_ctype 0).
Proof. typing_constructor_witness. Qed.

Lemma typing_type_Sort_positive : nested_positive_constructor
 typing_sigma native_owner.(inductive_mind) typing_block 0 [] (typing_ctype 1).
Proof. typing_constructor_witness. Qed.

Lemma typing_type_Prod_positive : nested_positive_constructor
 typing_sigma native_owner.(inductive_mind) typing_block 0 [] (typing_ctype 2).
Proof. typing_constructor_witness. Qed.

Lemma typing_type_Lambda_positive : nested_positive_constructor
 typing_sigma native_owner.(inductive_mind) typing_block 0 [] (typing_ctype 3).
Proof. typing_constructor_witness. Qed.

Lemma typing_type_LetIn_positive : nested_positive_constructor
 typing_sigma native_owner.(inductive_mind) typing_block 0 [] (typing_ctype 4).
Proof. typing_constructor_witness. Qed.

Lemma typing_type_App_positive : nested_positive_constructor
 typing_sigma native_owner.(inductive_mind) typing_block 0 [] (typing_ctype 5).
Proof. typing_constructor_witness. Qed.

Lemma typing_type_Const_positive : nested_positive_constructor
 typing_sigma native_owner.(inductive_mind) typing_block 0 [] (typing_ctype 6).
Proof. typing_constructor_witness. Qed.

Lemma typing_type_Ind_positive : nested_positive_constructor
 typing_sigma native_owner.(inductive_mind) typing_block 0 [] (typing_ctype 7).
Proof. typing_constructor_witness. Qed.

Lemma typing_type_Construct_positive : nested_positive_constructor
 typing_sigma native_owner.(inductive_mind) typing_block 0 [] (typing_ctype 8).
Proof. typing_constructor_witness. Qed.

Lemma typing_type_Prim_positive : nested_positive_constructor
 typing_sigma native_owner.(inductive_mind) typing_block 0 [] (typing_ctype 13).
Proof. typing_constructor_witness. Qed.

Lemma typing_type_Up_positive : nested_positive_constructor
 typing_sigma native_owner.(inductive_mind) typing_block 0 [] (typing_ctype 15).
Proof. typing_constructor_witness. Qed.

Lemma typing_type_Raise_positive : nested_positive_constructor
 typing_sigma native_owner.(inductive_mind) typing_block 0 [] (typing_ctype 16).
Proof. typing_constructor_witness. Qed.

Lemma typing_type_Lower_positive : nested_positive_constructor
 typing_sigma native_owner.(inductive_mind) typing_block 0 [] (typing_ctype 17).
Proof. typing_constructor_witness. Qed.

Lemma typing_type_UpA_positive : nested_positive_constructor
 typing_sigma native_owner.(inductive_mind) typing_block 0 [] (typing_ctype 18).
Proof. typing_constructor_witness. Qed.
