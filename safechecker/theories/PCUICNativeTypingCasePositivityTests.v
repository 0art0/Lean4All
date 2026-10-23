(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst.
From MetaRocq.PCUIC Require Import PCUICNestedPositivity.
From MetaRocq.SafeChecker Require Import PCUICNativeTypingReification PCUICNativeTypingPositivityTactics.

Lemma typing_type_Case_positive : nested_positive_constructor
 typing_sigma native_owner.(inductive_mind) typing_block 0 [] (typing_ctype 9).
Proof. typing_constructor_witness. Qed.

Lemma typing_type_Proj_positive : nested_positive_constructor
 typing_sigma native_owner.(inductive_mind) typing_block 0 [] (typing_ctype 10).
Proof. typing_constructor_witness. Qed.
