(* Distributed under the terms of the MIT license. *)

(** * PCUICNativeTypingCasePositivityTests *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst.
From MetaRocq.PCUIC Require Import PCUICNestedPositivity.
From MetaRocq.SafeChecker Require Import PCUICNativeTypingData PCUICNativeTypingTactics.

Lemma typing_type_Case_positive : nested_positive_constructor
 typing_sigma native_owner.(inductive_mind) typing_block 0 [] (typing_ctype 9).
Proof. typing_constructor_witness. Qed.

Lemma typing_type_Proj_positive : nested_positive_constructor
 typing_sigma native_owner.(inductive_mind) typing_block 0 [] (typing_ctype 10).
Proof. typing_constructor_witness. Qed.

(** * PCUICNativeTypingRecursivePositivityTests *)

Import utils.
Import BasicAst.
Import PCUICNestedPositivity.
Import PCUICNativeTypingData PCUICNativeTypingTactics.

Lemma typing_type_Fix_positive : nested_positive_constructor
 typing_sigma native_owner.(inductive_mind) typing_block 0 [] (typing_ctype 11).
Proof. typing_constructor_witness. Qed.

Lemma typing_type_CoFix_positive : nested_positive_constructor
 typing_sigma native_owner.(inductive_mind) typing_block 0 [] (typing_ctype 12).
Proof. typing_constructor_witness. Qed.
