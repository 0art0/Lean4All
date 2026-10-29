(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst.
From MetaRocq.PCUIC Require Import PCUICNestedPositivity.
From MetaRocq.SafeChecker Require Import PCUICNativeTypingReification PCUICNativeTypingPositivityTactics PCUICNativeTypingConversionFields.

Lemma native_cumul_Cumul_constructor_positive : forall marker,
 marker.(inductive_mind) <> native_owner.(inductive_mind) ->
 native_conversion_constructor_certificate marker (native_conversion_constructor 3).
Proof. native_conversion_constructor_witness. Qed.

Lemma native_cumul_Const_constructor_positive : forall marker,
 marker.(inductive_mind) <> native_owner.(inductive_mind) ->
 native_conversion_constructor_certificate marker (native_conversion_constructor 7).
Proof. native_conversion_constructor_witness. Qed.

Lemma native_cumul_LetIn_constructor_positive : forall marker,
 marker.(inductive_mind) <> native_owner.(inductive_mind) ->
 native_conversion_constructor_certificate marker (native_conversion_constructor 11).
Proof. native_conversion_constructor_witness. Qed.

Lemma native_cumul_CoFix_constructor_positive : forall marker,
 marker.(inductive_mind) <> native_owner.(inductive_mind) ->
 native_conversion_constructor_certificate marker (native_conversion_constructor 15).
Proof. native_conversion_constructor_witness. Qed.

Lemma native_cumul_rel_constructor_positive : forall marker,
 marker.(inductive_mind) <> native_owner.(inductive_mind) ->
 native_conversion_constructor_certificate marker (native_conversion_constructor 19).
Proof. native_conversion_constructor_witness. Qed.

Lemma native_cumul_cofix_proj_constructor_positive : forall marker,
 marker.(inductive_mind) <> native_owner.(inductive_mind) ->
 native_conversion_constructor_certificate marker (native_conversion_constructor 23).
Proof. native_conversion_constructor_witness. Qed.

Lemma native_cumul_quot_ind_constructor_positive : forall marker,
 marker.(inductive_mind) <> native_owner.(inductive_mind) ->
 native_conversion_constructor_certificate marker (native_conversion_constructor 27).
Proof. native_conversion_constructor_witness. Qed.
