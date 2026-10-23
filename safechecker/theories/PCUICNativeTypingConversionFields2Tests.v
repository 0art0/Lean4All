(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst.
From MetaRocq.PCUIC Require Import PCUICNestedPositivity.
From MetaRocq.SafeChecker Require Import PCUICNativeTypingReification PCUICNativeTypingPositivityTactics PCUICNativeTypingConversionFields.

Lemma native_cumul_Refl_constructor_positive : forall marker,
 marker.(inductive_mind) <> native_owner.(inductive_mind) ->
 native_conversion_constructor_certificate marker (native_conversion_constructor 2).
Proof. native_conversion_constructor_witness. Qed.

Lemma native_cumul_Sort_constructor_positive : forall marker,
 marker.(inductive_mind) <> native_owner.(inductive_mind) ->
 native_conversion_constructor_certificate marker (native_conversion_constructor 6).
Proof. native_conversion_constructor_witness. Qed.

Lemma native_cumul_Prod_constructor_positive : forall marker,
 marker.(inductive_mind) <> native_owner.(inductive_mind) ->
 native_conversion_constructor_certificate marker (native_conversion_constructor 10).
Proof. native_conversion_constructor_witness. Qed.

Lemma native_cumul_Fix_constructor_positive : forall marker,
 marker.(inductive_mind) <> native_owner.(inductive_mind) ->
 native_conversion_constructor_certificate marker (native_conversion_constructor 14).
Proof. native_conversion_constructor_witness. Qed.

Lemma native_cumul_rel_constructor_positive : forall marker,
 marker.(inductive_mind) <> native_owner.(inductive_mind) ->
 native_conversion_constructor_certificate marker (native_conversion_constructor 18).
Proof. native_conversion_constructor_witness. Qed.

Lemma native_cumul_cofix_proj_constructor_positive : forall marker,
 marker.(inductive_mind) <> native_owner.(inductive_mind) ->
 native_conversion_constructor_certificate marker (native_conversion_constructor 22).
Proof. native_conversion_constructor_witness. Qed.

Lemma native_cumul_η_fun_constructor_positive : forall marker,
 marker.(inductive_mind) <> native_owner.(inductive_mind) ->
 native_conversion_constructor_certificate marker (native_conversion_constructor 26).
Proof. native_conversion_constructor_witness. Qed.
