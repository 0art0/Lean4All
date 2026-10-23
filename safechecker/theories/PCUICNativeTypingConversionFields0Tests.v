(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst.
From MetaRocq.PCUIC Require Import PCUICNestedPositivity.
From MetaRocq.SafeChecker Require Import PCUICNativeTypingReification PCUICNativeTypingPositivityTactics PCUICNativeTypingConversionFields.

Lemma native_cumul_Trans_constructor_positive : forall marker,
 marker.(inductive_mind) <> native_owner.(inductive_mind) ->
 native_conversion_constructor_certificate marker (native_conversion_constructor 0).
Proof. native_conversion_constructor_witness. Qed.

Lemma native_cumul_Ind_constructor_positive : forall marker,
 marker.(inductive_mind) <> native_owner.(inductive_mind) ->
 native_conversion_constructor_certificate marker (native_conversion_constructor 4).
Proof. native_conversion_constructor_witness. Qed.

Lemma native_cumul_App_constructor_positive : forall marker,
 marker.(inductive_mind) <> native_owner.(inductive_mind) ->
 native_conversion_constructor_certificate marker (native_conversion_constructor 8).
Proof. native_conversion_constructor_witness. Qed.

Lemma native_cumul_beta_constructor_positive : forall marker,
 marker.(inductive_mind) <> native_owner.(inductive_mind) ->
 native_conversion_constructor_certificate marker (native_conversion_constructor 16).
Proof. native_conversion_constructor_witness. Qed.

Lemma native_cumul_iota_irrel_constructor_positive : forall marker,
 marker.(inductive_mind) <> native_owner.(inductive_mind) ->
 native_conversion_constructor_certificate marker (native_conversion_constructor 20).
Proof. native_conversion_constructor_witness. Qed.

Lemma native_cumul_proj_constructor_positive : forall marker,
 marker.(inductive_mind) <> native_owner.(inductive_mind) ->
 native_conversion_constructor_certificate marker (native_conversion_constructor 24).
Proof. native_conversion_constructor_witness. Qed.
