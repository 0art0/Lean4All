(* Distributed under the terms of the MIT license. *)

(** * PCUICNativeTypingConversionFields1Tests *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst.
From MetaRocq.PCUIC Require Import PCUICNestedPositivity.
From MetaRocq.SafeChecker Require Import PCUICNativeTypingData PCUICNativeTypingTactics.

Lemma native_cumul_Sym_constructor_positive : forall marker,
 marker.(inductive_mind) <> native_owner.(inductive_mind) ->
 native_conversion_constructor_certificate marker (native_conversion_constructor 1).
Proof. native_conversion_constructor_witness. Qed.

Lemma native_cumul_Construct_constructor_positive : forall marker,
 marker.(inductive_mind) <> native_owner.(inductive_mind) ->
 native_conversion_constructor_certificate marker (native_conversion_constructor 5).
Proof. native_conversion_constructor_witness. Qed.

Lemma native_cumul_Lambda_constructor_positive : forall marker,
 marker.(inductive_mind) <> native_owner.(inductive_mind) ->
 native_conversion_constructor_certificate marker (native_conversion_constructor 9).
Proof. native_conversion_constructor_witness. Qed.

Lemma native_cumul_Proj_constructor_positive : forall marker,
 marker.(inductive_mind) <> native_owner.(inductive_mind) ->
 native_conversion_constructor_certificate marker (native_conversion_constructor 13).
Proof. native_conversion_constructor_witness. Qed.

Lemma native_cumul_beta_constructor_positive : forall marker,
 marker.(inductive_mind) <> native_owner.(inductive_mind) ->
 native_conversion_constructor_certificate marker (native_conversion_constructor 17).
Proof. native_conversion_constructor_witness. Qed.

Lemma native_cumul_iota_irrel_constructor_positive : forall marker,
 marker.(inductive_mind) <> native_owner.(inductive_mind) ->
 native_conversion_constructor_certificate marker (native_conversion_constructor 21).
Proof. native_conversion_constructor_witness. Qed.

Lemma native_cumul_proj_constructor_positive : forall marker,
 marker.(inductive_mind) <> native_owner.(inductive_mind) ->
 native_conversion_constructor_certificate marker (native_conversion_constructor 25).
Proof. native_conversion_constructor_witness. Qed.
