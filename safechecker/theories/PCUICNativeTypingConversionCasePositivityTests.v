(* Distributed under the terms of the MIT license. *)

(** * PCUICNativeTypingConversionCasePositivityTests *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst.
From MetaRocq.PCUIC Require Import PCUICNestedPositivity.
From MetaRocq.SafeChecker Require Import PCUICNativeTypingData PCUICNativeTypingTactics.

Lemma native_cumul_Case_constructor_positive : forall marker,
 marker.(inductive_mind) <> native_owner.(inductive_mind) ->
 native_conversion_constructor_certificate marker (native_conversion_constructor 12).
Proof.
 intros marker marker_owner.
 unfold native_conversion_constructor_certificate.
 eexists. split.
 - time "original constructor abstraction" witness_abstract.
 - time "all instantiated constructor fields" witness_positive.
Qed.
