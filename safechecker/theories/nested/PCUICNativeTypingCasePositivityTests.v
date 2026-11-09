(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require BasicAst.
From MetaRocq.PCUIC Require PCUICNestedPositivity.
From MetaRocq.SafeChecker Require PCUICNativeTypingData PCUICNativeTypingTactics.

(** * PCUICNativeTypingConversionCasePositivityTests *)

Import utils.
Import BasicAst.
Import PCUICNestedPositivity.
Import PCUICNativeTypingData PCUICNativeTypingTactics.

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

(** * PCUICNativeTypingCasePositivityTests *)

Import utils.
Import BasicAst.
Import PCUICNestedPositivity.
Import PCUICNativeTypingData PCUICNativeTypingTactics.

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
