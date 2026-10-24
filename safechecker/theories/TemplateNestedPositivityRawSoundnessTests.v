(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst.
From MetaRocq.SafeChecker Require Import PCUICNativeTypingReification
 TemplateNestedPositivityRawSoundness TemplateNestedPositivityNativeData
 TemplateNestedPositivityNativeTests.

(** The general whole-block theorem certifies the actual native typing
    declaration, including every nested container inspected during execution. *)
Theorem native_typing_raw_certificate :
 squash (nested_raw_block nt_native_prefix native_owner.(inductive_mind) nt_native_block).
Proof.
 apply template_nested_positive_block_raw_sound.
 exact native_typing_block_executes.
Qed.
