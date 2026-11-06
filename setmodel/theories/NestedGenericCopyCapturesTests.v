(* Distributed under the terms of the MIT license. *)
(** Residual parameter binders and their dependent types survive capture
    compression. The concrete syntax fixture does not assert typing. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedUniformInstantiation NestedMutualDeclarations NestedGenericPositivity NestedGenericExpansion
 NestedGenericCaptureInstance NestedGenericCopyCaptures NestedCapturePruning
 NestedCapturePruningTests NestedUniformInstantiationTests NestedMutualSyntaxTests
 NestedMutualDeclarationsTests NestedExpansionNumbering.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Definition ngc_container :=
 {| ind_finite := Finite; ind_npars := 2; ind_npars_rec := 2; ind_params := nui_parameters;
    ind_bodies := []; ind_universes := Monomorphic_ctx; ind_variance := None |}.
Definition ngc_body := hd (nested_declaration_body nm_target [] 0 [] 0 nmd_tree_view)
  nmd_rose.(ind_bodies).
Definition ngc_args := [tRel 1; tSort Sort.type0].
Example ngc_commutes :
 capture_term [false;true;false]
   (nested_generic_constructor_instance [] 1 ngc_args ngc_container ngc_body nui_source) =
 nested_generic_constructor_instance [] 1 [tRel 0;tSort Sort.type0]
   ngc_container ngc_body nui_source.
Proof.
 apply (capture_generic_constructor_instance [false;true;false] [] 1 ngc_args ngc_container ngc_body nui_source);
   try reflexivity; cbn; lia.
Qed.
Example ngc_residual_type_reindexed :
 map decl_type (nested_uniform_context [] 1 [tRel 0;tSort Sort.type0] nui_parameters) = [tRel 0].
Proof. reflexivity. Qed.
Example ngc_generic_result_retains_variable :
 nested_uniform_instance [] 1 [tRel 0;tSort Sort.type0] nui_source = nui_source.
Proof. reflexivity. Qed.
Example ngc_capture_certificate :
 generic_capture_instance_certificate [false;true;false] cp_context [] 1 ngc_args
   ngc_container ngc_body nui_source.
Proof.
 eapply (generic_capture_instance_correct _ _ (fun _ => false)); try reflexivity; cbn; lia.
Qed.
Section Rose.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 (base : global_env) (wfbase : wf base).
Lemma ngc_rose_positive : generic_block_positive (base,Monomorphic_ctx) nm_target nmd_rose.
Proof.
 unfold generic_block_positive.
 destruct (nmd_rose_constructor_views []) as [[node nil] cons].
 repeat first [apply Alli_cons | apply Alli_nil | apply All_cons | apply All_nil].
 all: apply positive_constructor_is_generic;
   eapply nested_declaration_constructor_positive; [constructor|eassumption].
Qed.
Lemma ngc_rose_scopes :
 All (fun source => closedn 0 source.2.(cstr_type)) (nested_block_constructor_sources nmd_rose).
Proof. repeat constructor; reflexivity. Qed.
Definition ngc_numbered_rose_captures :=
 generic_capture_block (base,Monomorphic_ctx) wfbase nm_target nmd_rose (fun _ _ => false)
   ngc_rose_scopes ngc_rose_positive.
End Rose.

(** The supplied residual value is an index at each use, not a fixed capture. *)
Definition ngc_suffix_args := [tRel 1;tRel 0].
Example ngc_only_fixed_prefix_captured :
 capture_prune cp_context (firstn 1 ngc_suffix_args) (fun _ => false) = Some [false;true;false].
Proof. reflexivity. Qed.
Example ngc_all_arguments_would_capture_more :
 capture_prune cp_context ngc_suffix_args (fun _ => false) = Some [true;true;false].
Proof. reflexivity. Qed.
Example ngc_uncaptured_suffix_certificate :
 generic_capture_instance_certificate [false;true;false] cp_context [] 1 ngc_suffix_args
   ngc_container ngc_body nui_source.
Proof.
 eapply (generic_capture_instance_correct _ _ (fun _ => false)); try reflexivity; cbn; lia.
Qed.
