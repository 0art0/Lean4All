(* Distributed under the terms of the MIT license. *)
(** Partial uniform prefixes retain the remaining parameters as copy indices.
    The empty container isolates argument layout from constructor translation. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedMutualSyntax NestedMutualDeclarations
 NestedMutualSyntaxTests NestedMutualDeclarationsTests NestedCopyCapturesTests
 NestedPositivitySelection.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Definition npm_params := [nmd_parameter;nmd_parameter].
Definition npm_block := nested_declaration_block nm_target Monomorphic_ctx npm_params [ncc_empty_view] [].
Definition npm_body := nested_declaration_body nm_target [] 1 npm_params 0 ncc_empty_view.
Definition npm_base := mk_global_env ContextSet.empty
 [(nm_target,InductiveDecl npm_block)] Retroknowledge.empty.
Definition npm_environment := (npm_base,Monomorphic_ctx).
Definition npm_arguments := [nm_tree;tSort Sort.type0].
Section Prefix.
Context {cf : checker_flags} {gc : GuardChecker}.
Definition npm_request : nested_opening_request npm_environment nm_source nmd_rose.
Proof.
 refine {| nor_context := []; nor_ind := mkInd nm_target 0; nor_instance := [];
   nor_arguments := npm_arguments; nor_block := npm_block; nor_body := npm_body;
   nor_uniform := 1 |}.
 - split; [now left|reflexivity].
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - discriminate.
 - reflexivity.
 - cbn. lia.
 - reflexivity.
 - repeat constructor.
 - reflexivity.
 - reflexivity.
 - intros. constructor.
Defined.
Definition npm_view := nested_materialize_field npm_environment nm_source nmd_rose
 (fun _ => ([],0)) (nsf_nested npm_environment nm_source nmd_rose npm_request).
Example npm_source_preserved : nested_field_source nm_source [] npm_view =
 tInd (mkInd nm_target 0) [] npm_arguments.
Proof. reflexivity. Qed.
Example npm_nonuniform_parameter_retained :
 nested_field_target nm_source [] 1 npm_view = tInd (mkInd nm_source 1) [] [tSort Sort.type0].
Proof. reflexivity. Qed.
Example npm_only_uniform_prefix_removed : npm_view =
 nfv_container (mkInd nm_target 0) [] [nm_tree] [] [tSort Sort.type0] 0.
Proof. reflexivity. Qed.
End Prefix.
