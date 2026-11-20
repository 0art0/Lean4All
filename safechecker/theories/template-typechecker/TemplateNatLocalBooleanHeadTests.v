(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast TemplateBasicAst.
From MetaRocq.SafeChecker Require Import TemplateNatLocalBooleanHeadProposal.
Import ListNotations.
Definition ld_name := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition ld_proof := {| binder_name := nAnon; binder_relevance := Irrelevant |}.
Definition ld_type := Ast.tSort Sort.type0.
Definition ld_value := Ast.tSort Sort.sProp.
Example closed_relevant_local_data_is_observed :
 arithmetic_local_data_candidate [vdef ld_name ld_value ld_type] (Ast.tRel 0) = ld_value.
Proof. reflexivity. Qed.
Example irrelevant_definition_is_not_observed :
 arithmetic_local_data_candidate [vdef ld_proof ld_value ld_type] (Ast.tRel 0) = Ast.tRel 0.
Proof. reflexivity. Qed.
Example assumption_is_not_observed :
 arithmetic_local_data_candidate [vass ld_name ld_type] (Ast.tRel 0) = Ast.tRel 0.
Proof. reflexivity. Qed.
Example open_definition_is_not_observed :
 arithmetic_local_data_candidate [vdef ld_name (Ast.tRel 0) ld_type] (Ast.tRel 0) = Ast.tRel 0.
Proof. reflexivity. Qed.
Example original_binder_depth_is_preserved :
 arithmetic_local_data_candidate [vdef ld_name ld_value ld_type]
  (Ast.tLambda ld_name ld_type (Ast.tRel 1)) = Ast.tLambda ld_name ld_type ld_value.
Proof. reflexivity. Qed.
