(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.SafeChecker Require Import TemplateDirectCheckRecursiveRun TemplateDirectCheckRecursiveCofixRun.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

(** The accepting oracle is a test stub, not a certified guard implementation.
    These examples exercise typed-body sequencing and oracle plumbing. *)
Example direct_recursive_accepts_checked_fix :
  recursive_run (fun _ _ _ => true) (Ast.tFix [recursive_identity] 0) ↦ Some recursive_signature_type.
Proof. exact (recursive_identity_fix_run _ 0). Qed.
Example direct_recursive_accepts_checked_cofix :
  recursive_run (fun _ _ _ => true) (Ast.tCoFix [recursive_identity] 0) ↦ Some recursive_signature_type.
Proof. exact (recursive_identity_cofix_run _ 0). Qed.
Example direct_recursive_checks_recursive_reference :
  recursive_run (fun _ _ _ => true) (Ast.tFix [recursive_reference] 0) ↦ Some recursive_signature_type.
Proof. recursive_exec. Qed.
Example direct_recursive_rejects_guard :
  recursive_run (fun _ _ _ => false) (Ast.tFix [recursive_identity] 0) ↦ None.
Proof. exact (recursive_identity_fix_run _ 0). Qed.
Example direct_recursive_passes_kind_to_guard :
  recursive_run (fun is_cofix _ _ => is_cofix) (Ast.tFix [recursive_identity] 0) ↦ None.
Proof. exact (recursive_identity_fix_run _ 0). Qed.
Example direct_corecursive_passes_kind_to_guard :
  recursive_run (fun is_cofix _ _ => is_cofix) (Ast.tCoFix [recursive_identity] 0) ↦ Some recursive_signature_type.
Proof. exact (recursive_identity_cofix_run _ 0). Qed.
Example direct_recursive_rejects_missing_index :
  recursive_run (fun _ _ _ => true) (Ast.tFix [recursive_identity] 1) ↦ None.
Proof. exact (recursive_identity_fix_run _ 1). Qed.
Example direct_recursive_rejects_empty_block :
  recursive_run (fun _ _ _ => true) (Ast.tFix [] 0) ↦ None.
Proof. recursive_exec. Qed.
Example direct_recursive_rejects_bad_type guard :
  recursive_run guard (Ast.tFix [recursive_bad_type] 0) ↦ None.
Proof. recursive_exec. Qed.
Example direct_recursive_rejects_bad_body guard :
  recursive_run guard (Ast.tFix [recursive_bad_body] 0) ↦ None.
Proof. recursive_exec. Qed.
Example direct_recursive_checks_other_declared_types guard :
  recursive_run guard (Ast.tFix [recursive_identity; recursive_bad_type] 0) ↦ None.
Proof. recursive_exec. Qed.
Example direct_recursive_checks_other_bodies guard :
  recursive_run guard (Ast.tFix [recursive_reference; recursive_bad_body] 0) ↦ None.
Proof. recursive_exec. Qed.
