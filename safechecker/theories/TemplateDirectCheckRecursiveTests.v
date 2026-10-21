(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts
  TemplateConversionPartialTestSuite TemplateDirectCheck TemplateDirectCheckHeads
  TemplateDirectCheckRecursive TemplateDirectCheckCasts TemplateDirectCheckHeadTests.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Definition recursive_context := [Ast.Env.vass heads_name (Ast.tSort Sort.type0)].
Definition recursive_signature_type := Ast.tProd heads_name (Ast.tRel 0) (Ast.tRel 1).
Definition recursive_identity :=
  {| TemplateBasicAst.dname := heads_name; TemplateBasicAst.dtype := recursive_signature_type;
     TemplateBasicAst.dbody := Ast.tLambda heads_name (Ast.tRel 1) (Ast.tRel 0);
     TemplateBasicAst.rarg := 0 |}.
Definition recursive_reference :=
  {| TemplateBasicAst.dname := heads_name; TemplateBasicAst.dtype := recursive_signature_type;
     TemplateBasicAst.dbody := Ast.tRel 0; TemplateBasicAst.rarg := 0 |}.
Definition recursive_bad_type :=
  {| TemplateBasicAst.dname := heads_name; TemplateBasicAst.dtype := Ast.tRel 8;
     TemplateBasicAst.dbody := Ast.tRel 0; TemplateBasicAst.rarg := 0 |}.
Definition recursive_bad_body :=
  {| TemplateBasicAst.dname := heads_name; TemplateBasicAst.dtype := recursive_signature_type;
     TemplateBasicAst.dbody := Ast.tSort Sort.type0; TemplateBasicAst.rarg := 0 |}.
Definition recursive_run guard raw := template_direct_infer_terms []
  (template_constraint_universes UnivConstraintSet.empty) (fun _ => true) heads_instance
  guard raw recursive_context.
Ltac recursive_exec :=
  unfold recursive_run;
  cbv beta iota zeta delta [template_direct_infer_terms direct_cast_view direct_recursive
    direct_recursive_types direct_recursive_bodies direct_recursive_definitions
    recursive_context recursive_identity recursive_reference recursive_bad_type recursive_bad_body
    recursive_signature_type template_fix_context TemplateBasicAst.map_def map mapi mapi_rec rev app
    TemplateBasicAst.dtype TemplateBasicAst.dbody TemplateBasicAst.dname TemplateBasicAst.rarg];
  heads_step.

(** The accepting oracle is a test stub, not a certified guard implementation.
    These examples exercise typed-body sequencing and oracle plumbing. *)
Example direct_recursive_accepts_checked_fix :
  recursive_run (fun _ _ _ => true) (Ast.tFix [recursive_identity] 0) ↦ Some recursive_signature_type.
Proof. recursive_exec. Qed.
Example direct_recursive_accepts_checked_cofix :
  recursive_run (fun _ _ _ => true) (Ast.tCoFix [recursive_identity] 0) ↦ Some recursive_signature_type.
Proof. recursive_exec. Qed.
Example direct_recursive_checks_recursive_reference :
  recursive_run (fun _ _ _ => true) (Ast.tFix [recursive_reference] 0) ↦ Some recursive_signature_type.
Proof. recursive_exec. Qed.
Example direct_recursive_rejects_guard :
  recursive_run (fun _ _ _ => false) (Ast.tFix [recursive_identity] 0) ↦ None.
Proof. recursive_exec. Qed.
Example direct_recursive_passes_kind_to_guard :
  recursive_run (fun is_cofix _ _ => is_cofix) (Ast.tFix [recursive_identity] 0) ↦ None.
Proof. recursive_exec. Qed.
Example direct_corecursive_passes_kind_to_guard :
  recursive_run (fun is_cofix _ _ => is_cofix) (Ast.tCoFix [recursive_identity] 0) ↦ Some recursive_signature_type.
Proof. recursive_exec. Qed.
Example direct_recursive_rejects_missing_index :
  recursive_run (fun _ _ _ => true) (Ast.tFix [recursive_identity] 1) ↦ None.
Proof. recursive_exec. Qed.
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
