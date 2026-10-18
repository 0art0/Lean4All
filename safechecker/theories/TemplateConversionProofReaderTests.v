(* Distributed under the terms of the MIT license. *)
(** Uniform source bounds for reads hidden by proof erasure. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTests
 TemplateConversionStructuralReaderOrder TemplateMetadataCompleteness.
From MetaRocq.SafeChecker Require Import TemplateConversionLiteralReader.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

Definition direct_erased_reader_context := [Ast.Env.vass direct_irrelevant_name direct_P].
Definition direct_erased_reader depth :=
 template_ignored_reader_source direct_name direct_B direct_false depth 0.

(** The bound is proved for every depth, independently of the size of a
    normal form of the proof. *)
Theorem direct_erased_reader_bound depth fuel :
 (2 * depth + 1 <= fuel)%nat ->
 direct_type fuel direct_erased_reader_context (direct_erased_reader depth) = Some direct_P.
Proof.
 intro enough. eapply template_ignored_reader_source_bound.
 - intro n. reflexivity.
 - reflexivity.
 - reflexivity.
 - exact enough.
Qed.

Theorem direct_erased_reader_literal_bound depth :
 template_literal_infer direct_env (template_reader_height (direct_erased_reader depth))
   direct_erased_reader_context (direct_erased_reader depth) = Some direct_P.
Proof.
 eapply template_ignored_reader_source_literal_height.
 - intro n. reflexivity.
 - reflexivity.
 - reflexivity.
Qed.

Definition direct_proof_argument_fix : TemplateBasicAst.mfixpoint Ast.term :=
 [{| TemplateBasicAst.dname := direct_name;
     TemplateBasicAst.dtype := Ast.tProd direct_irrelevant_name direct_P direct_B;
     TemplateBasicAst.dbody := Ast.tLambda direct_irrelevant_name direct_P direct_true;
     TemplateBasicAst.rarg := 0 |}].
Definition direct_fix_erased_reader depth :=
 Ast.mkApps (Ast.tFix direct_proof_argument_fix 0) [direct_erased_reader depth].

(** The evaluator reads the recursive binder's relevance from the declared
    type, so the proof argument is never inspected, whatever its depth. *)
Theorem direct_fix_erased_reader_converges depth :
 eventually (fun fuel => direct_head fuel direct_erased_reader_context
   (direct_fix_erased_reader depth) = Some (direct_fix_erased_reader depth)).
Proof.
 exact (template_raw_irrelevant_fix_eventually direct_env template_exact_universes
   direct_erased_reader_context direct_proof_argument_fix 0 [direct_erased_reader depth] 0
   (Ast.tLambda direct_irrelevant_name direct_P direct_true) (direct_erased_reader depth)
   eq_refl eq_refl eq_refl).
Qed.

(** The argument is not read at all: even an evar, which has no inferred
    type, leaves the fixpoint stuck at the smallest budget. *)
Example direct_irrelevant_fix_ignores_argument :
 direct_head 2 [] (Ast.mkApps (Ast.tFix direct_proof_argument_fix 0) [Ast.tEvar 0 []]) =
 Some (Ast.mkApps (Ast.tFix direct_proof_argument_fix 0) [Ast.tEvar 0 []]).
Proof. vm_compute. reflexivity. Qed.

Example direct_fix_erased_reader_executes :
 direct_head 32 direct_erased_reader_context (direct_fix_erased_reader 12) =
 Some (direct_fix_erased_reader 12).
Proof. vm_compute. reflexivity. Qed.

Example direct_fix_erased_reader_is_recognized :
 match template_literal_irrelevant_fix_progress direct_env template_exact_universes
   direct_erased_reader_context direct_proof_argument_fix 0 [direct_erased_reader 12] with
 | Some _ => true
 | None => false
 end = true.
Proof. vm_compute. reflexivity. Qed.

(** A relevant recursive argument can be a blocked application rather than
    a variable. Only its head is exposed; its type is never read. *)
Definition direct_blocked_argument := Ast.mkApps (Ast.tRel 0) [direct_true].
Definition direct_fix_blocked_application :=
 Ast.mkApps (Ast.tFix (direct_fix direct_true) 0) [direct_blocked_argument].

Example direct_blocked_application_reader_is_recognized :
 match template_literal_argument_progress direct_env template_exact_universes
   direct_function_context direct_blocked_argument with
 | Some _ => true
 | None => false
 end = true.
Proof. vm_compute. reflexivity. Qed.

Example direct_fix_blocked_application_is_recognized :
 match template_literal_stuck_fix_progress direct_env template_exact_universes
   direct_function_context (direct_fix direct_true) 0 [direct_blocked_argument] 0
   (Ast.tLambda direct_name direct_B direct_true) direct_blocked_argument
   eq_refl eq_refl eq_refl with
 | Some _ => true
 | None => false
 end = true.
Proof. vm_compute. reflexivity. Qed.

Theorem direct_fix_blocked_application_converges :
 eventually (fun fuel => direct_head fuel direct_function_context
   direct_fix_blocked_application = Some direct_fix_blocked_application).
Proof.
 eapply (template_raw_stuck_fix_eventually direct_env template_exact_universes
   direct_function_context (direct_fix direct_true) 0 [direct_blocked_argument] 0
   (Ast.tLambda direct_name direct_B direct_true) direct_blocked_argument); try reflexivity.
 exists 3. intros [|[|[|fuel]]] enough; try lia. reflexivity.
Qed.

Example direct_fix_blocked_application_executes :
 direct_head 16 direct_function_context direct_fix_blocked_application =
 Some direct_fix_blocked_application.
Proof. vm_compute. reflexivity. Qed.
