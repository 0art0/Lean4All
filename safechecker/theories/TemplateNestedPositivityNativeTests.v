(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import PCUICNativeTypingReification
 TemplateNestedPositivity TemplateIndCheck TemplateConversion TemplateConversionTestFixtures TemplateNestedPositivityNativeData TemplateNestedPositivityNativeTraces PartialFixpointGraph.
From Partial Require Import Util Partial PFix.

(** Decode untrusted postfix call trees. Each use below checks every call and
    computed answer through trace_run_sound; the encoding adds no assumption. *)
Fixpoint native_trace_decode (bytes:bytestring.String.t) (stack:list test_trace) : option test_trace :=
 match bytes with
 | bytestring.String.EmptyString => match stack with [trace] => Some trace | _ => None end
 | bytestring.String.String bit rest =>
   if eqb bit "0"%byte then native_trace_decode rest (trace_ret::stack)
   else if eqb bit "1"%byte then
     match stack with
     | continuation::called::stack => native_trace_decode rest (trace_call called continuation::stack)
     | _ => None end
   else None
 end.
Definition native_constructor_traces := Eval vm_compute in
 map (fun data=>match native_trace_decode data [] with Some trace=>trace | None=>trace_ret end)
 native_constructor_trace_data.
Ltac native_nested_exec index :=
 unfold nt_native_check, template_nested_positive_constructor;
 apply template_nested_positivity_graph_value;
 apply orec_returns_graph, (trace_run_sound _ (List.nth index native_constructor_traces trace_ret));
 vm_compute; reflexivity.

Definition nt_native_type_Rel := Eval vm_compute in
 List.nth 0 nt_native_types (Ast.tSort Sort.type0).
Example native_Rel_executes : nt_native_check nt_native_type_Rel ↦ true.
Proof. native_nested_exec 0. Qed.

Definition nt_native_type_Sort := Eval vm_compute in
 List.nth 1 nt_native_types (Ast.tSort Sort.type0).
Example native_Sort_executes : nt_native_check nt_native_type_Sort ↦ true.
Proof. native_nested_exec 1. Qed.

Definition nt_native_type_Prod := Eval vm_compute in
 List.nth 2 nt_native_types (Ast.tSort Sort.type0).
Example native_Prod_executes : nt_native_check nt_native_type_Prod ↦ true.
Proof. native_nested_exec 2. Qed.

Definition nt_native_type_Lambda := Eval vm_compute in
 List.nth 3 nt_native_types (Ast.tSort Sort.type0).
Example native_Lambda_executes : nt_native_check nt_native_type_Lambda ↦ true.
Proof. native_nested_exec 3. Qed.

Definition nt_native_type_LetIn := Eval vm_compute in
 List.nth 4 nt_native_types (Ast.tSort Sort.type0).
Example native_LetIn_executes : nt_native_check nt_native_type_LetIn ↦ true.
Proof. native_nested_exec 4. Qed.

Definition nt_native_type_App := Eval vm_compute in
 List.nth 5 nt_native_types (Ast.tSort Sort.type0).
Example native_App_executes : nt_native_check nt_native_type_App ↦ true.
Proof. native_nested_exec 5. Qed.

Definition nt_native_type_Const := Eval vm_compute in
 List.nth 6 nt_native_types (Ast.tSort Sort.type0).
Example native_Const_executes : nt_native_check nt_native_type_Const ↦ true.
Proof. native_nested_exec 6. Qed.

Definition nt_native_type_Ind := Eval vm_compute in
 List.nth 7 nt_native_types (Ast.tSort Sort.type0).
Example native_Ind_executes : nt_native_check nt_native_type_Ind ↦ true.
Proof. native_nested_exec 7. Qed.

Definition nt_native_type_Construct := Eval vm_compute in
 List.nth 8 nt_native_types (Ast.tSort Sort.type0).
Example native_Construct_executes : nt_native_check nt_native_type_Construct ↦ true.
Proof. native_nested_exec 8. Qed.

Definition nt_native_type_Case := Eval vm_compute in
 List.nth 9 nt_native_types (Ast.tSort Sort.type0).
Example native_Case_executes : nt_native_check nt_native_type_Case ↦ true.
Proof. native_nested_exec 9. Qed.

Definition nt_native_type_Proj := Eval vm_compute in
 List.nth 10 nt_native_types (Ast.tSort Sort.type0).
Example native_Proj_executes : nt_native_check nt_native_type_Proj ↦ true.
Proof. native_nested_exec 10. Qed.

Definition nt_native_type_Fix := Eval vm_compute in
 List.nth 11 nt_native_types (Ast.tSort Sort.type0).
Example native_Fix_executes : nt_native_check nt_native_type_Fix ↦ true.
Proof. native_nested_exec 11. Qed.

Definition nt_native_type_CoFix := Eval vm_compute in
 List.nth 12 nt_native_types (Ast.tSort Sort.type0).
Example native_CoFix_executes : nt_native_check nt_native_type_CoFix ↦ true.
Proof. native_nested_exec 12. Qed.

Definition nt_native_type_Prim := Eval vm_compute in
 List.nth 13 nt_native_types (Ast.tSort Sort.type0).
Example native_Prim_executes : nt_native_check nt_native_type_Prim ↦ true.
Proof. native_nested_exec 13. Qed.

Definition nt_native_type_Cumul := Eval vm_compute in
 List.nth 14 nt_native_types (Ast.tSort Sort.type0).
Example native_Cumul_executes : nt_native_check nt_native_type_Cumul ↦ true.
Proof. native_nested_exec 14. Qed.

Definition nt_native_type_Up := Eval vm_compute in
 List.nth 15 nt_native_types (Ast.tSort Sort.type0).
Example native_Up_executes : nt_native_check nt_native_type_Up ↦ true.
Proof. native_nested_exec 15. Qed.

Definition nt_native_type_Raise := Eval vm_compute in
 List.nth 16 nt_native_types (Ast.tSort Sort.type0).
Example native_Raise_executes : nt_native_check nt_native_type_Raise ↦ true.
Proof. native_nested_exec 16. Qed.

Definition nt_native_type_Lower := Eval vm_compute in
 List.nth 17 nt_native_types (Ast.tSort Sort.type0).
Example native_Lower_executes : nt_native_check nt_native_type_Lower ↦ true.
Proof. native_nested_exec 17. Qed.

Theorem native_typing_all_constructors_execute :
 All (fun t => nt_native_check t ↦ true) nt_native_types.
Proof.
 apply All_cons; [exact native_Rel_executes |].
 apply All_cons; [exact native_Sort_executes |].
 apply All_cons; [exact native_Prod_executes |].
 apply All_cons; [exact native_Lambda_executes |].
 apply All_cons; [exact native_LetIn_executes |].
 apply All_cons; [exact native_App_executes |].
 apply All_cons; [exact native_Const_executes |].
 apply All_cons; [exact native_Ind_executes |].
 apply All_cons; [exact native_Construct_executes |].
 apply All_cons; [exact native_Case_executes |].
 apply All_cons; [exact native_Proj_executes |].
 apply All_cons; [exact native_Fix_executes |].
 apply All_cons; [exact native_CoFix_executes |].
 apply All_cons; [exact native_Prim_executes |].
 apply All_cons; [exact native_Cumul_executes |].
 apply All_cons; [exact native_Up_executes |].
 apply All_cons; [exact native_Raise_executes |].
 apply All_cons; [exact native_Lower_executes |].
 apply All_nil.
Qed.

Theorem native_typing_block_executes :
 template_nested_positive_block nt_native_prefix native_owner.(inductive_mind) nt_native_block ↦ true.
Proof. apply nt_native_block_from_constructors. exact native_typing_all_constructors_execute. Qed.

(** Extraction keeps the worker and erases only its finite-domain witness. *)
Definition nt_native_extracted_result := value
 (template_nested_positive_block nt_native_prefix native_owner.(inductive_mind) nt_native_block)
 (proj1 native_typing_block_executes).
