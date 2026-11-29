(* Distributed under the terms of the MIT license. *)
(** Operational controls for proposition-code checking. These fixtures do not
    assert that the environment checker accepted their declarations. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.SafeChecker Require Import TemplateNatBooleanFrameTests
 TemplateNatWorkerCodes TemplateNatWorkerBranch TemplateNatBooleanFrameValidation TemplateConversion
 TemplateDirectCheck TemplateDirectDeclarationTests.
From Partial Require Import Partial.
From MetaRocq.SafeChecker Require Import TemplateConversionSplitTotality TemplateDirectConversionModel.
Definition branch_other_key : kername := (MPfile [],"OtherFrameProposition").
Definition branch_other := Ast.tConst branch_other_key [].
Definition branch_declarations :=
 (branch_other_key, Ast.Env.ConstantDecl (frame_constant (Ast.tSort sSProp) Relevant)) :: frame_declarations.
Definition branch_codes lhs rhs := arithmetic_worker_codes_check branch_declarations frame_universes
 frame_sort_valid frame_instance_valid [] lhs rhs.
Ltac branch_exec :=
 cbv beta iota zeta delta [branch_codes arithmetic_worker_codes_check
 branch_declarations branch_other branch_other_key];
 lazymatch goal with
 | |- (if ?flag then _ else _) ↦ _ =>
   let computed := eval vm_compute in flag in change flag with computed;branch_exec
 | |- arithmetic_frame_infer _ _ _ _ _ _ ↦ _ =>
   unfold arithmetic_frame_infer;declaration_reduce_ifs;branch_exec
 | |- direct_check _ _ _ _ _ ↦ _ => unfold direct_check;branch_exec
 | |- direct_bind _ _ ↦ _ => unfold direct_bind;eapply hasdef_bind;[branch_exec|cbv beta iota;branch_exec]
 | |- p_bind _ _ ↦ _ => eapply hasdef_bind;[branch_exec|cbv beta iota;branch_exec]
 | _ => frame_exec
 end.
Example worker_identical_codes_are_checked :
 branch_codes frame_proposition frame_proposition ↦ Some tt.
Proof. branch_exec. Qed.
Example worker_code_beta_is_checked :
 branch_codes (Ast.mkApps frame_negate [frame_proposition]) frame_proposition ↦ Some tt.
Proof. branch_exec. Qed.
Example worker_distinct_proposition_codes_are_rejected :
 branch_codes frame_proposition branch_other ↦ None.
Proof. branch_exec. Qed.
Example worker_proof_is_not_a_proposition_code :
 branch_codes (Ast.tConst frame_proof_key []) (Ast.tConst frame_proof_key []) ↦ None.
Proof. branch_exec. Qed.
Example worker_disabled_sprop_refuses_code_check :
 arithmetic_worker_codes_check branch_declarations frame_universes
 (fun _ => false) frame_instance_valid [] frame_proposition frame_proposition ↦ None.
Proof. apply hasdef_ret. Qed.
