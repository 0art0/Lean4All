(* Distributed under the terms of the MIT license. *)
(** Completed executions of the additional generic validation pass. These
    fixtures test traversal and the nonuniform policy, not environment typing. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICNestedPositivityTests.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateNestedGenericBlock TemplateNestedGenericPositivity
 TemplateNestedGenericPositivityTests TemplateNestedPositivityTests
 TemplateNestedNonuniformCounterexample TemplateConversionTestFixtures.
From Partial Require Import Util Partial PFix.
Definition ngb_result i := Ast.tInd (mkInd (nested_test_kn "rose") i) [].
Definition ngb_constructor i field := Ast.tProd nested_test_name field (ngb_result i).
Definition ngb_run declarations bodies := template_nested_generic_block declarations
 (nested_test_kn "rose") [] (map (fun _ => 0) bodies) bodies.
Ltac generic_block_exec :=
 cbn [template_nested_generic_bodies template_nested_generic_constructors];
 first [apply hasdef_ret |
   lazymatch goal with
   | |- p_bind _ _ ↦ _ => eapply hasdef_bind; [generic_block_exec|generic_block_exec]
   end |
   apply template_nested_generic_graph_value; solve_partial_graph].
Example generic_block_accepts_mutual_bodies :
 ngb_run nt_declarations
 [[ngb_constructor 0 (nt_list (ngb_result 1))]; [ngb_constructor 1 (nt_list nt_self)]] ↦ true.
Proof. unfold ngb_run, template_nested_generic_block; generic_block_exec. Qed.
Example generic_block_accepts_safe_nonuniform :
 ngb_run ng_positive_quoted.1.(Ast.Env.declarations)
 [[ngb_constructor 0 (Ast.mkApps (Ast.tInd ng_positive_ind []) [nt_self;ng_unit])]] ↦ true.
Proof. unfold ngb_run, template_nested_generic_block; generic_block_exec. Qed.
Example generic_block_rejects_later_unsafe_constructor :
 ngb_run nnc_quoted.1.(Ast.Env.declarations)
 [[ngb_result 0]; [ngb_result 1;
   ngb_constructor 1 (Ast.mkApps (Ast.tInd nnc_ind []) [nt_self;nnc_identity])]] ↦ false.
Proof. unfold ngb_run, template_nested_generic_block; generic_block_exec. Qed.
Example generic_block_rejects_wrong_mutual_result :
 ngb_run [] [[ngb_result 0]; [ngb_result 0]] ↦ false.
Proof. unfold ngb_run, template_nested_generic_block; generic_block_exec. Qed.
