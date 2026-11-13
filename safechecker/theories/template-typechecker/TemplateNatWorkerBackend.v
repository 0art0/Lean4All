(* Distributed under the terms of the MIT license. *)
(** Arithmetic proposals are validated against the frozen reference backend.
    The executable driver carries no mathematical assumptions; its refinement
    is established separately from the completed environment's ordinary laws. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Common Require NatLit.
From MetaRocq.Template Require Import Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts
 TemplateCertifiedStrategy TemplateDirectCheck TemplateDirectDeclarationCheck
 TemplateNatArithmeticEvaluator.
From Partial Require Import Partial Util.

From MetaRocq.SafeChecker Require Import TemplateNatArithmeticBackend TemplateNatBooleanBackend TemplateNatWorkerEvaluator.
Definition arithmetic_worker_is_call expression :=
 match expression with worker_numeric _ => false | worker_quotient _ _ _ _ | worker_remainder _ _ _ | worker_bits _ _ _ _ | worker_gcd _ _ _ | worker_shift_right _ _ _ => true end.
Definition arithmetic_worker_compare_proposal declarations universes valid_sort valid_instance
 (q : template_split_request) : partial (option (template_split_response q)) :=
 match q as q return partial (option (template_split_response q)) with
 | split_compare context A s context' B r lhs rhs =>
   if eqb_template_term lhs rhs then p_ret (Some (Some true)) else
   if arithmetic_context_same context context' && negb (Sort.is_sprop s) && negb (Sort.is_sprop r) &&
      eqb_template_term A B then
    match A with
    | Ast.tInd ind [] =>
      match arithmetic_worker_reify lhs, arithmetic_worker_reify rhs with
      | Some left_expression, Some right_expression =>
        if arithmetic_worker_is_call left_expression || arithmetic_worker_is_call right_expression then
         direct_bind (arithmetic_context_validate declarations universes valid_sort valid_instance context)
          (fun _ =>
         direct_bind (arithmetic_worker_evaluate declarations universes valid_sort valid_instance left_expression)
          (fun '(i,a) =>
         direct_bind (arithmetic_worker_evaluate declarations universes valid_sort valid_instance right_expression)
          (fun '(j,b) =>
           if eqb i ind && eqb j ind then p_ret (Some (Some (NatLit.eqb a b))) else p_ret None)))
        else p_ret None
      | _, _ => p_ret None
      end
    | _ => p_ret None
    end
   else p_ret None
 | _ => p_ret None
 end.

(** Pure selection keeps non-arithmetic requests on the exact original body,
    without allocating or forcing a partial proposal. Selection is advisory;
    a selected proposal must still pass all semantic validation. *)
Definition arithmetic_worker_request_selected (q : template_split_request) :=
 match q with
 | split_compare _ _ _ _ _ _ lhs rhs =>
   match arithmetic_worker_reify lhs, arithmetic_worker_reify rhs with
   | Some lhs, Some rhs => arithmetic_worker_is_call lhs || arithmetic_worker_is_call rhs
   | _, _ => false
   end
 | _ => false
 end.


Definition arithmetic_all_proposal declarations universes valid_sort valid_instance q :=
 p_bind (arithmetic_combined_proposal declarations universes valid_sort valid_instance q)
  (fun result => match result with Some answer => p_ret (Some answer)
   | None => arithmetic_worker_compare_proposal declarations universes valid_sort valid_instance q end).
Definition arithmetic_all_selected q := arithmetic_combined_request_selected q || arithmetic_worker_request_selected q.
Definition arithmetic_worker_driver declarations universes valid_sort valid_instance :
 template_split_driver declarations universes :=
 template_shortcut_driver declarations universes (template_completed_backend declarations universes)
  (arithmetic_all_proposal declarations universes valid_sort valid_instance) arithmetic_all_selected.
