(* Distributed under the terms of the MIT license. *)
(** Boolean proposals extend the existing numeric proposals. Neither proposal
    participates in validating its own function equations. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.TemplatePCUIC Require Import TemplateSyntaxEquality TemplateNatBooleanType.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts
 TemplateDirectCheck TemplateNatArithmeticBackend TemplateNatBooleanEvaluator TemplateCertifiedStrategy.
From Partial Require Import Partial Util.

Definition arithmetic_boolean_is_call expression :=
 match expression with arithmetic_boolean_literal _ _ => false | _ => true end.
Definition arithmetic_boolean_proposal declarations universes valid_sort valid_instance
 (q : template_split_request) : partial (option (template_split_response q)) :=
 match q as q return partial (option (template_split_response q)) with
 | split_compare context A s context' B r lhs rhs =>
   if arithmetic_context_same context context' && negb (Sort.is_sprop s) && negb (Sort.is_sprop r) &&
      eqb_template_term A B then
   match A with
   | Ast.tInd ({| inductive_mind := key;inductive_ind := 0 |} as family) [] =>
     match template_boolean_literal_type declarations family,
       arithmetic_boolean_reify lhs,arithmetic_boolean_reify rhs with
     | Some _,Some lhs_recipe,Some rhs_recipe =>
       if arithmetic_boolean_is_call lhs_recipe || arithmetic_boolean_is_call rhs_recipe then
        direct_bind (arithmetic_context_validate declarations universes valid_sort valid_instance context) (fun _ =>
        direct_bind (arithmetic_boolean_evaluate declarations universes valid_sort valid_instance family lhs_recipe) (fun a =>
        direct_bind (arithmetic_boolean_evaluate declarations universes valid_sort valid_instance family rhs_recipe) (fun b =>
         p_ret (Some (Some (Bool.eqb a b))))))
       else p_ret None
     | _,_,_ => p_ret None end
   | _ => p_ret None end
   else p_ret None
 | _ => p_ret None end.
Definition arithmetic_boolean_terms_selected declarations lhs rhs :=
   match arithmetic_boolean_reify lhs,arithmetic_boolean_reify rhs with
   | Some lhs,Some rhs => (arithmetic_boolean_is_call lhs || arithmetic_boolean_is_call rhs) && arithmetic_boolean_scalar_candidates_ready declarations lhs && arithmetic_boolean_scalar_candidates_ready declarations rhs
   | _,_ => false end.
Definition arithmetic_boolean_request_selected declarations (q : template_split_request) :=
 match q with
 | split_compare _ _ _ _ _ _ lhs rhs => arithmetic_boolean_terms_selected declarations lhs rhs
 | _ => false end.
Definition arithmetic_combined_proposal declarations universes valid_sort valid_instance q :=
 p_bind (arithmetic_compare_proposal declarations universes valid_sort valid_instance q) (fun result =>
   match result with Some _ => p_ret result | None =>
     arithmetic_boolean_proposal declarations universes valid_sort valid_instance q end).
Definition arithmetic_combined_request_selected declarations q :=
 arithmetic_request_selected declarations q || arithmetic_boolean_request_selected declarations q.
Definition arithmetic_combined_terms_selected declarations lhs rhs :=
 arithmetic_terms_selected declarations lhs rhs || arithmetic_boolean_terms_selected declarations lhs rhs.
Definition arithmetic_boolean_driver declarations universes valid_sort valid_instance :
 template_split_driver declarations universes :=
 template_shortcut_driver declarations universes (template_completed_backend declarations universes)
  (arithmetic_combined_proposal declarations universes valid_sort valid_instance)
  (arithmetic_combined_request_selected declarations) (arithmetic_combined_terms_selected declarations).
