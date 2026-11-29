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

Definition arithmetic_context_code (context : Ast.Env.context) :=
 map (fun d => (d.(TemplateBasicAst.decl_name),
               (d.(TemplateBasicAst.decl_body),d.(TemplateBasicAst.decl_type)))) context.
Definition arithmetic_context_same lhs rhs := eqb (arithmetic_context_code lhs) (arithmetic_context_code rhs).
Lemma arithmetic_context_code_injective lhs rhs :
 arithmetic_context_code lhs = arithmetic_context_code rhs -> lhs = rhs.
Proof.
 revert rhs. induction lhs as [|[name body type] lhs ih]; intros [|[name' body' type'] rhs];
  cbn [arithmetic_context_code]; try discriminate; [reflexivity|].
 intros [= names bodies types rest]. subst. f_equal. now apply ih.
Qed.
Lemma arithmetic_context_same_sound lhs rhs : arithmetic_context_same lhs rhs = true -> lhs = rhs.
Proof. intros same. apply arithmetic_context_code_injective. now apply eqb_eq. Qed.

Definition arithmetic_context_validate_reference declarations universes valid_sort valid_instance context :=
 direct_bind (direct_context declarations universes valid_sort valid_instance
   (fun _ _ _ => false) [] context) (fun _ =>
  p_ret (if arithmetic_context_same (direct_context_view declarations valid_instance context) context
    then Some tt else None)).
(** A context certificate is obtained only from the original validation.
    The equality-bearing argument fixes the computation for all namespace
    inputs. Native reuse may retain successful evidence for that exact input;
    it cannot supply a result from another validator or context. *)
Definition arithmetic_share_context declarations universes valid_sort valid_instance context
 (checked : {result : partial (option unit) |
   result = arithmetic_context_validate_reference declarations universes valid_sort valid_instance context}) :
 partial (option unit) := proj1_sig checked.

Lemma arithmetic_share_context_exact declarations universes valid_sort valid_instance context checked :
 arithmetic_share_context declarations universes valid_sort valid_instance context checked =
 arithmetic_context_validate_reference declarations universes valid_sort valid_instance context.
Proof. exact (proj2_sig checked). Qed.

Definition arithmetic_context_validate declarations universes valid_sort valid_instance context :=
 arithmetic_share_context declarations universes valid_sort valid_instance context
  (@exist _ (fun result => result = arithmetic_context_validate_reference declarations universes valid_sort valid_instance context) (arithmetic_context_validate_reference declarations universes valid_sort valid_instance context) eq_refl).

Definition arithmetic_is_call expression :=
 (** Scalar candidates also include unrelated type applications. Let ordinary
     delta reduction handle them alone; numeric operations and Boolean heads
     still evaluate their checked scalar operands. *)
 match expression with
 | arithmetic_literal _ _ | arithmetic_size_literal (Ast.tConst _ _) => false
 | arithmetic_size_literal raw =>
   match arithmetic_byte_constant raw with Some _ => true | None => false end
 | _ => true end.

Definition arithmetic_compare_proposal declarations universes valid_sort valid_instance
 (q : template_split_request) : partial (option (template_split_response q)) :=
 match q as q return partial (option (template_split_response q)) with
 | split_compare context A s context' B r lhs rhs =>
   if eqb_template_term lhs rhs then p_ret (Some (Some true)) else
   if arithmetic_context_same context context' && negb (Sort.is_sprop s) && negb (Sort.is_sprop r) &&
      eqb_template_term A B then
    match A with
    | Ast.tInd ind [] =>
      match arithmetic_reify lhs, arithmetic_reify rhs with
      | Some left_expression, Some right_expression =>
        if arithmetic_is_call left_expression || arithmetic_is_call right_expression then
         direct_bind (arithmetic_context_validate declarations universes valid_sort valid_instance context)
          (fun _ =>
         direct_bind (arithmetic_evaluate declarations universes valid_sort valid_instance left_expression)
          (fun '(i,a) =>
         direct_bind (arithmetic_evaluate declarations universes valid_sort valid_instance right_expression)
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
Definition arithmetic_terms_selected declarations lhs rhs :=
   match arithmetic_reify lhs, arithmetic_reify rhs with
   | Some lhs, Some rhs => (arithmetic_is_call lhs || arithmetic_is_call rhs) && arithmetic_scalar_candidates_ready declarations lhs && arithmetic_scalar_candidates_ready declarations rhs
   | _, _ => false
   end.
Definition arithmetic_request_selected declarations (q : template_split_request) :=
 match q with
 | split_compare _ _ _ _ _ _ lhs rhs => arithmetic_terms_selected declarations lhs rhs
 | _ => false
 end.

Definition arithmetic_driver declarations universes valid_sort valid_instance :
 template_split_driver declarations universes :=
 template_shortcut_driver declarations universes
   (template_completed_backend declarations universes)
   (arithmetic_compare_proposal declarations universes valid_sort valid_instance)
   (arithmetic_request_selected declarations) (arithmetic_terms_selected declarations).
