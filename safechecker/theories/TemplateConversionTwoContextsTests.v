(* Distributed under the terms of the MIT license. *)
(** Execution tests for the two-context checker. These are raw syntax
    fixtures; general soundness and totality are not asserted by these tests. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTests
 TemplateConversionPartial TemplateConversionPartialTests TemplateConversionTwoContexts TemplateConversionTwoContextsGraph.
From Partial Require Import Partial PFix.
From Stdlib Require Import ssreflect.
Set Default Goal Selector "!".

Definition split_function_type := direct_arrow direct_B direct_B.
Definition split_type_alias A := Ast.tLetIn direct_name A (Ast.tSort Sort.type0) (Ast.tRel 0).
Definition split_record_context A := [Ast.Env.vass direct_name (direct_parameterized_type A)].
Definition split_projected_function := Ast.tProj direct_parameterized_projection (Ast.tRel 0).
Definition split_body := TemplateSplit.step direct_parameterized_env template_exact_universes.

Ltac split_graph :=
 match goal with
 | |- graph ?body ?query ?result =>
   apply (@observe_graph template_split_request template_split_response body 512 query result);
   vm_compute; reflexivity
 end.

(** The two inferred field types differ syntactically and are obtained from
    different contexts. Their product exposures agree after zeta reduction. *)
Example split_left_projection_type :
 graph split_body (split_local (request_infer (split_record_context split_function_type)
   split_projected_function)) (Some split_function_type).
Proof. split_graph. Qed.
Example split_right_projection_type :
 graph split_body (split_local (request_infer (split_record_context (split_type_alias split_function_type))
   split_projected_function)) (Some (split_type_alias split_function_type)).
Proof. split_graph. Qed.
Example split_right_projection_product :
 graph split_body (split_local (request_whnf
   (split_record_context (split_type_alias split_function_type)) (split_type_alias split_function_type)))
   (Some split_function_type).
Proof. split_graph. Qed.

Definition split_domain_alias_type := direct_arrow (split_type_alias direct_B) direct_B.
Example split_right_projection_domain :
 graph split_body (split_local (request_infer (split_record_context split_domain_alias_type)
   split_projected_function)) (Some split_domain_alias_type).
Proof. split_graph. Qed.
Example split_right_product_keeps_domain :
 graph split_body (split_local (request_whnf (split_record_context split_domain_alias_type)
   split_domain_alias_type)) (Some split_domain_alias_type).
Proof. split_graph. Qed.

Definition split_projection_application_request rhs :=
 split_compare (split_record_context split_function_type) direct_B Sort.type0
   (split_record_context split_domain_alias_type) direct_B Sort.type0
   (Ast.mkApps split_projected_function [direct_true])
   (Ast.mkApps split_projected_function [rhs]).

Example split_projected_application_accepts :
 graph split_body (split_projection_application_request (Ast.tConst direct_alias_kn [])) (Some true).
Proof. split_graph. Qed.
Example split_projected_application_rejects :
 graph split_body (split_projection_application_request direct_false) (Some false).
Proof. split_graph. Qed.

Definition split_long_function_type := direct_arrow direct_B split_function_type.
Definition split_long_application_request :=
 split_compare (split_record_context split_long_function_type) direct_B Sort.type0
   (split_record_context (split_type_alias split_long_function_type)) direct_B Sort.type0
   (Ast.mkApps split_projected_function [direct_true;direct_false])
   (Ast.mkApps split_projected_function [Ast.tConst direct_alias_kn [];direct_false]).
Example split_projected_spine_accepts : graph split_body split_long_application_request (Some true).
Proof. split_graph. Qed.

(** The second argument's domain uses each side's own first argument. *)
Definition split_dependent_function_type := Ast.tProd direct_name (Ast.tSort Sort.type0)
  (direct_arrow (Ast.tRel 0) (Ast.tRel 1)).
Definition split_dependent_context := [Ast.Env.vass direct_name split_dependent_function_type].
Definition split_dependent_request :=
 split_compare split_dependent_context direct_B Sort.type0 split_dependent_context
   (split_type_alias direct_B) Sort.type0
   (Ast.mkApps (Ast.tRel 0) [direct_B;direct_true])
   (Ast.mkApps (Ast.tRel 0) [split_type_alias direct_B;Ast.tConst direct_alias_kn []]).
Example split_dependent_spine_accepts : graph split_body split_dependent_request (Some true).
Proof. split_graph. Qed.

(** Exercise the partial fixed point itself using an opaque graph witness. *)
Example split_projected_spine_computes :
 value (template_split_run direct_parameterized_env template_exact_universes split_long_application_request)
   (ex_intro _ _ split_projected_spine_accepts) = Some true.
Proof. lazy. reflexivity. Qed.

(** Different convertible binder domains force inference in the two extended
    contexts. Two aliases prevent the one-step syntax shortcut from settling it. *)
Definition split_double_alias A := split_type_alias (split_type_alias A).
Definition split_type_family := direct_arrow direct_B (Ast.tSort Sort.type0).
Definition split_type_family' := direct_arrow (split_double_alias direct_B) (Ast.tSort Sort.type0).
Definition split_product_left := Ast.tProd direct_name split_type_family
 (Ast.mkApps (Ast.tRel 0) [direct_true]).
Definition split_product_right := Ast.tProd direct_name split_type_family'
 (Ast.mkApps (Ast.tRel 0) [Ast.tConst direct_alias_kn []]).

Example split_products_need_recursive_comparison :
 template_partial_shortcut split_product_left split_product_right = false.
Proof. reflexivity. Qed.
Example split_product_right_binder_type :
 graph (TemplateSplit.step direct_env template_exact_universes)
   (split_local (request_infer [Ast.Env.vass direct_name split_type_family'] (Ast.tRel 0)))
   (Some split_type_family').
Proof. split_graph. Qed.
Example split_products_preserve_both_binders :
 graph (TemplateSplit.step direct_env template_exact_universes)
   (split_compare [] (Ast.tSort Sort.type0) (Sort.super Sort.type0)
     [] (Ast.tSort Sort.type0) (Sort.super Sort.type0) split_product_left split_product_right) (Some true).
Proof. split_graph. Qed.

Definition split_record_left := direct_parameterized_type direct_B.
Definition split_record_right := direct_parameterized_type (split_double_alias direct_B).
Example split_record_eta_uses_both_parameters :
 graph split_body (split_compare [Ast.Env.vass direct_name split_record_left] split_record_left Sort.type0
   [Ast.Env.vass direct_name split_record_right] split_record_right Sort.type0
   (Ast.tRel 0) (direct_parameterized_box (split_double_alias direct_B)
     (Ast.tProj direct_parameterized_projection (Ast.tRel 0)))) (Some true).
Proof. split_graph. Qed.
Example split_record_fields_reject :
 graph split_body (split_compare [] split_record_left Sort.type0 [] split_record_right Sort.type0
   (direct_parameterized_box direct_B direct_true)
   (direct_parameterized_box (split_double_alias direct_B) direct_false)) (Some false).
Proof. split_graph. Qed.

Definition split_case_predicate A indices : Ast.predicate Ast.term :=
 {| Ast.puinst := []; Ast.pparams := [A]; Ast.pcontext := [direct_name];
    Ast.preturn := A; Ast.pinvert := indices |}.
Definition split_identity_let A t := Ast.tLetIn direct_name t A (Ast.tRel 0).
Definition split_case_term A indices term :=
 Ast.tCase direct_parameterized_case_info (split_case_predicate A indices) (Ast.tRel 0)
   [direct_field_branch term].
Definition split_case_context A := [Ast.Env.vass direct_name (direct_parameterized_variant_type A)].
Definition split_case_request indices indices' :=
 split_compare (split_case_context direct_B) direct_B Sort.type0
   (split_case_context (split_double_alias direct_B)) (split_double_alias direct_B) Sort.type0
   (split_case_term direct_B indices (Ast.tRel 0))
   (split_case_term (split_double_alias direct_B) indices'
     (split_identity_let (split_double_alias direct_B)
       (split_identity_let (split_double_alias direct_B) (Ast.tRel 0)))).

Example split_case_branch_right_context :
 (match template_inductive direct_parameterized_case_env direct_parameterized_variant with
  | Some (md,id) =>
    match nth_error id.(Ast.Env.ind_ctors) 0 with
    | Some cd => template_fields_context direct_parameterized_variant [] md cd
        [split_double_alias direct_B] [direct_name]
    | None => None
    end
  | None => None end) =
 Some [Ast.Env.vass direct_name (split_double_alias direct_B)].
Proof. reflexivity. Qed.
Example split_cases_preserve_both_branch_contexts :
 graph (TemplateSplit.step direct_parameterized_case_env template_exact_universes)
   (split_case_request (Some []) (Some [])) (Some true).
Proof. split_graph. Qed.
Example split_cases_without_stored_indices :
 graph (TemplateSplit.step direct_parameterized_case_env template_exact_universes)
   (split_case_request None None) (Some true).
Proof. split_graph. Qed.
Example split_cases_with_one_stored_index_vector :
 graph (TemplateSplit.step direct_parameterized_case_env template_exact_universes)
   (split_case_request (Some []) None) (Some true).
Proof. split_graph. Qed.

Definition split_fix_block A body : TemplateBasicAst.mfixpoint Ast.term :=
 [{| TemplateBasicAst.dname := direct_name; TemplateBasicAst.dtype := direct_arrow A A;
     TemplateBasicAst.dbody := Ast.tLambda direct_name A body; TemplateBasicAst.rarg := 0 |}].
Definition split_fix_request body :=
 split_compare direct_value_context direct_B Sort.type0
   [Ast.Env.vass direct_name (split_double_alias direct_B)] (split_double_alias direct_B) Sort.type0
   (Ast.mkApps (Ast.tFix (split_fix_block direct_B direct_true) 0) [Ast.tRel 0])
   (Ast.mkApps (Ast.tFix (split_fix_block (split_double_alias direct_B) body) 0) [Ast.tRel 0]).
Example split_fix_blocks_keep_declared_types :
 graph (TemplateSplit.step direct_env template_exact_universes)
   (split_fix_request (Ast.tConst direct_alias_kn [])) (Some true).
Proof. split_graph. Qed.
Example split_fix_blocks_reject_body_difference :
 graph (TemplateSplit.step direct_env template_exact_universes)
   (split_fix_request direct_false) (Some false).
Proof. split_graph. Qed.

Definition split_cofix_block A body : TemplateBasicAst.mfixpoint Ast.term :=
 [{| TemplateBasicAst.dname := direct_name; TemplateBasicAst.dtype := A;
     TemplateBasicAst.dbody := Ast.mkApps (Ast.tConstruct direct_coind 0 []) [body];
     TemplateBasicAst.rarg := 0 |}].
Example split_cofix_blocks_keep_declared_types :
 graph (TemplateSplit.step direct_env template_exact_universes)
   (split_compare [] direct_C Sort.type0 [] (split_double_alias direct_C) Sort.type0
     (Ast.tCoFix (split_cofix_block direct_C direct_true) 0)
     (Ast.tCoFix (split_cofix_block (split_double_alias direct_C) (Ast.tConst direct_alias_kn [])) 0)) (Some true).
Proof. split_graph. Qed.


Example split_inferred_entry_accepts :
 infer_template_conversion_split direct_env template_exact_universes []
   (Ast.mkApps direct_id [direct_true]) direct_true ↦ Some true.
Proof.
 eapply template_split_infer_entry with (A := direct_B) (B := direct_B)
   (s := subst_instance_sort [] Sort.type0) (r := subst_instance_sort [] Sort.type0) (agreement := true).
 all: try solve [split_graph].
 apply template_split_graph_value. split_graph.
Qed.

Example split_inferred_entry_checks_types_before_values :
 infer_template_conversion_split direct_env template_exact_universes []
   direct_true (Ast.tSort Sort.type0) ↦ Some false.
Proof.
 eapply template_split_infer_entry with (A := direct_B) (B := Ast.tSort (Sort.super Sort.type0))
   (s := subst_instance_sort [] Sort.type0) (r := Sort.super (Sort.super Sort.type0)) (agreement := false).
 all: try solve [split_graph].
 apply hasdef_ret.
Qed.
