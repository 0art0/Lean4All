(* Distributed under the terms of the MIT license. *)
(** Execution tests for the two-context experiment. These are raw syntax
    fixtures; general soundness and totality are not asserted by these tests. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTests
 TemplateConversionPartial TemplateConversionPartialTests TemplateConversionTwoContexts.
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
   apply (@observe_graph template_split_request template_split_response body 128 query result);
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
