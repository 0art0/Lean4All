(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionDeltaFocusStrict
 TemplateConversionDeltaFocusTests TemplateConversionDeltaHeightsTests.
Import ListNotations.
Local Open Scope string_scope.
Example registered_quotient_argument_is_demanded :
 TemplateDeltaStrictFocus.constant focused_quot_env focused_quot_universes
  (blocked_quot_lift (dh_const "high")) = Some (dh_name "high").
Proof. vm_compute. reflexivity. Qed.
Example unregistered_quotient_argument_is_not_demanded :
 TemplateDeltaStrictFocus.constant focused_quot_env template_exact_universes
  (blocked_quot_lift (dh_const "high")) = None.
Proof. vm_compute. reflexivity. Qed.
Example transparent_quotient_head_has_priority :
 TemplateDeltaStrictFocus.constant transparent_quot_env focused_quot_universes
  (blocked_quot_lift (dh_const "high")) = Some (dh_name "Quot.lift").
Proof. vm_compute. reflexivity. Qed.
Definition irrelevant_fix := tFix
 [{| dname := dh_binder;
     dtype := tProd {| binder_name := nAnon; binder_relevance := Irrelevant |} dh_value dh_value;
     dbody := dh_value; rarg := 0 |}] 0.
Example irrelevant_fix_argument_is_not_demanded :
 TemplateDeltaStrictFocus.constant dh_env template_exact_universes
  (tApp irrelevant_fix [dh_const "high"]) = None.
Proof. vm_compute. reflexivity. Qed.
Example missing_case_metadata_does_not_demand_the_scrutinee :
 TemplateDeltaStrictFocus.constant dh_env template_exact_universes
  (blocked_case (dh_const "high")) = None.
Proof. vm_compute. reflexivity. Qed.
Example projection_demands_its_scrutinee :
 TemplateDeltaStrictFocus.constant dh_env template_exact_universes
  (blocked_projection (dh_const "high")) = Some (dh_name "high").
Proof. vm_compute. reflexivity. Qed.
Example relevant_case_demands_its_scrutinee :
 TemplateDeltaStrictFocus.constant
  (UntypedRecursiveTests.recursive_projection_declarations ++ dh_env) template_exact_universes
  (blocked_case (dh_const "high")) = Some (dh_name "high").
Proof. vm_compute. reflexivity. Qed.
