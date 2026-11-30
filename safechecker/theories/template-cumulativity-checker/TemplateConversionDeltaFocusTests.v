(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionDeltaFree
  TemplateConversionDeltaFocus TemplateConversionDeltaFreeTests TemplateConversionDeltaHeightsTests
  TemplateConversionTestFixtures.
From Partial Require Import Partial.
Import ListNotations.
Local Open Scope string_scope.

Local Definition focus_env := UntypedRecursiveTests.recursive_projection_declarations ++ dh_env.
Local Definition expose :=
 TemplateDeltaFree.expose focus_env template_exact_universes [].
Ltac blocked_graph :=
 unfold expose, TemplateDeltaFree.expose, TemplateDeltaFree.run;
 lazymatch goal with
 | |- @computational_pfix ?Q ?R ?body ?q ↦ ?r =>
   apply (proj1 (@computational_pfix_graph_iff Q R body q r))
 end; solve_partial_graph.

Definition blocked_case c := match exposure_case c with
 | tCase ci p _ brs => tCase ci p c brs | other => other end.
Definition blocked_projection c := tProj UntypedRecursiveTests.recursive_projection c.
Definition blocked_fix c := tApp exposure_fix [c].

Example opaque_case_stops_at_its_scrutinee :
 expose (blocked_case (dh_const "high")) ↦ Some (blocked_case (dh_const "high")).
Proof. blocked_graph. Qed.
Example opaque_projection_stops_at_its_scrutinee :
 expose (blocked_projection (dh_const "high")) ↦ Some (blocked_projection (dh_const "high")).
Proof. blocked_graph. Qed.
Example opaque_fix_stops_at_its_recursive_argument :
 expose (blocked_fix (dh_const "high")) ↦ Some (blocked_fix (dh_const "high")).
Proof. blocked_graph. Qed.

Example case_scheduler_selects_the_higher_scrutinee :
 TemplateDeltaFocus.next dh_env
   (blocked_case (dh_const "high"),blocked_case (dh_const "middle")) =
 Some (blocked_case (dh_const "middle"),blocked_case (dh_const "middle")).
Proof. vm_compute. reflexivity. Qed.
Example projection_scheduler_selects_the_higher_scrutinee :
 TemplateDeltaFocus.next dh_env
   (blocked_projection (dh_const "high"),blocked_projection (dh_const "middle")) =
 Some (blocked_projection (dh_const "middle"),blocked_projection (dh_const "middle")).
Proof. vm_compute. reflexivity. Qed.
Example fix_scheduler_selects_the_higher_recursive_argument :
 TemplateDeltaFocus.next dh_env
   (blocked_fix (dh_const "high"),blocked_fix (dh_const "middle")) =
 Some (blocked_fix (dh_const "middle"),blocked_fix (dh_const "middle")).
Proof. vm_compute. reflexivity. Qed.

Example focused_schedule_stops_at_the_shared_case_scrutinee :
 TemplateDeltaFocus.schedule dh_env
   (blocked_case (dh_const "high"),blocked_case (dh_const "middle")) =
 Some (blocked_case (dh_const "middle"),blocked_case (dh_const "middle")).
Proof. vm_compute. reflexivity. Qed.
Example focused_schedule_stops_at_the_shared_fix_argument :
 TemplateDeltaFocus.schedule dh_env
   (blocked_fix (dh_const "high"),blocked_fix (dh_const "middle")) =
 Some (blocked_fix (dh_const "middle"),blocked_fix (dh_const "middle")).
Proof. vm_compute. reflexivity. Qed.

Definition focused_quot_decl kind : Env.global_decl := Env.ConstantDecl
 {| Env.cst_type := fold_right (fun _ body => tProd dh_binder dh_value body)
      dh_value (repeat tt 6);
    Env.cst_body := None; Env.cst_universes := Monomorphic_ctx;
    Env.cst_relevance := Relevant; Env.cst_quot := Some kind; Env.cst_height := 0; Env.cst_abbrev := false; Env.cst_opaque := false  |}.
Definition focused_quot_env :=
 [(dh_name "Quot.lift",focused_quot_decl MetaRocq.Common.Environment.QuotLift);
  (dh_name "Quot.ind",focused_quot_decl MetaRocq.Common.Environment.QuotInd)] ++ dh_env.
Definition focused_quot_universes : template_universe_comparison :=
 {| template_sort_compare := template_exact_universes.(template_sort_compare);
    template_sort_leq := template_exact_universes.(template_sort_leq);
    template_instance_compare := template_exact_universes.(template_instance_compare);
    template_instance_mask := fun _ => None;
    template_retroknowledge := template_exact_universes.(template_retroknowledge);
    template_quot_names := [dh_name "Quot.lift";dh_name "Quot.ind"] |}.
Definition blocked_quot_lift c := tApp (dh_const "Quot.lift") (repeat dh_value 5 ++ [c]).
Definition blocked_quot_ind c := tApp (dh_const "Quot.ind") (repeat dh_value 4 ++ [c]).
Local Definition expose_quot :=
 TemplateDeltaFree.expose focused_quot_env focused_quot_universes [].
Ltac blocked_quot_graph :=
 unfold expose_quot, TemplateDeltaFree.expose, TemplateDeltaFree.run;
 lazymatch goal with
 | |- @computational_pfix ?Q ?R ?body ?q ↦ ?r =>
   apply (proj1 (@computational_pfix_graph_iff Q R body q r))
 end; solve_partial_graph.
Example opaque_quot_lift_stops_at_its_matched_argument :
 expose_quot (blocked_quot_lift (dh_const "high")) ↦
 Some (blocked_quot_lift (dh_const "high")).
Proof. blocked_quot_graph. Qed.
Example opaque_quot_ind_stops_at_its_matched_argument :
 expose_quot (blocked_quot_ind (dh_const "high")) ↦
 Some (blocked_quot_ind (dh_const "high")).
Proof. blocked_quot_graph. Qed.
Example quot_lift_scheduler_selects_the_higher_matched_argument :
 TemplateDeltaFocus.next focused_quot_env
   (blocked_quot_lift (dh_const "high"),blocked_quot_lift (dh_const "middle")) =
 Some (blocked_quot_lift (dh_const "middle"),blocked_quot_lift (dh_const "middle")).
Proof. vm_compute. reflexivity. Qed.
Example quot_ind_scheduler_selects_the_higher_matched_argument :
 TemplateDeltaFocus.next focused_quot_env
   (blocked_quot_ind (dh_const "high"),blocked_quot_ind (dh_const "middle")) =
 Some (blocked_quot_ind (dh_const "middle"),blocked_quot_ind (dh_const "middle")).
Proof. vm_compute. reflexivity. Qed.

Definition transparent_quot_decl : Env.global_decl := Env.ConstantDecl
 {| Env.cst_type := dh_value; Env.cst_body := Some dh_value;
    Env.cst_universes := Monomorphic_ctx; Env.cst_relevance := Relevant;
    Env.cst_quot := Some MetaRocq.Common.Environment.QuotLift; Env.cst_height := 4; Env.cst_abbrev := false; Env.cst_opaque := false  |}.
Definition transparent_quot_env :=
 (dh_name "Quot.lift",transparent_quot_decl) :: focused_quot_env.
Example transparent_function_blocks_before_quotient_dispatch :
 TemplateDeltaFree.expose transparent_quot_env focused_quot_universes []
   (blocked_quot_lift (tCast (dh_const "high") Cast dh_value)) ↦
 Some (blocked_quot_lift (tCast (dh_const "high") Cast dh_value)).
Proof.
 unfold TemplateDeltaFree.expose, TemplateDeltaFree.run.
 lazymatch goal with
 | |- @computational_pfix ?Q ?R ?body ?q ↦ ?r =>
   apply (proj1 (@computational_pfix_graph_iff Q R body q r))
 end.
 solve_partial_graph.
Qed.
Example transparent_quotient_function_is_the_first_delta_blocker :
 TemplateDeltaFocus.focused_constant transparent_quot_env
   (blocked_quot_lift (dh_const "high")) = Some (dh_name "Quot.lift").
Proof. vm_compute. reflexivity. Qed.
