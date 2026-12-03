(* Distributed under the terms of the MIT license. *)
(** Finite execution certificates for the actual paired lazy-head loop. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateConversionDeltaFree TemplateConversionDeltaFreeTests
 TemplateConversionDeltaHeightsTests TemplateConversionTestFixtures
 TemplateConversionLazyHead TemplateConversionLazyHeadGraph TemplateConversionLazyHeadTestFixtures.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph
 UntypedLazyDeltaTests UntypedRecursiveTests UntypedOpaqueTests.
From Partial Require Import Util Partial PFix.
Import ListNotations.
Local Open Scope string_scope.

Definition loop_left := tApp ld_f [dh_value].
Definition loop_right := tApp ld_f [tSort Sort.type1].
Definition loop_ctor field := tApp (tConstruct recursive_record 0 []) [field].
Definition loop_fix target := tApp
 (tFix [{| dname := ld_name;
           dtype := tProd ld_name (tInd recursive_record []) (tSort Sort.type1);
           dbody := tLambda ld_name (tInd recursive_record []) target; rarg := 0 |}] 0)
 [loop_ctor dh_value].
Definition loop_cofix target := tProj recursive_projection
 (tCoFix [{| dname := ld_name; dtype := tInd recursive_record [];
            dbody := loop_ctor target; rarg := 0 |}] 0).
Definition loop_aliases hints :=
 [(dh_name "loop_iota",dh_decl (Some (exposure_case (dh_const "loop_projection"))) (hints 4));
  (dh_name "loop_projection",dh_decl (Some (recursive_project (dh_const "loop_fix"))) (hints 3));
  (dh_name "loop_fix",dh_decl (Some (loop_fix (dh_const "loop_cofix"))) (hints 2));
  (dh_name "loop_cofix",dh_decl (Some (loop_cofix loop_left)) (hints 1));
  (dh_name "loop_type",dh_decl (Some dh_value) (hints 1));
  (dh_name "loop_ctor",dh_decl (Some (loop_ctor loop_left)) (hints 1))].
Definition loop_declarations :=
 map (fun '(kn, decl) =>
   match decl with
   | Env.ConstantDecl cb =>
     (kn, Env.ConstantDecl
       {| Env.cst_type := cb.(Env.cst_type); Env.cst_body := cb.(Env.cst_body);
          Env.cst_universes := cb.(Env.cst_universes);
          Env.cst_relevance := cb.(Env.cst_relevance); Env.cst_quot := cb.(Env.cst_quot);
          Env.cst_height := 1; Env.cst_abbrev := cb.(Env.cst_abbrev); Env.cst_opaque := cb.(Env.cst_opaque) |})
   | Env.InductiveDecl _ => (kn, decl)
   end) recursive_projection_declarations.
Definition loop_env := List.app (loop_aliases (fun n=>n)) loop_declarations.
Definition loop_zero_env := List.app (loop_aliases (fun _=>0)) recursive_projection_declarations.
Definition loop_wrong_env := List.app (loop_aliases (fun n=>10-n)) loop_declarations.
Definition loop_yes (_ : Env.context) (_ _ : term) : partial (option bool) := p_ret (Some true).
Definition loop_no (_ : Env.context) (_ _ : term) : partial (option bool) := p_ret (Some false).
Definition loop_unknown (_ : Env.context) (_ _ : term) : partial (option bool) := p_ret None.
Definition loop_actual declarations Γ t u :=
 untyped_reference_conversion declarations template_exact_universes Γ t u.

Ltac loop_leaf :=
 first [progress cbn [loop_yes loop_no loop_unknown loop_actual]; loop_leaf
 | apply untyped_graph_value; solve_partial_graph].
Ltac loop_exec := paired_loop_exec loop_leaf.

Example repeated_delta_reenters_iota_projection_fix_and_cofix :
 TemplateLazyHead.run loop_env template_exact_universes loop_yes []
  (dh_const "loop_iota") loop_right ↦ Some true.
Proof. loop_exec. Qed.

Example demanded_case_scrutinee_is_unfolded_then_iota_reentered :
 TemplateLazyHead.run loop_env template_exact_universes loop_yes []
  (match exposure_case loop_left with
   | tCase ci p _ branches => tCase ci p (dh_const "loop_ctor") branches
   | other => other end) loop_right ↦ Some true.
Proof. loop_exec. Qed.

Example demanded_projection_scrutinee_is_unfolded_then_projection_reentered :
 TemplateLazyHead.run loop_env template_exact_universes loop_yes []
  (tProj recursive_projection (dh_const "loop_ctor")) loop_right ↦ Some true.
Proof. loop_exec. Qed.

Example demanded_fix_argument_is_unfolded_then_fix_reentered :
 TemplateLazyHead.run loop_env template_exact_universes loop_yes []
  (match loop_fix loop_left with
   | tApp function _ => tApp function [dh_const "loop_ctor"]
   | other => other end) loop_right ↦ Some true.
Proof. loop_exec. Qed.

Example failed_arguments_unfold_both_shared_functions :
 TemplateLazyHead.run loop_env template_exact_universes loop_no []
  loop_left loop_right ↦ Some true.
Proof. loop_exec. Qed.

Example unknown_arguments_unfold_both_shared_functions :
 TemplateLazyHead.run loop_env template_exact_universes loop_unknown []
  loop_left loop_right ↦ Some true.
Proof. loop_exec. Qed.

Example one_focused_side_against_a_nonconstant :
 TemplateLazyHead.run loop_env template_exact_universes loop_unknown []
  (dh_const "loop_type") dh_value ↦ Some true.
Proof. loop_exec. Qed.

Example zero_hints_defer_to_the_reference_comparator :
 TemplateLazyHead.run loop_zero_env template_exact_universes loop_unknown []
  (dh_const "loop_iota") loop_right ↦ None.
Proof. loop_exec. Qed.

Example increasing_wrong_hints_still_finish_the_repeated_delta_exposure_loop :
 TemplateLazyHead.run loop_wrong_env template_exact_universes loop_unknown []
  (dh_const "loop_iota") loop_right ↦ Some true.
Proof. loop_exec. Qed.

Example actual_reference_arguments_accept_after_repeated_delta_exposure :
 TemplateLazyHead.run loop_env template_exact_universes (loop_actual loop_env) []
  (dh_const "loop_iota") (tApp ld_f [recursive_alias]) ↦ Some true.
Proof. loop_exec. Qed.

Example public_recursive_comparator_reenters_all_four_head_reductions :
 untyped_conversion loop_env template_exact_universes []
  (dh_const "loop_iota") (tApp ld_f [recursive_alias]) ↦ Some true.
Proof. apply untyped_recursive_graph_value. recursive_graph. Qed.

From MetaRocq.SafeChecker Require Import TemplateDirectConversionModel TemplateStaged TemplateConversionRun.

Example completed_template_public_reenters_all_four_head_reductions :
 infer_template_backend_conversion loop_env template_exact_universes []
  (dh_const "loop_iota") (tApp ld_f [recursive_alias]) ↦ Some true.
Proof.
 cbn [infer_template_backend_conversion template_backend_prefer_split
      template_backend_driver template_completed_backend template_reference_backend].
 test_production_conversion.
Qed.

Definition loop_pending_signature : template_mutual_signature :=
 {| signature_finite := Finite; signature_npars := 0; signature_npars_rec := 0;
    signature_params := [];
    signature_bodies :=
     [{| signature_name := "loop_pending"; signature_indices := [];
         signature_sort := Sort.type0; signature_type := tSort Sort.type0;
         signature_relevance := Relevant |}];
    signature_universes := Monomorphic_ctx; signature_variance := None |}.
Definition loop_pending_declarations :=
 staged_push (fst ld_kn,"loop_pending") (template_pending loop_pending_signature) (stage_completed loop_env).
Definition loop_pending_environment := staged_completed_view loop_pending_declarations.
Section PendingLoop.
Local Instance loop_pending_backend :
 template_split_backend loop_pending_environment template_exact_universes :=
 staged_split_backend loop_pending_declarations template_exact_universes.

Example staged_template_public_reenters_all_four_head_reductions :
 infer_template_backend_conversion loop_pending_environment template_exact_universes []
  (dh_const "loop_iota") (tApp ld_f [recursive_alias]) ↦ Some true.
Proof.
 cbn [infer_template_backend_conversion template_backend_prefer_split
      template_backend_driver loop_pending_backend staged_split_backend template_reference_backend].
 test_production_conversion.
Qed.
End PendingLoop.
