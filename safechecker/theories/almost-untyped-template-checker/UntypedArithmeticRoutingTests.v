(* Distributed under the terms of the MIT license. *)
(** The real arithmetic driver must retain the recursive argument-first
    policy for requests its arithmetic selector does not recognize.

    This is deliberately an operational routing fixture: [nested_f] has
    a body naming an absent constant, so eager head evaluation fails. The
    independently checked pipeline examples cover well-typed environments.
    The finite public execution below therefore tests more than a driver
    preference flag. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTestFixtures TemplateConversionTwoContexts TemplateConversionBackend TemplateCertifiedStrategy
 TemplateNatArithmeticEvaluator TemplateNatWorkerBackend TemplateNatZeroHead TemplateNatZeroNumeral.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph
 UntypedRecursiveTests UntypedNestedArgumentFixtures.
From Partial Require Import Util Partial PFix.
Import ListNotations.
Module R := NestedArgumentFixture.

Definition routing_natural := {| inductive_mind := R.kn "Nat"; inductive_ind := 0 |}.
Definition routing_fin := {| inductive_mind := R.kn "Fin"; inductive_ind := 0 |}.
Definition routing_fin_projection :=
 {| proj_ind := routing_fin; proj_npars := 1; proj_arg := 0 |}.
Definition routing_exposed_projection :=
 Ast.tProj routing_fin_projection
   (Ast.tApp (Ast.tConstruct routing_fin 0 [])
     [Ast.tNat routing_natural (NatLit.of_N 4294967296);
      Ast.tNat routing_natural (NatLit.of_N 109); R.value]).

(** Candidate and scheduling tests only; public Lean fixtures below supply
    genuinely typed source environments. *)
Example successor_numeral_remains_a_compact_candidate :
 arithmetic_scalar_candidate
   (Ast.tApp (Ast.tConstruct routing_natural 1 [])
     [Ast.tNat routing_natural (NatLit.of_N 1000000)]) =
 Some (routing_natural,NatLit.of_N 1000001).
Proof. vm_compute. reflexivity. Qed.

Example successor_candidate_checks_the_operand_family :
 arithmetic_scalar_candidate
   (Ast.tApp (Ast.tConstruct routing_fin 1 [])
     [Ast.tNat routing_natural (NatLit.of_N 1000000)]) = None.
Proof. vm_compute. reflexivity. Qed.

Example exposed_projection_precedes_arithmetic_inference :
 arithmetic_all_terms_selected [] routing_exposed_projection
   (Ast.tNat routing_natural (NatLit.of_N 110)) = false.
Proof. reflexivity. Qed.

Example exposed_projection_is_detected_on_either_side :
 arithmetic_all_terms_selected [] (Ast.tNat routing_natural (NatLit.of_N 110))
   routing_exposed_projection = false.
Proof. reflexivity. Qed.

Example nested_exposed_projection_can_reduce_first :
 arithmetic_projection_redex (Ast.tProj routing_fin_projection
   routing_exposed_projection) = true.
Proof. reflexivity. Qed.

Definition routing_byte_projection :=
 Ast.tProj routing_fin_projection
   (Ast.tApp (Ast.tConstruct routing_fin 0 [])
     [Ast.tNat routing_natural (NatLit.of_N 256);
      Ast.tNat routing_natural (NatLit.of_N 109); R.value]).
Example byte_projection_keeps_its_certified_worker_proposal :
 arithmetic_all_terms_selected [] routing_byte_projection
   (Ast.tNat routing_natural (NatLit.of_N 110)) = true.
Proof. vm_compute. reflexivity. Qed.
Example word_projection_keeps_the_large_bound_guard :
 arithmetic_small_projection_redex routing_exposed_projection = false.
Proof. vm_compute. reflexivity. Qed.

Definition routing_arithmetic_driver :=
 arithmetic_worker_driver R.routing_environment template_exact_universes
   (fun _ => false) (fun _ _ => false).
Local Existing Instance routing_arithmetic_driver.

(** The proposal still declines expensive projection inference, but execution
    keeps the arithmetic-aware recursive driver underneath the projection. *)
Example exposed_projection_retains_certified_execution :
 @template_backend_execute_selected R.routing_environment template_exact_universes
   routing_arithmetic_driver (split_local (request_whnf [] routing_exposed_projection)) = true.
Proof. vm_compute. reflexivity. Qed.

(** A large literal in an unrelated record must not reopen eager execution.
    This is the route that made Complex.exp_zero unfold rational arithmetic. *)
Definition routing_record := {| inductive_mind := R.kn "Rat"; inductive_ind := 0 |}.
Definition routing_record_projection :=
 Ast.tProj {| proj_ind := routing_record; proj_npars := 1; proj_arg := 0 |}
   (Ast.tApp (Ast.tConstruct routing_record 0 [])
     [Ast.tNat routing_natural (NatLit.of_N 4294967296);
      Ast.tNat routing_natural (NatLit.of_N 109); R.value]).
Example general_record_keeps_argument_first_execution :
 @template_backend_execute_selected R.routing_environment template_exact_universes
   routing_arithmetic_driver (split_local (request_whnf [] routing_record_projection)) = false.
Proof. vm_compute. reflexivity. Qed.
Example exported_fin_name_retains_certified_execution :
 arithmetic_execution_selected (fun _ => false)
   (split_local (request_whnf []
     (Ast.tProj {| proj_ind := {| inductive_mind := R.kn "[""Fin""]@0"; inductive_ind := 0 |};
                    proj_npars := 1; proj_arg := 0 |}
       (Ast.tApp (Ast.tConstruct routing_fin 0 [])
         [Ast.tNat routing_natural (NatLit.of_N 4294967296);
          Ast.tNat routing_natural (NatLit.of_N 109); R.value])))) = true.
Proof. vm_compute. reflexivity. Qed.
Example narrowing_preserves_an_already_selected_request :
 arithmetic_execution_selected (fun _ => true)
   (split_local (request_whnf [] routing_record_projection)) = true.
Proof. reflexivity. Qed.
Example nested_fin_projection_retains_certified_execution :
 arithmetic_execution_selected (fun _ => false)
   (split_local (request_whnf [] (Ast.tProj routing_fin_projection routing_exposed_projection))) = true.
Proof. vm_compute. reflexivity. Qed.

Definition routing_subtraction a b :=
 Ast.tApp (Ast.tConst (R.kn "[""Nat"",""sub""]@0") [])
  [Ast.tNat routing_natural (NatLit.of_N a); Ast.tNat routing_natural (NatLit.of_N b)].

Example zero_subtraction_is_scheduled :
 arithmetic_zero_head_selected
  (split_local (request_whnf [] (routing_subtraction 32 67108864))) = true.
Proof. vm_compute. reflexivity. Qed.

Example small_zero_subtraction_retains_reference_path :
 arithmetic_zero_head_selected
  (split_local (request_whnf [] (routing_subtraction 2 8))) = false.
Proof. vm_compute. reflexivity. Qed.

Example positive_subtraction_keeps_its_lazy_constructor_fields :
 arithmetic_zero_head_selected
  (split_local (request_whnf [] (routing_subtraction 67108864 32))) = false.
Proof. vm_compute. reflexivity. Qed.

(** Recognizing a subtraction-shaped name is insufficient. This environment
    contains no such operation, so the independent semantic validator declines. *)
Example undeclared_subtraction_does_not_supply_a_zero_head :
 arithmetic_zero_head_proposal [] template_exact_universes
  (fun _ => false) (fun _ _ => false)
  (split_local (request_whnf [] (routing_subtraction 32 67108864))) ↦ None.
Proof.
 vm_compute. split.
 - exists (ex_intro _ I I), I. exact I.
 - intros _. reflexivity.
Qed.

(** Nomination never replaces the independent source/head certificate. *)
Definition routing_lazy_product first previous :=
 Ast.tApp (Ast.tConstruct routing_natural 1 [])
  [Ast.tApp (Ast.tProj routing_fin_projection R.value)
    [Ast.tApp (Ast.tProj routing_fin_projection
       (Ast.tApp R.f [Ast.tNat routing_natural (NatLit.of_N previous)])) [first]]].
Definition routing_successor n :=
 Ast.tApp (Ast.tConstruct routing_natural 1 []) [Ast.tNat routing_natural (NatLit.of_N n)].
Definition routing_product a b :=
 Ast.tApp (Ast.tConst (R.kn "[""Nat"",""mul""]@0") []) [a;b].
Definition routing_zero_test lhs rhs :=
 Ast.tApp (Ast.tConst (R.kn "[""Nat"",""sub""]@0") []) [lhs;rhs].

Example decoder_two_byte_operand_is_nominated :
 arithmetic_zero_operand_candidate (routing_lazy_product (routing_successor 63) 30) =
 Some (routing_natural,NatLit.of_N 1984).
Proof. vm_compute. reflexivity. Qed.
Example decoder_three_byte_operand_is_nominated :
 arithmetic_zero_operand_candidate (routing_lazy_product (routing_successor 4095) 14) =
 Some (routing_natural,NatLit.of_N 61440).
Proof. vm_compute. reflexivity. Qed.
Example multiplication_nomination_checks_the_family :
 arithmetic_zero_multiplication_observation
  (routing_lazy_product (Ast.tNat routing_fin (NatLit.of_N 64)) 30) = None.
Proof. vm_compute. reflexivity. Qed.
Example large_multiplication_nomination_keeps_its_cost_bound :
 arithmetic_zero_multiplication_observation (routing_lazy_product (routing_successor 65535) 1) = None.
Proof. vm_compute. reflexivity. Qed.
Example decoder_zero_test_preserves_arithmetic_operations :
 match arithmetic_zero_head_reify
   (routing_zero_test (routing_lazy_product (routing_successor 4095) 14)
     (routing_product (Ast.tNat routing_natural (NatLit.of_N 1))
       (Ast.tNat routing_natural (NatLit.of_N 1114112)))) with
 | Some (arithmetic_subtraction _ _ (arithmetic_multiplication _ _ _)) => true
 | _ => false end = true.
Proof. vm_compute. reflexivity. Qed.
Example forged_product_shape_does_not_supply_a_certificate :
 arithmetic_zero_head_proposal [] template_exact_universes
  (fun _ => false) (fun _ _ => false)
  (split_local (request_whnf []
   (routing_zero_test (routing_lazy_product (routing_successor 4095) 14)
     (routing_product (Ast.tNat routing_natural (NatLit.of_N 1))
       (Ast.tNat routing_natural (NatLit.of_N 1114112)))))) ↦ None.
Proof.
 vm_compute. split.
 - exists (ex_intro _ I I), I. exact I.
 - intros _. reflexivity.
Qed.

Example ordinary_arithmetic_driver_retains_recursive_policy :
 @template_backend_prefer_split R.routing_environment template_exact_universes
   routing_arithmetic_driver = false.
Proof. reflexivity. Qed.

Example arithmetic_selector_declines_unrecognized_function :
 arithmetic_all_terms_selected R.routing_environment (R.inner R.value) (R.inner R.alias) = false.
Proof. vm_compute. reflexivity. Qed.

Example arithmetic_proposal_declines_below_lambda :
 @template_backend_conversion_probe R.routing_environment template_exact_universes
   routing_arithmetic_driver [] (R.lambda R.value) (R.lambda R.alias) ↦ None.
Proof. apply hasdef_ret. Qed.

Example arithmetic_proposal_declines_shared_function_head :
 @template_backend_conversion_probe R.routing_environment template_exact_universes
   routing_arithmetic_driver [] (R.inner R.value) (R.inner R.alias) ↦ None.
Proof. apply hasdef_ret. Qed.

(** An eager request for this head has no successful weak-head result. *)
Example arithmetic_driver_cannot_evaluate_blocked_function_head :
 @template_backend_run R.routing_environment template_exact_universes
   routing_arithmetic_driver (split_local (request_whnf [] R.f)) ↦ None.
Proof.
 unfold template_backend_run.
 apply (proj1 (computational_pfix_graph_iff _ _ _)).
 solve_partial_graph.
Qed.

Example arithmetic_driver_finite_recursive_graph_below_lambda :
 graph (@UntypedRecursive.step R.routing_environment template_exact_universes
   routing_arithmetic_driver)
   (untyped_conv [] (R.lambda R.value) (R.lambda R.alias)) (Some true).
Proof.
 cbv [R.lambda R.inner R.value R.alias R.f R.constant R.kn R.na
   R.routing_environment R.environment R.declaration R.universe].
 recursive_graph.
Qed.

Example arithmetic_driver_public_recursive_argument_first :
 @untyped_conversion R.routing_environment template_exact_universes
   routing_arithmetic_driver [] (R.lambda R.value) (R.lambda R.alias) ↦ Some true.
Proof.
 apply untyped_recursive_graph_value.
 exact arithmetic_driver_finite_recursive_graph_below_lambda.
Qed.

(** Generated string constants may occur in arbitrary application arguments.
    Selection must retain congruence before evaluating their shared head. *)
Open Scope bs_scope.
Definition routing_string_key : kername := (MPfile ["LeanDirectStringChars"], "76").
Definition routing_string_literal := tConst routing_string_key [].
Definition routing_string_environment :=
 (routing_string_key, R.declaration 0 R.universe R.value Monomorphic_ctx) :: R.routing_environment.
Definition routing_string_driver :=
 arithmetic_worker_driver routing_string_environment template_exact_universes
   (fun _ => false) (fun _ _ => false).
(** The policy accepts an independently certified argument comparator. Use
    the frozen reference comparator here to keep this finite graph test
    independent of the accelerated executor's implementation. The genuine
    StringRouting pipeline fixture exercises the complete arithmetic driver. *)
Definition routing_string_arguments :=
 @untyped_structural_argument_conversion routing_string_environment template_exact_universes
   (template_completed_backend routing_string_environment template_exact_universes).
Definition routing_string_left := R.inner routing_string_literal.
Definition routing_string_right := R.inner R.alias.

Example string_argument_selects_the_actual_driver :
 @template_backend_execute_selected routing_string_environment template_exact_universes
   routing_string_driver (split_local (request_whnf [] routing_string_left)) = true.
Proof. reflexivity. Qed.

Example string_argument_probe_retains_congruence :
 @UntypedRecursive.probe_with routing_string_environment template_exact_universes
   routing_string_driver routing_string_arguments [] routing_string_left routing_string_right ↦ Some true.
Proof.
 cbv [routing_string_arguments routing_string_left routing_string_right routing_string_literal routing_string_key
   routing_string_environment R.inner R.value R.alias R.f R.constant R.kn R.na
   R.routing_environment R.environment R.declaration R.universe].
 recursive_probe.
Qed.

Example string_argument_eager_head_still_fails :
 @untyped_reference_conversion routing_string_environment template_exact_universes
   (template_completed_backend routing_string_environment template_exact_universes) [] routing_string_left routing_string_right ↦ None.
Proof. apply untyped_graph_value. solve_partial_graph. Qed.

Example string_argument_selected_policy_avoids_the_head :
 @untyped_recursive_conversion_with routing_string_environment template_exact_universes
   routing_string_driver routing_string_arguments [] routing_string_left routing_string_right ↦ Some true.
Proof.
 apply untyped_recursive_graph_value_with.
 cbv [routing_string_arguments routing_string_left routing_string_right routing_string_literal routing_string_key
   routing_string_environment R.inner R.value R.alias R.f R.constant R.kn R.na
   R.routing_environment R.environment R.declaration R.universe].
 recursive_graph.
Qed.

(** A declined argument comparison must still permit a selected function that
    ignores its argument to reduce. This uses the ordinary lambda bodies. *)
Definition routing_string_valid_environment :=
 (routing_string_key, R.declaration 0 R.universe R.value Monomorphic_ctx) :: R.valid_environment.
Definition routing_string_valid_arguments :=
 @untyped_structural_argument_conversion routing_string_valid_environment template_exact_universes
   (template_completed_backend routing_string_valid_environment template_exact_universes).
Definition routing_string_valid_driver :=
 arithmetic_worker_driver routing_string_valid_environment template_exact_universes
   (fun _ => false) (fun _ _ => false).

Example string_argument_negative_probe_declines :
 @UntypedRecursive.probe_with routing_string_valid_environment template_exact_universes
   routing_string_valid_driver routing_string_valid_arguments [] routing_string_left (R.inner R.different_value) ↦ None.
Proof.
 cbv [routing_string_arguments routing_string_left routing_string_literal routing_string_key
   routing_string_valid_environment routing_string_valid_arguments R.inner R.value R.different_value R.f R.constant R.kn R.na
   R.valid_environment R.environment R.declaration R.universe].
 recursive_probe.
Qed.

(** A selected open modular application must expose function heads lazily;
    closed computations and scalar projection routing retain their priority. *)
Definition routing_modular_function :=
 Ast.tConst (MPfile [], "[""HMod"",""hMod""]@7") [].
Definition routing_modular_open := Ast.tApp routing_modular_function [Ast.tRel 0; R.value].
Definition routing_modular_closed := Ast.tApp routing_modular_function [R.value; R.value].
Example open_modular_request_keeps_lazy_head_search :
 arithmetic_execution_selected (fun _ => true)
  (split_local (request_whnf [] routing_modular_open)) = false.
Proof. reflexivity. Qed.
Example closed_modular_request_keeps_certified_execution :
 arithmetic_execution_selected (fun _ => true)
  (split_local (request_whnf [] routing_modular_closed)) = true.
Proof. reflexivity. Qed.
