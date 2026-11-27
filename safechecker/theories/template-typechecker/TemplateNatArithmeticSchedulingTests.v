(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Common Require NatLit.
From MetaRocq.Template Require Import Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateNatArithmeticEvaluator
 TemplateNatCharacterBooleanHeadProposal
 TemplateNatWorkerBackend TemplateNatOracleZeroHead TemplateNatOracleBooleanHead TemplateNatOracleProposal TemplateConversion TemplateConversionTwoContexts TemplateConversionPartial.
From Partial Require Import Partial.
Import ListNotations.
Local Open Scope bs_scope.

Definition scheduling_nat := mkInd (MPfile [], "Nat") 0.
Definition scheduling_literal n := Ast.tNat scheduling_nat (NatLit.of_N n).
Definition scheduling_function name := Ast.tConst (MPfile [],name) [].
Definition scheduling_add a b := Ast.mkApps (scheduling_function "Nat.add") [a;b].
Definition scheduling_small := scheduling_add (scheduling_literal 1%N) (scheduling_literal 2%N).

Example tiny_comparison_declines_before_context_validation declarations universes
 valid_sort valid_instance context :
 (arithmetic_worker_driver declarations universes valid_sort valid_instance).(template_backend_conversion_probe)
 context scheduling_small (scheduling_literal 3%N) = p_ret None.
Proof. reflexivity. Qed.
Example tiny_head_keeps_retained_execution declarations context :
 arithmetic_all_selected declarations (split_local (request_whnf context scheduling_small)) = false.
Proof. reflexivity. Qed.
Example small_estimate_boundary :
 arithmetic_small_term_hint (scheduling_literal 16%N) = true /\
 arithmetic_small_term_hint (scheduling_literal 17%N) = false.
Proof. split; reflexivity. Qed.

(** A tiny result does not hide large arguments, intermediates or exponents. *)
Example large_cancellation_keeps_acceleration :
 arithmetic_small_term_hint (Ast.mkApps (scheduling_function "Nat.sub")
   [scheduling_literal 1000000%N;scheduling_literal 1000000%N]) = false.
Proof. reflexivity. Qed.
Example large_exponent_keeps_acceleration :
 arithmetic_small_term_hint (Ast.mkApps (scheduling_function "Nat.pow")
   [scheduling_literal 1%N;scheduling_literal 1000000%N]) = false.
Proof. reflexivity. Qed.
Example large_intermediate_keeps_acceleration :
 arithmetic_small_term_hint (Ast.mkApps (scheduling_function "Nat.sub")
   [scheduling_add (scheduling_literal 16%N) (scheduling_literal 16%N);
    scheduling_literal 16%N]) = false.
Proof. reflexivity. Qed.
Example unknown_scalar_keeps_acceleration :
 arithmetic_small_expression_hint (arithmetic_size_literal
   (Ast.mkApps (scheduling_function "computed") [scheduling_literal 1%N])) = false.
Proof. reflexivity. Qed.
Example worker_parser_keeps_its_priority :
 arithmetic_small_term_hint (Ast.mkApps (scheduling_function "Nat.div")
   [scheduling_literal 1000000%N;scheduling_literal 7%N]) = false.
Proof. reflexivity. Qed.
Example byte_projection_keeps_acceleration :
 arithmetic_small_term_hint (Ast.mkApps (scheduling_function "Char.toNat")
   [Ast.tConst (MPfile ["LeanDirectStringChars"],"tiny") []]) = false.
Proof. reflexivity. Qed.
Example small_expression_cost_is_bounded :
 arithmetic_small_expression_hint
  (let x := arithmetic_literal scheduling_nat (NatLit.of_N 0%N) in
   let twice e := arithmetic_addition (scheduling_function "Nat.add") e e in
   twice (twice (twice (twice x)))) = false.
Proof. reflexivity. Qed.

(** The metadata shortcut preserves selection, including open terms and aliases.
    These examples concern dispatch observations, not conversion acceptance. *)
Example open_literal_demand declarations :
 arithmetic_compact_demand declarations
   (Ast.tApp (Ast.tRel 0) [scheduling_literal 1000000%N]) = true.
Proof. reflexivity. Qed.
Example literal_free_open_demand declarations :
 arithmetic_compact_demand declarations (Ast.tApp (Ast.tRel 0) [Ast.tRel 1]) = false.
Proof. reflexivity. Qed.
Example alias_observation_is_retained declarations key instance :
 arithmetic_compact_demand declarations (Ast.tConst key instance) =
 arithmetic_compact_constant declarations (Ast.tConst key instance).
Proof. reflexivity. Qed.
Example binder_body_is_not_a_dispatch_occurrence declarations :
 arithmetic_compact_demand declarations
   (Ast.tLambda {|binder_name:=nAnon;binder_relevance:=Relevant|}
      (scheduling_literal 1%N) (scheduling_literal 1000000%N)) = false.
Proof. reflexivity. Qed.
Example let_type_is_not_a_dispatch_occurrence declarations :
 arithmetic_compact_demand declarations
   (Ast.tLetIn {|binder_name:=nAnon;binder_relevance:=Relevant|}
      (Ast.tRel 0) (scheduling_literal 1000000%N) (Ast.tRel 1)) = false.
Proof. reflexivity. Qed.

(** Exposed dependent records reduce before dispatch. These synthetic records
    test observations only; successful proposals still validate actual types. *)
Definition scheduling_record := mkInd (MPfile [], "SchedulingRecord") 0.
Definition scheduling_projection :=
 {| proj_ind := scheduling_record; proj_npars := 1; proj_arg := 0 |}.
Definition scheduling_exposed_record bound :=
 Ast.tProj scheduling_projection
  (Ast.mkApps (Ast.tConstruct scheduling_record 0 [])
   [bound; scheduling_add (scheduling_literal 1000000%N) (scheduling_literal 0%N)]).
Definition scheduling_large_record := scheduling_exposed_record (Ast.tSort Sort.type0).
Example exposed_record_has_incidental_literal declarations :
 arithmetic_compact_demand declarations scheduling_large_record = true.
Proof. reflexivity. Qed.
Example exposed_record_head_keeps_retained_execution declarations context :
 arithmetic_all_selected declarations (split_local (request_whnf context scheduling_large_record)) = false.
Proof. reflexivity. Qed.
Example exposed_record_comparison_keeps_retained_execution declarations universes
 valid_sort valid_instance context :
 (arithmetic_worker_driver declarations universes valid_sort valid_instance).(template_backend_conversion_probe)
 context scheduling_large_record (scheduling_literal 1000000%N) = p_ret None.
Proof. reflexivity. Qed.
Example byte_sized_exposed_record_keeps_acceleration declarations context :
 arithmetic_all_selected declarations
  (split_local (request_whnf context (scheduling_exposed_record (scheduling_literal 256%N)))) = true.
Proof. reflexivity. Qed.
Example arithmetic_using_projection_keeps_acceleration declarations context :
 arithmetic_all_selected declarations (split_local (request_whnf context
  (scheduling_add scheduling_large_record (scheduling_literal 1000000%N)))) = true.
Proof. reflexivity. Qed.
Example blocked_projection_does_not_claim_a_redex :
 arithmetic_projection_before_arithmetic (Ast.tProj scheduling_projection (Ast.tRel 0)) = false.
Proof. reflexivity. Qed.
Example dedicated_character_routing_is_preserved declarations q :
 arithmetic_small_request_hint q = false ->
 arithmetic_character_demand_selected q = true ->
 arithmetic_all_selected declarations q = true.
Proof.
 intros small character. unfold arithmetic_all_selected.
 rewrite small, character.
 destruct (TemplateNatZeroHead.arithmetic_zero_head_selected q); [reflexivity|].
 destruct (negb (arithmetic_projection_request_hint q) &&
   arithmetic_compact_demand_selected declarations q); reflexivity.
Qed.
Example dedicated_string_routing_is_preserved declarations q :
 arithmetic_small_request_hint q = false ->
 arithmetic_string_head_selected q = true ->
 arithmetic_all_selected declarations q = true.
Proof.
 intros small string. unfold arithmetic_all_selected.
 rewrite small, string.
 destruct (TemplateNatZeroHead.arithmetic_zero_head_selected q); [reflexivity|].
 destruct (negb (arithmetic_projection_request_hint q) &&
   arithmetic_compact_demand_selected declarations q),
   (arithmetic_character_demand_selected q),
   (arithmetic_character_boolean_head_selected declarations q); reflexivity.
Qed.

(** Names only nominate evaluation. The typed oracle independently checks
    the term and its numeral instance before accepting a comparison. *)
Definition scheduling_specialized_numeral :=
 Ast.tApp (scheduling_function "[""OfNat"",""ofNat""]@1")
  [Ast.tInd scheduling_nat []; scheduling_literal 55296%N; scheduling_function "instance"].
Example specialized_numeral_selects_the_existing_oracle :
 oracle_trigger scheduling_small scheduling_specialized_numeral = true.
Proof. reflexivity. Qed.
Example unrelated_three_argument_function_does_not_nominate_a_numeral :
 oracle_literal_shape (Ast.tApp (scheduling_function "other")
  [Ast.tInd scheduling_nat []; scheduling_literal 55296%N; scheduling_function "instance"]) = false.
Proof. reflexivity. Qed.

(** A specialized Int/Real numeral must not send a natural-number candidate
    to guarded inference. Legacy @0 nominations retain their old policy. *)
Definition scheduling_other_carrier :=
 {| inductive_mind := (MPfile [], "other"); inductive_ind := 0 |}.
Example specialized_non_natural_numeral_does_not_nominate_the_oracle :
 oracle_literal_shape (Ast.tApp (scheduling_function "[""OfNat"",""ofNat""]@1")
  [Ast.tInd scheduling_other_carrier []; scheduling_literal 55296%N; scheduling_function "instance"]) = false.
Proof. reflexivity. Qed.
Example legacy_numeral_nomination_is_preserved :
 oracle_literal_shape (Ast.tApp (scheduling_function "[""OfNat"",""ofNat""]@0")
  [Ast.tInd scheduling_other_carrier []; scheduling_literal 55296%N; scheduling_function "instance"]) = true.
Proof. reflexivity. Qed.

(** Large closed decisions only nominate the independently checked evaluator. *)
Definition scheduling_integer_decision prop lhs rhs :=
 Ast.tApp (scheduling_function "[""Decidable"",""decide""]@0")
  [prop; Ast.tApp (scheduling_function "[""Int"",""decLe""]@0") [lhs; rhs]].
Definition scheduling_closed_decision := scheduling_integer_decision (Ast.tSort Sort.type1)
 (scheduling_literal 1114112%N) (scheduling_literal 65536%N).
Example large_closed_integer_decision_is_selected :
 oracle_boolean_head_selected (split_local (request_whnf [] scheduling_closed_decision)) = true.
Proof. reflexivity. Qed.
Example small_integer_decision_retains_existing_execution :
 oracle_boolean_head_selected (split_local (request_whnf []
  (scheduling_integer_decision (Ast.tSort Sort.type1) (scheduling_literal 65535%N)
   (scheduling_literal 1114112%N)))) = false.
Proof. reflexivity. Qed.
Example open_proof_argument_does_not_select_the_closed_decision_path :
 oracle_boolean_head_selected (split_local (request_whnf []
  (scheduling_integer_decision (Ast.tRel 0) (scheduling_literal 1114112%N)
   (scheduling_literal 65536%N)))) = false.
Proof. reflexivity. Qed.
Example undeclared_names_cannot_supply_a_boolean_head :
 oracle_boolean_head_proposal (fun _ => p_ret (Some tt)) (fun _ _ _ => false) []
 template_exact_universes (fun _ => false) (fun _ _ => false) 4
 (split_local (request_whnf [] scheduling_closed_decision)) ↦ None.
Proof.
 vm_compute. split.
 - exists I. exact I.
 - intros _. reflexivity.
Qed.

(** Coefficient gcd decisions use the checked Boolean boundary. Nomination
    alone must not turn an undeclared function into an accepted answer. *)
Definition scheduling_coefficient_gcd list :=
 Ast.tApp (scheduling_function "[""Lean"",""Omega"",""Coeffs"",""gcd""]@0") [list].
Definition scheduling_gcd_decision list value :=
 Ast.tApp (scheduling_function "[""Nat"",""beq""]@0")
  [scheduling_coefficient_gcd list; scheduling_literal value].
Example coefficient_gcd_zero_and_one_are_selected :
 oracle_boolean_head_selected (split_local (request_whnf []
  (scheduling_gcd_decision (scheduling_literal 4096%N) 0%N))) = true /\
 oracle_boolean_head_selected (split_local (request_whnf []
  (scheduling_gcd_decision (scheduling_literal 4096%N) 1%N))) = true.
Proof. split; reflexivity. Qed.
Example other_gcd_comparisons_retain_existing_execution :
 oracle_boolean_head_selected (split_local (request_whnf []
  (scheduling_gcd_decision (scheduling_literal 4096%N) 2%N))) = false.
Proof. reflexivity. Qed.
Example open_coefficient_computation_retains_existing_execution :
 oracle_boolean_head_selected (split_local (request_whnf []
  (scheduling_gcd_decision (Ast.tRel 0) 0%N))) = false.
Proof. reflexivity. Qed.
Example ordinary_numeric_equality_retains_existing_execution :
 oracle_boolean_head_selected (split_local (request_whnf []
  (Ast.tApp (scheduling_function "[""Nat"",""beq""]@0")
   [scheduling_literal 4096%N; scheduling_literal 0%N]))) = false.
Proof. reflexivity. Qed.
Example undeclared_coefficient_gcd_cannot_supply_a_boolean_head :
 oracle_boolean_head_proposal (fun _ => p_ret (Some tt)) (fun _ _ _ => false) []
 template_exact_universes (fun _ => false) (fun _ _ => false) 4
 (split_local (request_whnf []
   (scheduling_gcd_decision (scheduling_literal 4096%N) 0%N))) ↦ None.
Proof.
 vm_compute. split.
 - exists I. exact I.
 - intros _. reflexivity.
Qed.

(** Zero nominations do not authorize an answer: the original function and
    source still pass guarded typing, registration and exact value checks. *)
Definition scheduling_large_power :=
 Ast.tApp (scheduling_function "Nat.pow") [scheduling_literal 2%N; scheduling_literal 64%N].
Definition scheduling_product_projection :=
 {| proj_ind := mkInd (MPfile [], "[""HMul""]@7") 0; proj_npars := 0; proj_arg := 0 |}.
Definition scheduling_zero_product lhs rhs :=
 Ast.tApp (Ast.tProj scheduling_product_projection (scheduling_function "untrusted")) [lhs; rhs].
Example named_zero_product_retains_existing_path :
 oracle_zero_head_selected (split_local (request_whnf []
  (Ast.tApp (scheduling_function "Nat.mul") [scheduling_literal 0%N; scheduling_large_power]))) = false.
Proof. reflexivity. Qed.
Example closed_zero_times_power_is_selected :
 oracle_zero_head_selected (split_local (request_whnf []
  (scheduling_zero_product (scheduling_add (scheduling_literal 0%N) (scheduling_literal 0%N))
    scheduling_large_power))) = true.
Proof. reflexivity. Qed.
Example positive_product_keeps_original_lazy_fields :
 oracle_zero_head_selected (split_local (request_whnf []
  (scheduling_zero_product (scheduling_literal 1%N) scheduling_large_power))) = false.
Proof. reflexivity. Qed.
Example ordinary_small_zero_product_keeps_existing_path :
 oracle_zero_head_selected (split_local (request_whnf []
  (scheduling_zero_product (scheduling_literal 0%N) (scheduling_literal 1%N)))) = false.
Proof. reflexivity. Qed.
Example open_zero_product_keeps_existing_path :
 oracle_zero_head_selected (split_local (request_whnf []
  (scheduling_zero_product (scheduling_literal 0%N)
    (Ast.tApp (scheduling_function "Nat.pow") [scheduling_literal 2%N; Ast.tRel 0])))) = false.
Proof. reflexivity. Qed.
Example closed_projected_zero_product_is_selected :
 oracle_zero_head_selected (split_local (request_whnf []
  (Ast.tApp (Ast.tProj scheduling_product_projection (scheduling_function "untrusted"))
    [scheduling_literal 0%N; scheduling_large_power]))) = true.
Proof. reflexivity. Qed.
Example undeclared_product_does_not_supply_zero :
 oracle_zero_head_proposal (fun _ => p_ret (Some tt)) (fun _ _ _ => false) []
 template_exact_universes (fun _ => false) (fun _ _ => false) 4
 (split_local (request_whnf [] (scheduling_zero_product (scheduling_literal 0%N)
   scheduling_large_power))) ↦ None.
Proof.
 vm_compute. split.
 - exists I. exact I.
 - intros _. reflexivity.
Qed.

(** Execution routing is separate from arithmetic evidence. In particular, a
    numeral inside a real/algebraic operation does not justify eagerly reducing
    that operation. Polymorphic scalar methods still retain their data carrier. *)
From MetaRocq.SafeChecker Require TemplateNatContextStage.
Definition scheduling_execution_nat :=
 Ast.tInd (mkInd (MPfile [], "[""Nat""]@0") 0) [].
Definition scheduling_execution_real :=
 Ast.tInd (mkInd (MPfile [], "[""Real""]@0") 0) [].
Definition scheduling_execution_poly :=
 Ast.tProd (mkBindAnn nAnon Relevant) (Ast.tSort Sort.type1) (Ast.tRel 0).
Example native_polymorphic_method_retains_execution :
 TemplateNatContextStage.arithmetic_native_execution_result []
 scheduling_execution_poly [scheduling_execution_nat] = true.
Proof. reflexivity. Qed.
Example real_polymorphic_method_defers_execution :
 TemplateNatContextStage.arithmetic_native_execution_result []
 scheduling_execution_poly [scheduling_execution_real] = false.
Proof. reflexivity. Qed.
Definition scheduling_execution_complex_context :=
 [Ast.Env.vass (mkBindAnn nAnon Relevant)
  (Ast.tInd (mkInd (MPfile [], "[""Complex""]@0") 0) [])].
Example real_certificate_context_retains_previous_execution :
 TemplateNatContextStage.arithmetic_data_execution_selected [] (fun _ => true)
 (split_local (request_whnf [Ast.Env.vass (mkBindAnn nAnon Relevant) scheduling_execution_real]
  (Ast.mkApps (scheduling_function "[""unrelated"",""algebraic""]@0")
    [Ast.tRel 0; scheduling_literal 65536%N]))) = true.
Proof. reflexivity. Qed.
Example open_unrelated_data_does_not_inherit_numeral_execution :
 TemplateNatContextStage.arithmetic_data_execution_selected [] (fun _ => true)
 (split_local (request_whnf scheduling_execution_complex_context
  (Ast.mkApps (scheduling_function "[""unrelated"",""algebraic""]@0")
    [Ast.tRel 0; scheduling_literal 65536%N]))) = false.
Proof. reflexivity. Qed.
Example non_lean_execution_keeps_its_previous_policy :
 TemplateNatContextStage.arithmetic_data_execution_selected [] (fun _ => true)
 (split_local (request_whnf [] (scheduling_function "ordinary_rocq_function"))) = true.
Proof. reflexivity. Qed.
Example primitive_string_alias_retains_execution :
 TemplateNatContextStage.arithmetic_data_execution_selected [] (fun _ => true)
 (split_local (request_whnf []
  (Ast.tConst (MPfile ["LeanDirectStringLiterals"], "literal") []))) = true.
Proof. reflexivity. Qed.

Example closed_algebraic_data_retains_previous_execution :
 TemplateNatContextStage.arithmetic_data_execution_selected [] (fun _ => true)
 (split_local (request_whnf []
  (Ast.mkApps (scheduling_function "[""unrelated"",""algebraic""]@0")
    [scheduling_literal 65536%N]))) = true.
Proof. reflexivity. Qed.
