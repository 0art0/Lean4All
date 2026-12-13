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

From MetaRocq.SafeChecker Require TemplateNatArithmeticIslands TemplateNatCheckedIslandAtom.
Definition scheduling_island_atom := scheduling_add (scheduling_literal 1%N) (scheduling_literal 1%N).
Definition scheduling_island_binder : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition scheduling_island_lambda := Ast.tLambda scheduling_island_binder (Ast.tInd scheduling_nat [])
 (Ast.tApp (scheduling_function "Nat.add") [scheduling_island_atom;Ast.tRel 0]).
Example arithmetic_hole_respects_lambda_binders :
 TemplateNatArithmeticIslands.islands_make_body scheduling_island_lambda scheduling_island_atom =
 Ast.tLambda scheduling_island_binder (Ast.tInd scheduling_nat [])
  (Ast.tApp (scheduling_function "Nat.add") [Ast.tRel 1;Ast.tRel 0]).
Proof. reflexivity. Qed.
Example arithmetic_hole_reconstructs_exact_lambda :
 Ast.subst [scheduling_island_atom] 0
  (TemplateNatArithmeticIslands.islands_make_body scheduling_island_lambda scheduling_island_atom) = scheduling_island_lambda.
Proof. reflexivity. Qed.
Definition scheduling_island_let := Ast.tLetIn scheduling_island_binder scheduling_island_atom
 (Ast.tInd scheduling_nat []) (Ast.tApp (scheduling_function "Nat.add") [Ast.tRel 0;scheduling_island_atom]).
Example arithmetic_hole_reconstructs_exact_let :
 Ast.subst [scheduling_island_atom] 0
  (TemplateNatArithmeticIslands.islands_make_body scheduling_island_let scheduling_island_atom) = scheduling_island_let.
Proof. reflexivity. Qed.
Definition scheduling_island_int := mkInd (MPfile [],"[""Int""]@0"%bs) 0.
Definition scheduling_island_word := mkInd (MPfile [],"[""USize""]@0"%bs) 0.
Definition scheduling_island_context := [Ast.Env.vass scheduling_island_binder (Ast.tInd scheduling_island_word [])].
Definition scheduling_island_int_value := Ast.tApp
 (scheduling_function "[""OfNat"",""ofNat""]@1")
 [Ast.tInd scheduling_island_int [];scheduling_literal 1%N;scheduling_literal 0%N].
Example integer_islands_retain_non_word_context_policy :
 TemplateNatArithmeticIslands.islands_probe_family [] scheduling_island_int_value (scheduling_literal 2%N) = None.
Proof. reflexivity. Qed.
Example integer_islands_are_only_nominations :
 TemplateNatArithmeticIslands.islands_probe_family scheduling_island_context scheduling_island_int_value
  (scheduling_literal 2%N) = Some scheduling_island_int.
Proof. reflexivity. Qed.
Example integer_islands_leave_identical_terms_to_original_shortcut :
 TemplateNatArithmeticIslands.islands_probe_family scheduling_island_context scheduling_island_int_value
  scheduling_island_int_value = None.
Proof. reflexivity. Qed.
Example integer_islands_do_not_invent_carrier_metadata :
 TemplateNatArithmeticIslands.islands_checked_compare [] template_exact_universes
  (template_completed_backend [] template_exact_universes) (fun _ => false) (fun _ _ => false)
  (fun _ _ _ => false) (fun _ => p_ret (Some tt)) 16 scheduling_nat scheduling_island_int
  scheduling_island_context scheduling_island_int_value (scheduling_literal 2%N) ↦ None.
Proof. vm_compute. split; [exact I|intros _;reflexivity]. Qed.

From MetaRocq.SafeChecker Require TemplateNatResidualEvaluator.
Example arithmetic_residual_at_work_limit_preserves_input :
 TemplateNatResidualEvaluator.residual_evaluator [] template_exact_universes (fun _ => false)
  (fun _ _ _ => OracleWhnfEvaluator.rule_none) 0 [] scheduling_small = Some scheduling_small.
Proof. reflexivity. Qed.

From MetaRocq.SafeChecker Require Import TemplateNatOriginProposal.
(** These tests exercise nomination and refusal, not acceptance of undeclared
    arithmetic. Every positive answer still needs typed source/head evidence. *)
Definition scheduling_large_literal := Ast.tNat scheduling_nat (NatLit.of_N 65536).
Definition scheduling_beta_numeral := Ast.tApp
 (Ast.tLambda scheduling_island_binder (Ast.tInd scheduling_nat []) (Ast.tRel 0))
 [scheduling_large_literal].
Example checked_origin_selects_partly_unfolded_closed_numeral :
 origin_eligible scheduling_nat scheduling_beta_numeral scheduling_large_literal = Some (NatLit.of_N 65536).
Proof. vm_compute. reflexivity. Qed.
Example checked_origin_leaves_named_arithmetic_to_existing_rules :
 origin_eligible scheduling_nat
  (Ast.tApp (scheduling_function "[""Nat"",""mul""]@0") [Ast.tNat scheduling_nat (NatLit.of_N 1);scheduling_large_literal])
  scheduling_large_literal = None.
Proof. vm_compute. reflexivity. Qed.
Example checked_origin_leaves_open_arithmetic_to_reference :
 origin_eligible scheduling_nat (Ast.tApp (Ast.tRel 0) [scheduling_large_literal]) scheduling_large_literal = None.
Proof. vm_compute. reflexivity. Qed.
Example checked_origin_never_evaluates_a_proof_comparison :
 origin_proposal (fun _ => p_ret (Some tt)) (fun _ _ _ => false) [] template_exact_universes
  (fun _ => false) (fun _ _ => false)
  (split_compare [] (Ast.tInd scheduling_nat []) Sort.sSProp [] (Ast.tInd scheduling_nat []) Sort.sSProp
   scheduling_beta_numeral scheduling_large_literal) ↦ None.
Proof. vm_compute. split; [exact I|intros _;reflexivity]. Qed.
Example checked_origin_nomination_cannot_supply_missing_declarations :
 origin_proposal (fun _ => p_ret (Some tt)) (fun _ _ _ => false) [] template_exact_universes
  (fun _ => false) (fun _ _ => false)
  (split_compare [] (Ast.tInd scheduling_nat []) Sort.type1 [] (Ast.tInd scheduling_nat []) Sort.type1
   scheduling_beta_numeral scheduling_large_literal) ↦ None.
Proof. vm_compute. split; [repeat eexists;exact I|intros _;reflexivity]. Qed.

From MetaRocq.SafeChecker Require Import TemplateNatCheckedIslandAtom.
Definition scheduling_platform_zero_product :=
 Ast.mkApps (scheduling_function "[""Nat"",""mul""]@0")
  [scheduling_literal 0%N;
   Ast.mkApps (scheduling_function "[""Nat"",""pow""]@0")
    [scheduling_literal 2%N; scheduling_function "[""System"",""Platform"",""numBits""]@0"]].
Example closed_platform_zero_product_tries_checked_native_atom :
 island_atom_native_hint scheduling_platform_zero_product = true.
Proof. reflexivity. Qed.
Example open_platform_product_keeps_native_atom_fallback :
 island_atom_native_hint (Ast.mkApps (scheduling_function "[""Nat"",""mul""]@0")
  [Ast.tRel 0;scheduling_literal 2%N]) = false.
Proof. reflexivity. Qed.
Example native_atom_name_nomination_cannot_supply_missing_metadata :
 island_atom_native_at 2 [] template_exact_universes (fun _ => false) (fun _ _ => false)
  (fun _ _ _ => false) scheduling_nat scheduling_platform_zero_product ↦ None.
Proof. vm_compute. split; [exact I|intros _;reflexivity]. Qed.

From MetaRocq.SafeChecker Require TemplateNatSuccessorSum.
Definition scheduling_successor_sum := TemplateNatArithmeticValidation.arithmetic_raw_next scheduling_nat
 (scheduling_add (scheduling_literal 0%N) (scheduling_literal 7%N)).
Example checked_successor_sum_abstracts_only_the_field :
 TemplateNatSuccessorSum.successor_sum_plan scheduling_nat scheduling_successor_sum =
 Some (scheduling_literal 7%N, TemplateNatArithmeticValidation.arithmetic_raw_next scheduling_nat
  (scheduling_add (scheduling_literal 0%N) (Ast.tRel 0))).
Proof. reflexivity. Qed.
Example checked_successor_sum_reconstructs_its_original_head :
 match TemplateNatSuccessorSum.successor_sum_plan scheduling_nat scheduling_successor_sum with
 | Some (field,body) => TemplateSyntaxEquality.eqb_template_term (Ast.subst [field] 0 body) scheduling_successor_sum
 | None => false end = true.
Proof. reflexivity. Qed.
Example checked_successor_sum_rejects_other_constructor_families :
 TemplateNatSuccessorSum.successor_sum_plan scheduling_island_int scheduling_successor_sum = None.
Proof. reflexivity. Qed.
Example checked_successor_sum_cannot_invent_nat_metadata :
 TemplateNatSuccessorSum.checked_successor_sum_head [] template_exact_universes
  (fun _ => false) (fun _ _ => false) (fun _ _ _ => false) scheduling_nat
  scheduling_successor_sum scheduling_successor_sum (NatLit.of_N 8) ↦ None.
Proof. vm_compute. split;[exact I|intros _;reflexivity]. Qed.
Example arithmetic_hole_budget_excludes_foreign_numerals :
 existsb (TemplateSyntaxEquality.eqb_template_term scheduling_island_int_value)
  (TemplateNatArithmeticIslands.islands_fold_candidates scheduling_nat
    (Ast.tApp (scheduling_function "unrelated") [scheduling_island_int_value;scheduling_island_atom])) = false.
Proof. vm_compute. reflexivity. Qed.

(** Recovery is useful inside USize certificates, but must not be attempted for
    every predecessor of an ordinary projected power such as S1.r5. *)
Definition scheduling_origin_request context :=
 split_compare context (Ast.tInd scheduling_nat []) Sort.type1
  context (Ast.tInd scheduling_nat []) Sort.type1
  scheduling_beta_numeral scheduling_large_literal.
Definition scheduling_origin_machine_context :=
 [Ast.Env.vass scheduling_island_binder
   (Ast.tInd (mkInd (MPfile [], "[""USize""]@0"%bs) 0) [])].
Example origin_recovery_defers_closed_ordinary_naturals :
 origin_request_selected (scheduling_origin_request []) = false.
Proof. reflexivity. Qed.
Example origin_recovery_defers_non_machine_contexts :
 origin_request_selected (scheduling_origin_request
  [Ast.Env.vass scheduling_island_binder (Ast.tInd scheduling_nat [])]) = false.
Proof. reflexivity. Qed.
Example origin_recovery_retains_machine_word_certificates :
 origin_request_selected (scheduling_origin_request scheduling_origin_machine_context) = true.
Proof. vm_compute. reflexivity. Qed.
Example machine_hint_does_not_supply_recovery_evidence :
 origin_proposal (fun _ => p_ret (Some tt)) (fun _ _ _ => false) [] template_exact_universes
  (fun _ => false) (fun _ _ => false)
  (scheduling_origin_request scheduling_origin_machine_context) ↦ None.
Proof. vm_compute. split; [repeat eexists;exact I|intros _;reflexivity]. Qed.

Definition scheduling_signed_context :=
 [Ast.Env.vass scheduling_island_binder
  (Ast.tInd (mkInd (MPfile [], "[""Int32""]@0"%bs) 0) [])].
Definition scheduling_signed_request raw := split_local (request_whnf scheduling_signed_context raw).
Example signed_open_range_getter_defers_eager_execution :
 TemplateNatContextStage.arithmetic_data_execution_selected [] (fun _ => true)
  (scheduling_signed_request (Ast.tApp (scheduling_function "[""Std"",""Rxc"",""HasSize"",""size""]@1") [Ast.tRel 0])) = false.
Proof. vm_compute. reflexivity. Qed.
Example signed_closed_arithmetic_retains_execution :
 TemplateNatContextStage.arithmetic_data_execution_selected [] (fun _ => true)
  (scheduling_signed_request scheduling_platform_zero_product) = true.
Proof. vm_compute. reflexivity. Qed.
Example ordinary_open_arithmetic_keeps_previous_policy :
 TemplateNatContextStage.arithmetic_signed_execution_allowed
  (split_local (request_whnf [Ast.Env.vass scheduling_island_binder (Ast.tInd scheduling_nat [])]
   (Ast.tApp (scheduling_function "[""HSub"",""hSub""]@7") [Ast.tRel 0]))) = true.
Proof. reflexivity. Qed.
Example signed_scheduling_cannot_enable_previously_declined_execution :
 TemplateNatContextStage.arithmetic_data_execution_selected [] (fun _ => false)
  (scheduling_signed_request (Ast.tRel 0)) = false.
Proof. vm_compute. reflexivity. Qed.

Require MetaRocq.SafeChecker.TemplateNatDataHoles.
Example data_substitution_is_not_nominated_in_ordinary_contexts :
 TemplateNatDataHoles.data_hole_signed_nat scheduling_origin_machine_context = None.
Proof. reflexivity. Qed.
Example signed_data_hint_nominates_the_actual_companion_namespace :
 TemplateNatDataHoles.data_hole_signed_nat scheduling_signed_context =
 Some (mkInd (MPfile [], "[""Nat""]@0"%bs) 0).
Proof. reflexivity. Qed.
Example data_type_hint_keeps_natural_atoms_on_existing_arithmetic_path :
 TemplateNatDataHoles.data_hole_type_hint 12 (Ast.tInd scheduling_nat []) = false.
Proof. reflexivity. Qed.
Example signed_data_nominations_do_not_invent_carrier_metadata :
 TemplateNatDataHoles.data_hole_frontend [] template_exact_universes
  (fun _ _ _ => p_ret None) (fun _ => false) (fun _ _ => false) (fun _ _ _ => false)
  (fun _ => p_ret (Some tt)) 8 scheduling_signed_context scheduling_island_int_value
  (Ast.tRel 0) ↦ None.
Proof. vm_compute. split;[repeat eexists;exact I|intros _;reflexivity]. Qed.
Example typed_data_substitution_requires_exact_original_reconstruction :
 TemplateNatDataHoles.data_hole_step [] template_exact_universes
  (fun _ => false) (fun _ _ => false) (fun _ _ _ => false) (fun _ _ => None)
  scheduling_nat [] (scheduling_literal 2%N) (scheduling_literal 1%N) (Ast.tRel 0) ↦ None.
Proof. vm_compute. split;[exact I|intros _;reflexivity]. Qed.


Definition scheduling_list_beq carrier :=
 Ast.tApp (scheduling_function "[""BEq"",""beq""]@1")
  [carrier; Ast.tRel 0; Ast.tRel 1; Ast.tRel 2].

Example list_equality_defers_arithmetic_inference declarations :
 TemplateNatContextStage.arithmetic_inference_selected declarations
  (scheduling_literal 1000000%N)
  (scheduling_list_beq (Ast.tApp (Ast.tInd (mkInd (MPfile [], "[""List""]@1") 0) [])
    [Ast.tInd scheduling_nat []])) = false.
Proof. reflexivity. Qed.

Example scalar_equality_keeps_arithmetic_inference declarations :
 TemplateNatContextStage.arithmetic_inference_selected declarations
  (scheduling_literal 1000000%N)
  (scheduling_list_beq (Ast.tInd scheduling_nat [])) =
 TemplateNatContextStage.arithmetic_oracle_terms_selected declarations
  (scheduling_literal 1000000%N)
  (scheduling_list_beq (Ast.tInd scheduling_nat [])).
Proof. reflexivity. Qed.

(** Keep the fast literal path for UTF-8 bounds, while comparing two word
    remainders at Nat before reducing their divisors. These examples test
    scheduling and do not supply typing evidence. *)
Definition scheduling_fin := mkInd (MPfile [], "[""Fin""]@0") 0.
Definition scheduling_fin_field value :=
 Ast.tProj {| proj_ind := scheduling_fin; proj_npars := 1; proj_arg := 0 |}
   (Ast.mkApps (Ast.tConstruct scheduling_fin 0 [])
      [Ast.tRel 0; value; Ast.tRel 1]).
Definition scheduling_remainder value :=
 scheduling_fin_field (Ast.mkApps (scheduling_function "[""HMod"",""hMod""]@0")
   [Ast.tRel 2; Ast.tRel 2; Ast.tRel 2; Ast.tRel 3; value; Ast.tRel 0]).
Definition scheduling_word_sum := scheduling_remainder
 (Ast.mkApps (scheduling_function "[""HAdd"",""hAdd""]@0") [Ast.tRel 4]).
Definition scheduling_word_bound := scheduling_remainder (scheduling_literal 65535%N).

Example word_sum_defers_only_its_own_projection :
 TemplateNatContextStage.arithmetic_fin_sum_field
   (split_local (request_whnf [] scheduling_word_sum)) = true /\
 TemplateNatContextStage.arithmetic_fin_sum_field
   (split_local (request_whnf [] scheduling_word_bound)) = false.
Proof. split; reflexivity. Qed.

Example word_remainders_require_two_matching_fields :
 TemplateNatContextStage.arithmetic_probe_carrier [] scheduling_word_sum scheduling_word_bound =
   Some (oracle_natural scheduling_fin) /\
 oracle_trigger scheduling_word_sum scheduling_word_bound = false /\
 oracle_proposal_trigger scheduling_word_sum scheduling_word_bound = true /\
 oracle_proposal_trigger scheduling_word_sum (scheduling_fin_field (scheduling_literal 32%N)) = false.
Proof. repeat split; reflexivity. Qed.
