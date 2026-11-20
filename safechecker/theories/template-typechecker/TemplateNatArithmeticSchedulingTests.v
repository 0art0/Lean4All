(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Common Require NatLit.
From MetaRocq.Template Require Import Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateNatArithmeticEvaluator
 TemplateNatWorkerBackend TemplateConversion TemplateConversionTwoContexts TemplateConversionPartial.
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
