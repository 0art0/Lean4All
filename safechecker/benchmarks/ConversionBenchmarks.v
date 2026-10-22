(* Distributed under the terms of the MIT license. *)
(** Optional timings for direct Template reduction and conversion.
    Each test constructs the call graph of the public partial computation. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  TemplateConversionTwoContexts TemplateConversionTestFixtures.
From Partial Require Import Util Partial PFix.

Definition benchmark_name := mkBindAnn nAnon Relevant.
Definition benchmark_context := [Ast.Env.vass benchmark_name (tSort Sort.type0)].
Fixpoint benchmark_beta (n : nat) := match n with
| 0 => tRel 0
| S n => tApp (tLambda benchmark_name (tSort Sort.type0) (tRel 0)) [benchmark_beta n]
end.
Definition benchmark_whnf n := template_split_run [] template_exact_universes
  (split_local (request_whnf benchmark_context (benchmark_beta n))).
Definition benchmark_compare n := template_split_run [] template_exact_universes
  (split_local (request_compare benchmark_context (tSort Sort.type0) (Sort.super Sort.type0)
    (benchmark_beta n) (tRel 0))).

Ltac benchmark_exec := apply template_split_graph_value; solve_partial_graph.
Example beta_8 : benchmark_whnf 8 ↦ Some (tRel 0).
Proof. Time benchmark_exec. Qed.
Example beta_32 : benchmark_whnf 32 ↦ Some (tRel 0).
Proof. Time benchmark_exec. Qed.
Example beta_128 : benchmark_whnf 128 ↦ Some (tRel 0).
Proof. Time benchmark_exec. Qed.
Example compare_8 : benchmark_compare 8 ↦ Some true.
Proof. Time benchmark_exec. Qed.
Example compare_32 : benchmark_compare 32 ↦ Some true.
Proof. Time benchmark_exec. Qed.
Example compare_128 : benchmark_compare 128 ↦ Some true.
Proof. Time benchmark_exec. Qed.
