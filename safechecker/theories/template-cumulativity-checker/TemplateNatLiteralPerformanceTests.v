(* Distributed under the terms of the MIT license. *)
(** Operational regressions: no recursive request is needed to reject
    two different binary literals. These do not assert fixture typing. *)
From Stdlib Require Import NArith.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Common Require NatLit.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts.

Definition perf_ind := mkInd (MPfile ["Performance"], "Nat") 0.
Definition perf_value := N.shiftl 1 4096.
Definition perf_left := Ast.tNat perf_ind (NatLit.of_N perf_value).
Definition perf_right := Ast.tNat perf_ind (NatLit.of_N (N.succ perf_value)).

Example large_binary_rejection_has_no_requests declarations universes Γ A Δ B :
 TemplateSplit.compare_step declarations universes Γ A Sort.type1 Δ B Sort.type1
   perf_left perf_right = TemplateSplit.pure (Some false).
Proof. vm_compute. reflexivity. Qed.

Example large_binary_equality_has_no_requests declarations universes Γ A Δ B :
 TemplateSplit.compare_step declarations universes Γ A Sort.type1 Δ B Sort.type1
   perf_left perf_left = TemplateSplit.pure (Some true).
Proof. vm_compute. reflexivity. Qed.

Example proof_irrelevance_precedes_binary_rejection declarations universes Γ A Δ B :
 TemplateSplit.compare_step declarations universes Γ A Sort.sSProp Δ B Sort.sSProp
   perf_left perf_right = TemplateSplit.pure (Some true).
Proof. vm_compute. reflexivity. Qed.
