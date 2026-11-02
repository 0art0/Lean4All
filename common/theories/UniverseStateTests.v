(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import Universes UniverseState UniversesDec uGraph.
From Stdlib Require Import ssreflect ssrbool.
Import UnivConstraintType.ConstraintType UnivLoopChecking.UnivLoopChecking Clauses.FLS.
Local Open Scope string_scope.

Definition state_test_u := Universe.make (Level.level "u", 0).
Definition state_test_v := Universe.make (Level.level "v", 0).
Definition state_test_w := Universe.make (Level.level "w", 0).
Definition state_test_z := Universe.make (Level.level "z", 0).
Definition state_test_constraint :=
  UnivConstraintSet.singleton (state_test_u, Le, Universe.sup state_test_v state_test_w).
Definition state_test_base := prepare_universe_state LevelSet.empty state_test_constraint.
Definition state_test_bounds := UnivConstraintSet.add (state_test_v, Le, state_test_z)
  (UnivConstraintSet.singleton (state_test_w, Le, state_test_z)).
Definition state_test_extension := extend_universe_state state_test_base LevelSet.empty state_test_bounds.
Definition state_test_impossible :=
  UnivConstraintSet.singleton (Universe.succ state_test_u, Le, state_test_u).
Definition state_test_bad_extension :=
  extend_universe_state state_test_base LevelSet.empty state_test_impossible.
Definition state_test_empty := prepare_universe_state LevelSet.empty UnivConstraintSet.empty.

Definition state_test_results : list bool := [
  universe_state_consistentb state_test_base;
  universe_state_leqb state_test_base state_test_u (Universe.sup state_test_v state_test_w);
  negb (universe_state_leqb state_test_base state_test_u state_test_v);
  negb (universe_state_leqb state_test_base state_test_u state_test_w);
  universe_state_consistentb state_test_extension;
  universe_state_leqb state_test_extension state_test_u state_test_z;
  negb (universe_state_leqb state_test_base state_test_u state_test_z);
  negb (universe_state_consistentb state_test_bad_extension);
  universe_state_consistentb state_test_base;
  universe_state_leqb state_test_bad_extension state_test_z state_test_u;
  universe_state_eqb state_test_bad_extension state_test_z state_test_u;
  universe_state_eqb state_test_empty state_test_u state_test_u;
  negb (universe_state_eqb state_test_empty state_test_u state_test_v);
  universe_state_leqb state_test_empty state_test_u (Universe.sup state_test_u state_test_z);
  universe_state_constraintsb state_test_base UnivConstraintSet.empty;
  universe_state_constraintsb state_test_extension state_test_bounds;
  negb (universe_state_constraintsb state_test_base state_test_bounds)
].

Example persistent_algebraic_universe_regressions : forallb id state_test_results = true.
Proof. vm_compute. reflexivity. Qed.

(** Keep proof-only facts out of computational decisions: these examples
    must reduce in Rocq as well as in extracted OCaml. *)
Example universe_equality_decision_computes :
  (if eq_universe_dec UnivConstraintSet.empty state_test_u state_test_u then true else false) = true.
Proof. reflexivity. Qed.

Example universe_inequality_decision_computes :
  (if leq_universe_dec state_test_constraint state_test_u
      (Universe.sup state_test_v state_test_w) then true else false) = true.
Proof. vm_compute. reflexivity. Qed.

Example universe_constraints_decision_computes :
  (if valid_constraints_dec state_test_constraint state_test_constraint then true else false) = true.
Proof. vm_compute. reflexivity. Qed.

(** Reference implementation retained only in this test/benchmark module:
    reconstruct the complete model for every query, as before this change. *)
Definition universe_reference_leqb constraints u v :=
  let levels := LevelSet.union (LevelSet.union (Universe.levels u) (Universe.levels v))
    (univ_constraints_levels constraints) in
  match uGraph.push_uctx uGraph.init_model (LevelSet.remove Level.lzero levels, constraints) with
  | Some model => uGraph.check_leqb_universe_gen (uGraph.checkb model) u v
  | None => true
  end.

Definition universe_bench_level n := Universe.make (Level.lvar n, 0).
Fixpoint universe_bench_constraints n :=
  match n with
  | 0 => UnivConstraintSet.empty
  | S k => UnivConstraintSet.add (universe_bench_level k, Le, universe_bench_level n)
      (universe_bench_constraints k)
  end.

Definition universe_bench_prepare n :=
  prepare_universe_state LevelSet.empty (universe_bench_constraints n).

Definition universe_bench_extension n :=
  UnivConstraintSet.singleton (universe_bench_level n, Le, universe_bench_level (S n)).

Definition universe_bench_consistent constraints :=
  if consistent_dec constraints then true else false.

(** Retain the previous constraint fold as an independent executable reference. *)
Definition universe_incremental_push levels constraints :=
  match declare_levels init_model levels with
  | Some declared => enforce_constraints_incremental declared constraints
  | None => None
  end.

Definition universe_incremental_reference_leqb constraints u v :=
  let levels := LevelSet.union (LevelSet.union (Universe.levels u) (Universe.levels v))
    (univ_constraints_levels constraints) in
  match universe_incremental_push (LevelSet.remove Level.lzero levels) constraints with
  | Some model => uGraph.check_leqb_universe_gen (uGraph.checkb model) u v
  | None => true
  end.

Definition universe_incremental_consistent constraints :=
  match universe_incremental_push (universe_state_levels LevelSet.empty constraints) constraints with
  | Some _ => true
  | None => false
  end.

Definition universe_enforcement_result
    (enforce : univ_model -> UnivConstraintSet.t -> option univ_model) constraints :=
  match enforce init_model constraints with Some _ => true | None => false end.

Definition universe_batch_regressions : list bool :=
  let zero := Universe.make LevelExpr.set in
  let contradiction := UnivConstraintSet.singleton (Universe.succ zero, Le, zero) in
  [ universe_enforcement_result enforce_constraints UnivConstraintSet.empty;
    universe_enforcement_result enforce_constraints_incremental UnivConstraintSet.empty;
    negb (universe_enforcement_result enforce_constraints contradiction);
    negb (universe_enforcement_result enforce_constraints_incremental contradiction);
    negb (universe_enforcement_result enforce_constraints
      (UnivConstraintSet.singleton (zero, Eq, Universe.succ zero)));
    negb (universe_enforcement_result enforce_constraints_incremental
      (UnivConstraintSet.singleton (zero, Eq, Universe.succ zero)));
    negb (universe_enforcement_result enforce_constraints state_test_constraint);
    negb (universe_enforcement_result enforce_constraints_incremental state_test_constraint) ].

Example batched_universe_enforcement_regressions : forallb id universe_batch_regressions = true.
Proof. vm_compute. reflexivity. Qed.
