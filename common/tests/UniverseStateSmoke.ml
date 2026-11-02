open Datatypes
open Universes
open UniverseState
open UniverseStateTests

let require name condition =
  if not condition then failwith name

let rec to_list = function
  | Rocq_nil -> []
  | Rocq_cons (x, xs) -> x :: to_list xs

let rec nat = function 0 -> O | n -> S (nat (n - 1))
let empty_levels = UnivLoopChecking.LS.LevelSet.empty
let singleton u k v = UnivConstraintSet.singleton ((u, k), v)
let decision = function Specif.Rocq_left -> true | Specif.Rocq_right -> false

let () =
  let regressions = to_list (universe_batch_regressions) @ to_list state_test_results in
  Stdlib.List.iteri (fun i ok -> require (Printf.sprintf "regression %d" (i + 1)) ok) regressions;
  Printf.printf "PASS: %d state/enforcement regressions\n%!" (Stdlib.List.length regressions);
  let contexts = [UnivConstraintSet.empty; state_test_constraint; state_test_bounds;
    UnivConstraintSet.union state_test_constraint state_test_bounds;
    state_test_impossible; singleton state_test_u UnivConstraintType.ConstraintType.Eq state_test_v;
    singleton (Universe.succ state_test_v) UnivConstraintType.ConstraintType.Le state_test_u;
    singleton state_test_u UnivConstraintType.ConstraintType.Eq
      (Universe.sup state_test_v state_test_w);
    UnivConstraintSet.union state_test_constraint
      (UnivConstraintSet.union
        (singleton (Universe.succ state_test_v) UnivConstraintType.ConstraintType.Le state_test_u)
        (singleton (Universe.succ state_test_w) UnivConstraintType.ConstraintType.Le state_test_u))] in
  let universes = [state_test_u; state_test_v; state_test_w; state_test_z;
    Universe.sup state_test_v state_test_w; Universe.succ state_test_u; universe_bench_level O] in
  let count = ref 0 in
  Stdlib.List.iter (fun constraints ->
    require "batch consistency differs from incremental fold"
      (universe_incremental_consistent constraints = universe_bench_consistent constraints);
    let state = prepare_universe_state empty_levels constraints in
    let equal = UniversesDec.eq_universe_dec constraints in
    let less = UniversesDec.leq0_universe_dec constraints in
    let entails = UniversesDec.valid_constraints_dec constraints in
    Stdlib.List.iter (fun u -> Stdlib.List.iter (fun v ->
      let forward = universe_reference_leqb constraints u v in
      let backward = universe_reference_leqb constraints v u in
      require "batch query differs from incremental fold"
        (forward = universe_incremental_reference_leqb constraints u v);
      require "state inequality differs from reference" (universe_state_leqb state u v = forward);
      require "state equality differs from reference" (universe_state_eqb state u v = (forward && backward));
      require "inequality decision differs from reference" (decision (less u v) = forward);
      require "equality decision differs from reference" (decision (equal u v) = (forward && backward));
      require "constraint decision differs from reference"
        (decision (entails (singleton u UnivConstraintType.ConstraintType.Le v)) = forward);
      incr count) universes) universes) contexts;
  Printf.printf "PASS: %d differential queries across algebraic and inconsistent contexts\n%!" !count

let time repetitions action =
  Gc.full_major ();
  let start = Sys.time () in
  for _ = 1 to repetitions do require "benchmark result" (action ()) done;
  Sys.time () -. start

let report name old_seconds prepared_seconds =
  Printf.printf "%s: rebuild %.6fs; reuse (including preparation) %.6fs; %.2fx\n%!"
    name old_seconds prepared_seconds (old_seconds /. max 0.000001 prepared_seconds)

let () =
  if Stdlib.Array.length Sys.argv = 4 && Sys.argv.(1) = "--benchmark" then begin
    let size = nat (int_of_string Sys.argv.(2)) in
    let repetitions = int_of_string Sys.argv.(3) in
    let constraints = universe_bench_constraints size in
    let first = universe_bench_level O and last = universe_bench_level size in
    let preparation_start = Sys.time () in
    let state = prepare_universe_state empty_levels constraints in
    let preparation = Sys.time () -. preparation_start in
    let old = time repetitions (fun () -> universe_reference_leqb constraints first last) in
    let reused = time repetitions (fun () -> universe_state_leqb state first last) in
    report "Repeated inequality" old (preparation +. reused);
    let extension = universe_bench_extension size in
    let combined = UnivConstraintSet.union extension constraints in
    let old = time repetitions (fun () -> universe_bench_consistent combined) in
    let reused = time repetitions (fun () ->
      universe_state_consistentb (extend_universe_state state empty_levels extension)) in
    report "Sibling declaration consistency" old (preparation +. reused)
  end

let () =
  if Stdlib.Array.length Sys.argv = 4 && Sys.argv.(1) = "--batch-benchmark" then begin
    let constraints = universe_bench_constraints (nat (int_of_string Sys.argv.(2))) in
    let repetitions = int_of_string Sys.argv.(3) in
    let incremental = time repetitions (fun () -> universe_incremental_consistent constraints) in
    let batched = time repetitions (fun () -> universe_bench_consistent constraints) in
    Printf.printf "Constraint extension (including declarations): incremental %.6fs; batch %.6fs; %.2fx\n%!"
      incremental batched (incremental /. max 0.000001 batched)
  end
