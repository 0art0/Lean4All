#!/usr/bin/env python3
"""Extract universe-state regressions; optionally benchmark incremental checking."""
import argparse
import os
from pathlib import Path
from checker_layout import template_dir
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--switch", default="rocq-dev", help="opam switch containing Rocq")
benchmarks = parser.add_mutually_exclusive_group()
benchmarks.add_argument("--benchmark", action="store_true", help="also time the previous algorithm against state reuse")
benchmarks.add_argument("--batch-benchmark", action="store_true", help="time original constraint folding against batch solving")
parser.add_argument("--size", type=int, default=32, help="number of constraints in the benchmark prefix")
parser.add_argument("--iterations", type=int, default=50, help="queries or sibling declarations per timing")
args = parser.parse_args()
if args.size < 1 or args.iterations < 1:
    parser.error("size and iterations must be positive")
root = Path(__file__).resolve().parent.parent
prefix = ["opam", "exec", f"--switch={args.switch}", "--"]
env = os.environ.copy()
env["OCAMLPATH"] = str(template_dir(root)) + (":" + env["OCAMLPATH"] if env.get("OCAMLPATH") else "")

with tempfile.TemporaryDirectory(prefix="rocq4all-universe-state-") as scratch:
    work = Path(scratch)
    source = work / "UniverseStateExtraction.v"
    source.write_text('''From Stdlib Require Import Extraction ExtrOCamlInt63 ExtrOCamlFloats ExtrOCamlPString.
From MetaRocq.Common Require Import UniverseStateTests UniversesDec UniverseState.
Extraction Language OCaml.
Separate Extraction universe_batch_regressions universe_incremental_reference_leqb
  universe_incremental_consistent state_test_results state_test_base state_test_extension state_test_bad_extension
  state_test_empty state_test_u state_test_v state_test_w state_test_z state_test_constraint
  state_test_bounds state_test_impossible universe_reference_leqb universe_bench_constraints
  universe_bench_level universe_bench_prepare universe_bench_extension universe_bench_consistent
  universe_state_leqb universe_state_eqb universe_state_constraintsb universe_state_consistentb
  prepare_universe_state extend_universe_state eq_universe_dec leq0_universe_dec valid_constraints_dec.
''')
    mappings = []
    for folder, namespace in [("utils", "Utils"), ("common", "Common")]:
        mappings.extend(["-R", str(root / folder / "theories"), f"MetaRocq.{namespace}"])
    subprocess.run([*prefix, "rocq", "compile", *mappings, str(source)], cwd=work, env=env, check=True)
    (work / "UniverseStateSmoke.ml").write_text((root / "common/tests/UniverseStateSmoke.ml").read_text())
    sources = sorted(p.name for p in work.iterdir() if p.suffix in (".ml", ".mli"))
    ordered = subprocess.check_output([*prefix, "ocamldep", "-sort", *sources], cwd=work, env=env, text=True).split()
    native = args.batch_benchmark
    compiler = [*prefix, "ocamlfind", "ocamlopt" if native else "ocamlc", "-package", "rocq-runtime.kernel", "-rectypes"]
    for item in ordered:
        subprocess.run([*compiler, "-w", "-a", "-c", item], cwd=work, env=env, check=True)
    objects = [str(Path(item).with_suffix(".cmx" if native else ".cmo")) for item in ordered if item.endswith(".ml")]
    subprocess.run([*compiler, "-linkpkg", "-o", "universe-state-smoke", *objects], cwd=work, env=env, check=True)
    benchmark = ["--batch-benchmark" if native else "--benchmark", str(args.size), str(args.iterations)] if (args.benchmark or native) else []
    subprocess.run([str(work / "universe-state-smoke"), *benchmark], cwd=work, env=env, check=True)
    print(f"Compiled {len(ordered)} extracted OCaml files; all universe-state checks passed.")
