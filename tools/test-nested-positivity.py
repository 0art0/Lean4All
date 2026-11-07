#!/usr/bin/env python3
"""Extract and exercise the typed nested-positivity worker on certified finite inputs."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--switch", default="rocq-dev", help="opam switch containing Rocq")
mode = parser.add_mutually_exclusive_group()
mode.add_argument("--environment-only", action="store_true",
                  help="test the public partial environment API without native typing reification fixtures")
args = parser.parse_args()
root = Path(__file__).resolve().parent.parent
prefix = ["opam", "exec", f"--switch={args.switch}", "--"]
env = os.environ.copy()
env["OCAMLPATH"] = str(root / "template-rocq") + (":" + env["OCAMLPATH"] if env.get("OCAMLPATH") else "")

# Resolve the switch once rather than starting opam for every extracted file.
env = json.loads(subprocess.check_output(
    [*prefix, sys.executable, "-c", "import json, os; print(json.dumps(dict(os.environ)))"],
    env=env, text=True, timeout=60))
prefix = []

with tempfile.TemporaryDirectory(prefix="rocq4all-nested-positivity-") as scratch:
    work = Path(scratch)
    source = work / "NestedPositivityExtraction.v"
    extraction = '''From Stdlib Require Import Extraction ExtrOCamlInt63 ExtrOCamlFloats ExtrOCamlPString.
From MetaRocq.SafeChecker Require Import TemplateNestedKernelTests TemplateUniformityPublicTests.
Extraction Language OCaml.
Separate Extraction nte_run nte_cases nte_native_run nte_native_cases nte_block_run nte_block_cases
 nested_env_run nested_env_positive nested_env_repeated nested_env_negative nested_env_bad_type nested_env_mutual nested_env_sprop_run nested_env_sprop_uniform
 nested_nonuniform_good nested_nonuniform_bad nested_nonuniform_safe_environment
 uniform_direct_run uniform_nested_run uniform_hidden_environment uniform_nonuniform_environment
 uniform_wrong_count uniform_out_of_bounds uniform_zero_count
 uniform_conservative_box uniform_limited_nesting uniform_nested_core_run uniform_direct_core_run.
'''
    if args.environment_only:
        extraction = '''From Stdlib Require Import Extraction ExtrOCamlInt63 ExtrOCamlFloats ExtrOCamlPString.
From MetaRocq.SafeChecker Require Import TemplateNestedKernelTests TemplateUniformityPublicTests.
Extraction Language OCaml.
Separate Extraction nested_env_run nested_env_positive nested_env_repeated nested_env_negative
 nested_env_bad_type nested_env_mutual nested_env_sprop_run nested_env_sprop_uniform
 nested_nonuniform_good nested_nonuniform_bad nested_nonuniform_safe_environment
 uniform_direct_run uniform_nested_run uniform_hidden_environment uniform_nonuniform_environment
 uniform_wrong_count uniform_out_of_bounds uniform_zero_count
 uniform_conservative_box uniform_limited_nesting uniform_nested_core_run uniform_direct_core_run.
'''
    source.write_text(extraction)
    mappings = []
    for folder, namespace in [("utils", "Utils"), ("common", "Common"), ("pcuic", "PCUIC"),
                              ("template-rocq", "Template"), ("template-pcuic", "TemplatePCUIC"),
                              ("safechecker", "SafeChecker")]:
        mappings.extend(["-R", str(root / folder / "theories"), f"MetaRocq.{namespace}"])
    print("Extracting nested checker and regressions", flush=True)
    subprocess.run([*prefix, "rocq", "compile", *mappings, str(source)], cwd=work, env=env, check=True, timeout=60)
    (work / "NestedKernelEnvironmentSmoke.ml").write_text(
        (root / "safechecker/tests/NestedKernelEnvironmentSmoke.ml").read_text())
    harness_source = ("let () = NestedKernelEnvironmentSmoke.run ()\n" if args.environment_only
                      else (root / "safechecker/tests/NestedPositivitySmoke.ml").read_text())
    (work / "NestedPositivitySmoke.ml").write_text(harness_source)
    sources = sorted(p.name for p in work.iterdir() if p.suffix in (".ml", ".mli"))
    ordered = subprocess.check_output([*prefix, "ocamldep", "-sort", *sources], cwd=work, env=env, text=True, timeout=60).split()
    compiler = [*prefix, "ocamlfind", "ocamlc", "-package", "rocq-runtime.kernel", "-rectypes"]
    print(f"Compiling {len(ordered)} extracted OCaml files", flush=True)
    for item in ordered:
        subprocess.run([*compiler, "-w", "-a", "-c", item], cwd=work, env=env, check=True, timeout=60)
    objects = [str(Path(item).with_suffix(".cmo")) for item in ordered if item.endswith(".ml")]
    subprocess.run([*compiler, "-linkpkg", "-o", "nested-positivity-smoke", *objects], cwd=work, env=env, check=True, timeout=60)
    run = [str(work / "nested-positivity-smoke")]
    print("Running extracted checks", flush=True)
    try:
        subprocess.run(run, cwd=work, env=env, check=True, timeout=int(os.environ.get("NESTED_RUN_TIMEOUT", "3600")))
    except subprocess.TimeoutExpired:
        print("INCOMPLETE: runtime limit reached; no verdict for unfinished checks.", file=sys.stderr)
        sys.exit(124)
    outcome = ("partial environment checks passed" if args.environment_only
               else "all nested positivity checks passed")
    print(f"Compiled {len(ordered)} extracted OCaml files; {outcome}.")
