#!/usr/bin/env python3
"""Extract and exercise the partial nested-positivity worker on certified finite inputs."""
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
mode.add_argument("--generate-native-traces", action="store_true",
                    help="regenerate the untrusted call traces checked by the native regressions")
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
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityTests TemplateNestedPositivityNativeTests TemplateNestedPositivityAPITests TemplateNestedKernelEnvironmentTests TemplateNestedPositivityCandidateTests TemplateNestedPositivityExhaustiveTests TemplateNestedPositivityTypedExhaustiveTests TemplateUniformityPublicTests.
Extraction Language OCaml.
Separate Extraction nt_extracted_examples nt_native_extracted_result nt_certified_api_examples nt_candidate_examples nt_candidate_search_examples ne_run nte_run nte_cases nte_block_run nte_block_cases ne_cases ne_native_cases ne_certified_examples
 nested_env_run nested_env_positive nested_env_repeated nested_env_negative nested_env_bad_type nested_env_mutual nested_env_sprop_run nested_env_sprop_uniform
 uniform_direct_run uniform_nested_run uniform_hidden_environment uniform_nonuniform_environment
 uniform_wrong_count uniform_out_of_bounds uniform_zero_count
 uniform_conservative_box uniform_limited_nesting uniform_nested_core_run uniform_direct_core_run.
'''
    if args.environment_only:
        extraction = '''From Stdlib Require Import Extraction ExtrOCamlInt63 ExtrOCamlFloats ExtrOCamlPString.
From MetaRocq.SafeChecker Require Import TemplateNestedKernelEnvironmentTests TemplateUniformityPublicTests.
Extraction Language OCaml.
Separate Extraction nested_env_run nested_env_positive nested_env_repeated nested_env_negative
 nested_env_bad_type nested_env_mutual nested_env_sprop_run nested_env_sprop_uniform
 uniform_direct_run uniform_nested_run uniform_hidden_environment uniform_nonuniform_environment
 uniform_wrong_count uniform_out_of_bounds uniform_zero_count
 uniform_conservative_box uniform_limited_nesting uniform_nested_core_run uniform_direct_core_run.
'''
    if args.generate_native_traces:
        extraction = '''From Stdlib Require Import Extraction ExtrOCamlInt63 ExtrOCamlFloats ExtrOCamlPString.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityNativeData
 PCUICNativeTypingReification TemplateNestedPositivity.
Definition native_constructor_body := nested_template_body nt_native_prefix
 native_owner.(inductive_mind) (nested_template_instance nt_native_block) nt_native_arities.
Definition native_constructor_requests := List.map (nt_constructor nil None nil 0 native_owner
 (nested_template_instance nt_native_block) false) nt_native_types.
Extraction Language OCaml.
Separate Extraction native_constructor_body native_constructor_requests.
'''
    source.write_text(extraction)
    mappings = []
    for folder, namespace in [("utils", "Utils"), ("common", "Common"), ("pcuic", "PCUIC"),
                              ("template-rocq", "Template"), ("template-pcuic", "TemplatePCUIC"),
                              ("safechecker", "SafeChecker")]:
        mappings.extend(["-R", str(root / folder / "theories"), f"MetaRocq.{namespace}"])
    print("Extracting nested checker and regressions", flush=True)
    subprocess.run([*prefix, "rocq", "compile", *mappings, str(source)], cwd=work, env=env, check=True, timeout=60)
    harness = "NestedPositivityTrace.ml" if args.generate_native_traces else "NestedPositivitySmoke.ml"
    if not args.generate_native_traces:
        (work / "NestedKernelEnvironmentSmoke.ml").write_text(
            (root / "safechecker/tests/NestedKernelEnvironmentSmoke.ml").read_text())
    harness_source = ("let () = NestedKernelEnvironmentSmoke.run ()\n" if args.environment_only
                      else (root / "safechecker/tests" / harness).read_text())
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
    if args.generate_native_traces:
        run.append(str(root / "safechecker/theories/TemplateNestedPositivityNativeTraces.v"))
    print("Running extracted checks", flush=True)
    try:
        subprocess.run(run, cwd=work, env=env, check=True, timeout=60)
    except subprocess.TimeoutExpired:
        print("INCOMPLETE: runtime limit reached; no verdict for unfinished checks.", file=sys.stderr)
        sys.exit(124)
    outcome = ("traces generated; rebuild NativeTests to verify them" if args.generate_native_traces
               else "partial environment checks passed" if args.environment_only
               else "all nested positivity checks passed")
    print(f"Compiled {len(ordered)} extracted OCaml files; {outcome}.")
