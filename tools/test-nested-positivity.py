#!/usr/bin/env python3
"""Extract and exercise the typed nested-positivity worker on certified finite inputs."""
import argparse
import json
import os
from pathlib import Path
from checker_layout import project_flags, template_dir
import subprocess
import sys
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--switch", default="rocq-dev", help="opam switch containing Rocq")
mode = parser.add_mutually_exclusive_group()
mode.add_argument("--environment-only", action="store_true",
                  help="test the public partial environment API without native typing reification fixtures")
mode.add_argument("--model-environments", action="store_true",
                  help="also exercise model capture source fixtures (requires built setmodel)")
args = parser.parse_args()
if args.model_environments:
    args.environment_only = True
root = Path(__file__).resolve().parent.parent
prefix = ["opam", "exec", f"--switch={args.switch}", "--"]
env = os.environ.copy()
env["OCAMLPATH"] = str(template_dir(root)) + (":" + env["OCAMLPATH"] if env.get("OCAMLPATH") else "")

# Resolve the switch once rather than starting opam for every extracted file.
env = json.loads(subprocess.check_output(
    [*prefix, sys.executable, "-c", "import json, os; print(json.dumps(dict(os.environ)))"],
    env=env, text=True, timeout=60))
prefix = []

with tempfile.TemporaryDirectory(prefix="rocq4all-nested-positivity-") as scratch:
    work = Path(scratch)
    source = work / "NestedPositivityExtraction.v"
    extraction = '''From Stdlib Require Import Extraction ExtrOCamlInt63 ExtrOCamlFloats ExtrOCamlPString.
From MetaRocq.SafeChecker Require Import TemplateNestedKernelTests TemplateUniformityPublicTests TemplateNestedKernelNonuniformTests TemplateNestedNonuniformCounterexample.
Extraction Language OCaml.
Separate Extraction nte_run nte_cases nnc_cases nte_native_run nte_native_cases nte_block_run nte_block_cases
 nested_env_run nested_env_positive nested_env_repeated nested_env_negative nested_env_bad_type nested_env_mutual nested_env_sprop_run nested_env_sprop_uniform
 nested_nonuniform_good nested_nonuniform_bad nested_nonuniform_safe_environment
 nested_lift_argument nested_lift_parameter_argument
 uniform_direct_run uniform_nested_run uniform_hidden_environment uniform_nonuniform_environment
 uniform_wrong_count uniform_out_of_bounds uniform_zero_count
 uniform_conservative_box uniform_limited_nesting uniform_nested_core_run uniform_direct_core_run
 nested_env_nested_container nested_env_dead_capture
 nested_nonuniform_generic nested_nonuniform_bad_generic_environment nested_nonuniform_good_generic_environment nested_nonuniform_safe_generic_environment.
'''
    if args.environment_only:
        extraction = '''From Stdlib Require Import Extraction ExtrOCamlInt63 ExtrOCamlFloats ExtrOCamlPString.
From MetaRocq.SafeChecker Require Import TemplateNestedKernelTests TemplateUniformityPublicTests TemplateNestedKernelNonuniformTests.
Extraction Language OCaml.
Separate Extraction nested_env_run nested_env_positive nested_env_repeated nested_env_negative
 nested_env_bad_type nested_env_mutual nested_env_sprop_run nested_env_sprop_uniform
 nested_nonuniform_good nested_nonuniform_bad nested_nonuniform_safe_environment
 nested_lift_argument nested_lift_parameter_argument
 uniform_direct_run uniform_nested_run uniform_hidden_environment uniform_nonuniform_environment
 uniform_wrong_count uniform_out_of_bounds uniform_zero_count
 uniform_conservative_box uniform_limited_nesting uniform_nested_core_run uniform_direct_core_run
 nested_env_nested_container nested_env_dead_capture
 nested_nonuniform_generic nested_nonuniform_bad_generic_environment nested_nonuniform_good_generic_environment nested_nonuniform_safe_generic_environment.
'''
    if args.model_environments:
        extraction = extraction.replace("Separate Extraction", "From MetaRocq.SetModel Require Import NestedGenericMaterialCapturesTests.\nSeparate Extraction")
        extraction = extraction.rstrip().removesuffix(".") + " ngm_public_environment ngm_beta_public_environment ngp_public_environment.\n"
    source.write_text(extraction)
    mappings = []
    for folder, namespace in [("utils", "Utils"), ("common", "Common"), ("pcuic", "PCUIC"),
                              ("template", "Template"), ("template", "TemplatePCUIC"),
                              ("safechecker", "SafeChecker")]:
        mappings.extend(project_flags(root, folder, namespace))
    print("Extracting nested checker and regressions", flush=True)
    if args.model_environments:
        mappings.extend(["-R", str(root / "setmodel/theories"), "MetaRocq.SetModel"])
    subprocess.run([*prefix, "rocq", "compile", *mappings, str(source)], cwd=work, env=env, check=True, timeout=60)
    (work / "NestedKernelEnvironmentSmoke.ml").write_text(
        (root / "safechecker/tests/NestedKernelEnvironmentSmoke.ml").read_text())
    harness_source = ("let () = NestedKernelEnvironmentSmoke.run ()\n" if args.environment_only
                      else (root / "safechecker/tests/NestedPositivitySmoke.ml").read_text())
    if args.model_environments:
        # rc_notin exclusions: a recursive constructor argument is captured as a
        # uniform parameter of an inner nested container (paper, pos_arg_is_nested).
        for label, fixture in [("phantom fixed recursive value rejected (rc_notin)", "ngm_public_environment"),
                               ("beta-dependent recursive value rejected (rc_notin)", "ngm_beta_public_environment"),
                               ("neutral projection capture rejected (rc_notin)", "ngp_public_environment")]:
            harness_source += (f"let () = NestedKernelEnvironmentSmoke.check \"{label}\" false "
                               f"(TemplateNestedKernelTests.nested_env_run NestedGenericMaterialCapturesTests.{fixture})\n")
        harness_source += "let () = if !NestedKernelEnvironmentSmoke.failures <> 0 then failwith \"model environment checks failed\"\n"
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
