#!/usr/bin/env python3
"""Extract and exercise the total direct environment checker after make safechecker."""
import argparse
import os
from pathlib import Path
from checker_layout import project_flags
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--switch", default="rocq-dev", help="opam switch containing Rocq")
args = parser.parse_args()
root = Path(__file__).resolve().parent.parent
prefix = ["opam", "exec", f"--switch={args.switch}", "--"]
env = os.environ.copy()
env["OCAMLPATH"] = str(root / "template-rocq") + (":" + env["OCAMLPATH"] if env.get("OCAMLPATH") else "")

with tempfile.TemporaryDirectory(prefix="rocq4all-direct-env-") as scratch:
    work = Path(scratch)
    source = work / "DirectEnvironmentExtraction.v"
    source.write_text('''From Stdlib Require Import Extraction ExtrOCamlInt63 ExtrOCamlFloats ExtrOCamlPString.
From MetaRocq.SafeChecker Require Import TemplateDirectInductiveTests.
Extraction Language OCaml.
Separate Extraction inductive_test_run inductive_test_run_environment
  inductive_test_environment inductive_test_block inductive_test_kn inductive_test_nullary
  inductive_test_recursive inductive_test_negative inductive_test_mutual inductive_test_record
  inductive_test_user_constant.
''')
    mappings = []
    for folder, namespace in [("utils", "Utils"), ("common", "Common"), ("pcuic", "PCUIC"),
                              ("template-rocq", "Template"), ("template-pcuic", "TemplatePCUIC"),
                              ("safechecker", "SafeChecker")]:
        mappings.extend(project_flags(root, folder, namespace))
    subprocess.run([*prefix, "rocq", "compile", *mappings, str(source)], cwd=work, env=env, check=True)
    (work / "DirectInductiveSmoke.ml").write_text((root / "safechecker/tests/DirectInductiveSmoke.ml").read_text())
    sources = sorted(p.name for p in work.iterdir() if p.suffix in (".ml", ".mli"))
    ordered = subprocess.check_output([*prefix, "ocamldep", "-sort", *sources], cwd=work, env=env, text=True).split()
    compiler = [*prefix, "ocamlfind", "ocamlc", "-package", "rocq-runtime.kernel", "-rectypes"]
    for item in ordered:
        subprocess.run([*compiler, "-w", "-a", "-c", item], cwd=work, env=env, check=True)
    objects = [str(Path(item).with_suffix(".cmo")) for item in ordered if item.endswith(".ml")]
    subprocess.run([*compiler, "-linkpkg", "-o", "direct-environment-smoke", *objects], cwd=work, env=env, check=True)
    subprocess.run([str(work / "direct-environment-smoke")], cwd=work, env=env, check=True)
    print(f"Compiled {len(ordered)} extracted OCaml files; all direct environment checks passed.")
