#!/usr/bin/env python3
"""Extract and exercise the partial nested-positivity worker on certified finite inputs."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--switch", default="rocq-dev", help="opam switch containing Rocq")
args = parser.parse_args()
root = Path(__file__).resolve().parent.parent
prefix = ["opam", "exec", f"--switch={args.switch}", "--"]
env = os.environ.copy()
env["OCAMLPATH"] = str(root / "template-rocq") + (":" + env["OCAMLPATH"] if env.get("OCAMLPATH") else "")

with tempfile.TemporaryDirectory(prefix="rocq4all-nested-positivity-") as scratch:
    work = Path(scratch)
    source = work / "NestedPositivityExtraction.v"
    source.write_text('''From Stdlib Require Import Extraction ExtrOCamlInt63 ExtrOCamlFloats ExtrOCamlPString.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityTests TemplateNestedPositivityNativeTests.
Extraction Language OCaml.
Separate Extraction nt_extracted_examples nt_native_extracted_result.
''')
    mappings = []
    for folder, namespace in [("utils", "Utils"), ("common", "Common"), ("pcuic", "PCUIC"),
                              ("template-rocq", "Template"), ("template-pcuic", "TemplatePCUIC"),
                              ("safechecker", "SafeChecker")]:
        mappings.extend(["-R", str(root / folder / "theories"), f"MetaRocq.{namespace}"])
    subprocess.run([*prefix, "rocq", "compile", *mappings, str(source)], cwd=work, env=env, check=True)
    (work / "NestedPositivitySmoke.ml").write_text((root / "safechecker/tests/NestedPositivitySmoke.ml").read_text())
    sources = sorted(p.name for p in work.iterdir() if p.suffix in (".ml", ".mli"))
    ordered = subprocess.check_output([*prefix, "ocamldep", "-sort", *sources], cwd=work, env=env, text=True).split()
    compiler = [*prefix, "ocamlfind", "ocamlc", "-package", "rocq-runtime.kernel", "-rectypes"]
    for item in ordered:
        subprocess.run([*compiler, "-w", "-a", "-c", item], cwd=work, env=env, check=True)
    objects = [str(Path(item).with_suffix(".cmo")) for item in ordered if item.endswith(".ml")]
    subprocess.run([*compiler, "-linkpkg", "-o", "nested-positivity-smoke", *objects], cwd=work, env=env, check=True)
    subprocess.run([str(work / "nested-positivity-smoke")], cwd=work, env=env, check=True)
    print(f"Compiled {len(ordered)} extracted OCaml files; all nested positivity checks passed.")
