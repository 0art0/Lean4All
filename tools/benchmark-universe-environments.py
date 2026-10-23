#!/usr/bin/env python3
"""Compare complete environment checks from two built source trees on Lean exports.

All extraction/build outputs stay under --workdir. Inputs and both source trees
are read-only. Both variants use the candidate's importer and the existing guard.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import statistics
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--baseline", type=Path, required=True)
parser.add_argument("--candidate", type=Path, default=Path(__file__).resolve().parent.parent)
parser.add_argument("--workdir", type=Path, required=True)
parser.add_argument("--switch", default="rocq-dev")
parser.add_argument("--repeat", type=int, default=5)
parser.add_argument("--timeout", type=int, default=300)
parser.add_argument("--only", choices=["baseline", "candidate"])
parser.add_argument("inputs", type=Path, nargs="+")
args = parser.parse_args()
if args.repeat < 1 or args.timeout < 1:
    parser.error("repeat and timeout must be positive")
args.workdir = args.workdir.resolve()
args.candidate = args.candidate.resolve()
args.baseline = args.baseline.resolve()
inputs = [p.resolve() for p in args.inputs]
args.workdir.mkdir(parents=True, exist_ok=True)
prefix = ["opam", "exec", f"--switch={args.switch}", "--"]

def run(cmd, cwd, env, log):
    with log.open("w") as out:
        subprocess.run(cmd, cwd=cwd, env=env, stdout=out, stderr=subprocess.STDOUT, check=True)

results = {}
for label, source in [("baseline", args.baseline), ("candidate", args.candidate)]:
    if args.only and label != args.only:
        continue
    work = args.workdir / label
    work.mkdir(exist_ok=True)
    extracted = work / "out"
    extracted.mkdir(exist_ok=True)
    extraction = (source / "tools/lean-arena-pipeline/extraction/Extract.v").read_text()
    (work / "Extract.v").write_text(extraction)
    env = os.environ.copy()
    env["OCAMLPATH"] = str(source / "template-rocq")
    mappings = []
    for folder, namespace in [("utils", "Utils"), ("common", "Common"), ("pcuic", "PCUIC"),
                              ("template-rocq", "Template"), ("template-pcuic", "TemplatePCUIC"),
                              ("safechecker", "SafeChecker")]:
        mappings.extend(["-R", str(source / folder / "theories"), f"MetaRocq.{namespace}"])
    run([*prefix, "rocq", "compile", *mappings, "Extract.v"], work, env, work / "extract.log")
    build = work / "build"
    checker, importer = build / "checker", build / "importer"
    checker.mkdir(parents=True, exist_ok=True)
    importer.mkdir(exist_ok=True)
    for directory in [checker, importer]:
        for old in directory.glob("*.ml*"):
            old.unlink()
    for src in extracted.glob("*.ml*"):
        shutil.copy2(src, checker / src.name)
    for src in (args.candidate / "tools/lean-template-import").glob("*.ml"):
        if src.name != "main.ml":
            shutil.copy2(src, importer / src.name)
    shutil.copy2(args.candidate / "tools/benchmarks/UniverseEnvironment.ml", importer / "benchmark.ml")
    (build / "dune-project").write_text("(lang dune 3.0)\n(name universe_environment_benchmark)\n")
    (checker / "dune").write_text("(library (name metalean_checker) (flags (:standard -w -a)) (libraries rocq-runtime.kernel unix))\n")
    (importer / "dune").write_text("(executable (name benchmark) (flags (:standard -w -a)) (libraries metalean_checker yojson unix))\n")
    run([*prefix, "dune", "build", "--root", str(build), "--profile", "release", "importer/benchmark.exe"],
        work, env, work / "build.log")
    provenance = {"revision": subprocess.check_output(["git", "-C", str(source), "rev-parse", "HEAD"], text=True).strip(),
                  "diff_sha256": hashlib.sha256(subprocess.check_output(["git", "-C", str(source), "diff", "HEAD"])).hexdigest()}
    source_digest = hashlib.sha256()
    tracked = subprocess.check_output(["git", "-C", str(source), "ls-files", "-z", "*.v"]).split(b"\0")
    for relative in sorted(name for name in tracked if name):
        source_digest.update(relative + b"\0" + (source / os.fsdecode(relative)).read_bytes())
    provenance["rocq_sources_sha256"] = source_digest.hexdigest()
    provenance["driver_sha256"] = hashlib.sha256((args.candidate / "tools/benchmarks/UniverseEnvironment.ml").read_bytes()).hexdigest()
    importer_digest = hashlib.sha256()
    for module in sorted((args.candidate / "tools/lean-template-import").glob("*.ml")):
        if module.name != "main.ml":
            importer_digest.update(module.name.encode() + b"\0" + module.read_bytes())
    provenance["importer_sha256"] = importer_digest.hexdigest()
    measurements = []
    for item in inputs:
        try:
            call = subprocess.run([str(build / "_build/default/importer/benchmark.exe"), "--repeat", str(args.repeat), str(item)],
                                  cwd=work, env=env, text=True, capture_output=True, timeout=args.timeout)
            if call.stdout.strip():
                result = json.loads(call.stdout.strip().splitlines()[-1])
            else:
                result = {"input": str(item), "error": call.stderr, "exit_code": call.returncode}
        except subprocess.TimeoutExpired:
            result = {"input": str(item), "timeout_seconds": args.timeout}
        result["input_sha256"] = hashlib.sha256(item.read_bytes()).hexdigest()
        measurements.append(result)
        summary = {k: v for k, v in result.items() if k not in ["check_seconds", "cpu_seconds", "allocated_bytes"]}
        for field in ["check_seconds", "cpu_seconds", "allocated_bytes"]:
            if field in result:
                summary["median_" + field] = statistics.median(result[field])
        print(label, json.dumps(summary), flush=True)
    results[label] = {"provenance": provenance, "measurements": measurements}
    (work / "results.json").write_text(json.dumps(results[label], indent=2) + "\n")
if not args.only:
    for old, new in zip(results["baseline"]["measurements"], results["candidate"]["measurements"]):
        if ("accepted" in old) != ("accepted" in new):
            raise SystemExit("Only one checker completed: " + old["input"])
        if "check_seconds" in old and "check_seconds" in new:
            if old["accepted"] != new["accepted"] or old["declarations"] != new["declarations"]:
                raise SystemExit("Checker/import verdict mismatch: " + old["input"])
            ratio = statistics.median(old["cpu_seconds"]) / statistics.median(new["cpu_seconds"])
            print(f"{Path(old['input']).name}: {ratio:.3f}x, accepted={new['accepted']}")
    (args.workdir / "results.json").write_text(json.dumps(results, indent=2) + "\n")
