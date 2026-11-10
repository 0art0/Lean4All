#!/usr/bin/env python3
"""Compare argument-first conversion with its reference worker on synthetic bodies.

Each accepted probe compares a type-code constant with a delta alias. The outer
function ignores its argument and has a body with the requested number of lets.
The fallback case instead passes nonconvertible arguments to that same function.
With --height-scheduling the left head aliases a different right head, and the
reference is the argument-first comparator without height scheduling.
Timing excludes building the environment and reports mean OCaml process CPU time.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

from checker_layout import project_flags, template_dir

ROCQ_SOURCE = r'''From Stdlib Require Import Extraction ExtrOCamlInt63 ExtrOCamlFloats ExtrOCamlPString.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateConversion.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion.
Local Open Scope string_scope.
Module T := Ast.
Module E := Ast.Env.
Definition bench_na := mkBindAnn nAnon Relevant.
Definition bench_type := T.tSort Sort.type0.
Definition bench_universe := T.tSort Sort.type1.
Definition bench_kn (s : string) : kername := (MPfile [], s).
Definition bench_f := T.tConst (bench_kn "f") [].
Definition bench_value := T.tConst (bench_kn "value") [].
Definition bench_alias := T.tConst (bench_kn "alias") [].
Fixpoint bench_work (n : nat) : T.term :=
  match n with
  | 0 => bench_type
  | S n => T.tLetIn bench_na bench_type bench_universe (bench_work n)
  end.
Definition bench_decl ty body : E.constant_body :=
  {| E.cst_type := ty; E.cst_body := Some body; E.cst_universes := Monomorphic_ctx;
     E.cst_relevance := Relevant; E.cst_quot := None ; E.cst_height := 0 |}.
Definition bench_declarations depth :=
  [(bench_kn "f", E.ConstantDecl (bench_decl
      (T.tProd bench_na bench_universe bench_universe)
      (T.tLambda bench_na bench_universe (bench_work depth))));
   (bench_kn "alias", E.ConstantDecl (bench_decl bench_universe bench_value));
   (bench_kn "value", E.ConstantDecl (bench_decl bench_universe bench_type))].
Definition bench_left := T.tApp bench_f [bench_value].
Definition bench_right (fallback : bool) :=
  T.tApp bench_f [if fallback then T.tProd bench_na bench_type bench_type else bench_alias].
Definition bench_reference declarations fallback :=
  untyped_reference_conversion declarations template_exact_universes [] bench_left (bench_right fallback).
Definition bench_lazy declarations fallback :=
  untyped_conversion declarations template_exact_universes [] bench_left (bench_right fallback).
Extraction Language OCaml.
Separate Extraction bench_declarations bench_reference bench_lazy.
'''
HEIGHT_SOURCE = r'''From Stdlib Require Import Extraction ExtrOCamlInt63 ExtrOCamlFloats ExtrOCamlPString.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateConversion.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion.
Local Open Scope string_scope.
Module T := Ast.
Module E := Ast.Env.
Definition bench_na := mkBindAnn nAnon Relevant.
Definition bench_type := T.tSort Sort.type0.
Definition bench_universe := T.tSort Sort.type1.
Definition bench_kn (s : string) : kername := (MPfile [], s).
Definition bench_f := T.tConst (bench_kn "f") [].
Definition bench_g := T.tConst (bench_kn "g") [].
Definition bench_value := T.tConst (bench_kn "value") [].
Definition bench_alias := T.tConst (bench_kn "alias") [].
Fixpoint bench_work (n : nat) : T.term :=
  match n with
  | 0 => bench_type
  | S n => T.tLetIn bench_na bench_type bench_universe (bench_work n)
  end.
Definition bench_decl ty body height : E.constant_body :=
  {| E.cst_type := ty; E.cst_body := Some body; E.cst_universes := Monomorphic_ctx;
     E.cst_relevance := Relevant; E.cst_quot := None ; E.cst_height := height |}.
Definition bench_declarations depth :=
  [(bench_kn "f", E.ConstantDecl (bench_decl
      (T.tProd bench_na bench_universe bench_universe) bench_g 2));
   (bench_kn "g", E.ConstantDecl (bench_decl
      (T.tProd bench_na bench_universe bench_universe)
      (T.tLambda bench_na bench_universe (bench_work depth)) 1));
   (bench_kn "alias", E.ConstantDecl (bench_decl bench_universe bench_value 2));
   (bench_kn "value", E.ConstantDecl (bench_decl bench_universe bench_type 1))].
Definition bench_left := T.tApp bench_f [bench_value].
Definition bench_right (fallback : bool) :=
  T.tApp bench_g [if fallback then T.tProd bench_na bench_type bench_type else bench_alias].
Definition bench_reference declarations fallback :=
  untyped_argument_conversion declarations template_exact_universes [] bench_left (bench_right fallback).
Definition bench_lazy declarations fallback :=
  untyped_conversion declarations template_exact_universes [] bench_left (bench_right fallback).
Extraction Language OCaml.
Separate Extraction bench_declarations bench_reference bench_lazy.
'''
OCAML_MAIN = r'''let rec nat = function 0 -> Datatypes.O | n -> Datatypes.S (nat (n-1))
let run comparator declarations fallback =
  match (comparator declarations fallback).Partial.value (Obj.repr ()) with
  | Datatypes.Some true -> ()
  | _ -> failwith "expected successful comparison"
let measure repeat f =
  Gc.full_major (); let before = Sys.time () in
  for _ = 1 to repeat do f () done;
  (Sys.time () -. before) /. float_of_int repeat
let () =
  Stdlib.List.iter (fun depth ->
    let declarations = LazyDeltaBench.bench_declarations (nat depth) in
    Stdlib.List.iter (fun fallback ->
      let eager = measure REPEAT (fun () -> run LazyDeltaBench.bench_reference declarations fallback) in
      let lazy_ = measure REPEAT (fun () -> run LazyDeltaBench.bench_lazy declarations fallback) in
      Printf.printf "{\"depth\":%d,\"fallback\":%b,\"reference_seconds\":%.9f,\"lazy_seconds\":%.9f}\n%!"
        depth fallback eager lazy_) [false;true]) DEPTHS
'''


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument("--workdir", type=Path, required=True)
    parser.add_argument("--switch", default="rocq-dev")
    parser.add_argument("--depths", type=int, nargs="+", default=[0, 50, 200, 500])
    parser.add_argument("--repeat", type=int, default=20)
    parser.add_argument("--height-scheduling", action="store_true",
                        help="compare different constant heads against the argument-first worker")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.repeat < 1 or any(depth < 0 for depth in args.depths):
        parser.error("repeat must be positive and depths must be nonnegative")
    root = args.source.resolve()
    args.workdir.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="lazy-delta-", dir=args.workdir.resolve()))
    prefix = ["opam", "exec", f"--switch={args.switch}", "--"]
    env = os.environ.copy()
    env["OCAMLPATH"] = str(template_dir(root)) + (":" + env["OCAMLPATH"] if env.get("OCAMLPATH") else "")
    runtime_sources = [
        "safechecker/theories/template-cumulativity-checker/TemplateConversionDeltaHeights.v",
        "safechecker/theories/template-cumulativity-checker/TemplateConversionLazyDelta.v",
        "safechecker/theories/template-cumulativity-checker/TemplateConversionLazyDeltaBackend.v",
        "safechecker/theories/almost-untyped-template-checker/UntypedConversion.v",
    ]
    source_hashes = {}
    for filename in runtime_sources:
        path = root / filename
        data = path.read_bytes()
        aux = path.with_name("." + path.stem + ".aux")
        if not path.with_suffix(".vo").is_file() or not aux.is_file() or hashlib.md5(data).hexdigest() not in aux.read_text().splitlines()[0]:
            parser.error(f"build {filename} before running the benchmark")
        source_hashes[filename] = hashlib.sha256(data).hexdigest()
    mappings: list[str] = []
    for project, namespace in [("utils", "Utils"), ("common", "Common"), ("pcuic", "PCUIC"),
                               ("template", "Template"), ("template", "TemplatePCUIC"),
                               ("safechecker", "SafeChecker")]:
        mappings.extend(project_flags(root, project, namespace))
    with (work / "build.log").open("w") as log:
        def build(command: list[str]) -> None:
            subprocess.run(prefix + command, cwd=work, env=env, check=True, stdout=log, stderr=log)

        (work / "LazyDeltaBench.v").write_text(HEIGHT_SOURCE if args.height_scheduling else ROCQ_SOURCE)
        build(["rocq", "compile", *mappings, "LazyDeltaBench.v"])
        files = sorted(p.name for p in work.iterdir() if p.suffix in (".ml", ".mli"))
        ordered = subprocess.check_output(prefix + ["ocamldep", "-sort", *files], cwd=work, env=env, text=True).split()
        compiler = ["ocamlfind", "ocamlc", "-package", "rocq-runtime.kernel", "-rectypes"]
        for filename in ordered:
            build([*compiler, "-w", "-a", "-c", filename])
        host = OCAML_MAIN.replace("REPEAT", str(args.repeat)).replace("DEPTHS", "[" + ";".join(map(str, args.depths)) + "]")
        (work / "BenchMain.ml").write_text(host)
        build([*compiler, "-w", "-a", "-c", "BenchMain.ml"])
        objects = [str(Path(f).with_suffix(".cmo")) for f in ordered if f.endswith(".ml")]
        build([*compiler, "-linkpkg", "-o", "lazy-delta-bench", *objects, "BenchMain.cmo"])
    output = subprocess.check_output([str(work / "lazy-delta-bench")], cwd=work, env=env, text=True)
    result = {
        "mode": "different-head-height-scheduling" if args.height_scheduling else "same-head-argument-probe",
        "source_commit": subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip(),
        "runtime_source_sha256": source_hashes,
        "source_tree_dirty": bool(subprocess.check_output(["git", "status", "--porcelain"], cwd=root, text=True)),
        "measurement": "mean process CPU seconds per comparison; environment construction excluded",
        "repeat": args.repeat,
        "rocq_version": subprocess.check_output(prefix + ["rocq", "--print-version"], cwd=work, env=env, text=True).strip(),
        "ocaml_version": subprocess.check_output(prefix + ["ocamlc", "--version"], cwd=work, env=env, text=True).strip(),
        "build_directory": str(work),
        "samples": [json.loads(line) for line in output.splitlines()],
    }
    rendered = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(rendered)
    print(rendered, end="")


if __name__ == "__main__":
    main()
