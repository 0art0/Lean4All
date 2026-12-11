#!/usr/bin/env python3
"""Check open division/remainder worker equations with the proved validator.

Requires the local Rocq/OCaml build dependencies and compiled Pipeline Driver.
Run under the same opam environment as the project. Builds a temporary extracted
validator; it never replaces checker.exe or grants an arithmetic shortcut.
It separately checks dependent worker signatures. A constant-zero worker is a
positive typing control, while the forged equation controls must reject.
"""
import argparse
import copy
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[3]
TIMEOUT = int(os.environ.get("R4A_TIMEOUT", "120"))

PROBE = r"""
From MetaRocq.Pipeline Require Import Driver.
From MetaRocq.SafeChecker Require Import TemplateNatWorkerEquation TemplateNatArithmeticBackend TemplateNatBooleanFrameValidation TemplateNatFrameArguments TemplateNatWorkerFunction TemplateNatWorkerBound TemplateNatWorkerEntry TemplateNatWorkerDependencies TemplateNatWorkerCodes
 TemplateDirectCheck TemplateDirectEnvCheck TemplateConversion TemplateConversionFoundations.
From MetaRocq.TemplatePCUIC Require Import TemplateNatLiteralInference TemplateNatBooleanType.
From MetaRocq.Export Require Import ExportJsonEnv ExportJsonTerm.
From MetaRocq.Template Require Import Ast TemplateBasicAst.
From MetaRocq.Utils Require Import utils.
From Partial Require Import Partial.
From Stdlib Require Import Extraction.
Fixpoint worker_open t : Ast.Env.context * Ast.term :=
 match t with
 | Ast.tLambda na T body =>
   let '(context,result) := worker_open body in
   (context ++ [Ast.Env.vass na T],result)
 | _ => ([],t)
 end.
Definition worker_probe environment expression expected :=
 match ExportJsonEnv.parse_env environment, ExportJsonTerm.parse_term_file expression,
   ExportJsonTerm.parse_term_file expected with
 | Some env, Some wrapped, Some wrapped_expected =>
   let '(context,term) := worker_open wrapped in
   let '(right_context,rhs) := worker_open wrapped_expected in
   match List.rev context with
   | first::_ => match first.(TemplateBasicAst.decl_type) with
     | Ast.tInd ind [] =>
       if arithmetic_context_same context right_context then
       p_bind (arithmetic_worker_environment_check true env Monomorphic_ctx
         ind context term rhs)
        (fun answer => p_ret (Some (match answer with Some _ => true | None => false end)))
       else p_ret None
     | _ => p_ret None end
   | _ => p_ret None end
 | _,_,_ => p_ret None
 end.
Definition frame_probe environment nat boolean negate positive negative body (invalid_arguments : bool) :=
 match ExportJsonEnv.parse_env environment, ExportJsonTerm.parse_term_file nat,
 ExportJsonTerm.parse_term_file boolean, ExportJsonTerm.parse_term_file negate,
 ExportJsonTerm.parse_term_file positive, ExportJsonTerm.parse_term_file negative,
 ExportJsonTerm.parse_term_file body with
 | Some raw, Some (Ast.tInd nind []), Some (Ast.tInd bind []),
 Some nt, Some pt, Some qt, Some term =>
 let levels := direct_ext_levels raw.(Ast.Env.universes) Monomorphic_ctx in
 let constraints := direct_ext_constraints raw.(Ast.Env.universes) Monomorphic_ctx in
 let universes := template_environment_universes constraints raw.(Ast.Env.retroknowledge)
  (template_summary_of raw.(Ast.Env.declarations)) in
 match template_nat_literal_type raw.(Ast.Env.declarations) nind,
       template_boolean_literal_type raw.(Ast.Env.declarations) bind with
 | Some _, Some _ =>
 p_bind (arithmetic_validate_frame raw.(Ast.Env.declarations) universes
  (direct_sortb true levels) (direct_instanceb levels constraints) nind bind nt pt qt term)
  (fun result => match result with
   | Some _ => p_bind (arithmetic_frame_arguments_check raw.(Ast.Env.declarations) universes
     (direct_sortb true levels) (direct_instanceb levels constraints)
     nind bind nt pt qt (arithmetic_raw_frame_context nind bind nt pt qt)
     [Ast.tRel 5; Ast.tRel 4;
       (if invalid_arguments then Ast.tNat nind (NatLit.of_N 0) else Ast.tRel 3);
       Ast.tRel 2; Ast.tRel 1; Ast.tRel 0])
      (fun accepted => p_ret (Some (match accepted with Some _ => true | None => false end)))
   | None => p_ret (Some false) end)
 | _, _ => p_ret (Some false) end
 | _,_,_,_,_,_,_ => p_ret None
 end.
Definition initial_bound_probe environment nat bound mapper :=
 match ExportJsonEnv.parse_env environment, ExportJsonTerm.parse_term_file nat,
 ExportJsonTerm.parse_term_file bound, ExportJsonTerm.parse_term_file mapper with
 | Some env, Some (Ast.tInd ind []), Some bound, Some mapper =>
   let levels := direct_ext_levels env.(Ast.Env.universes) Monomorphic_ctx in
   let constraints := direct_ext_constraints env.(Ast.Env.universes) Monomorphic_ctx in
   let universes := template_environment_universes constraints env.(Ast.Env.retroknowledge)
     (template_summary_of env.(Ast.Env.declarations)) in
   p_bind (arithmetic_initial_bound_check env.(Ast.Env.declarations) universes
     (direct_sortb true levels) (direct_instanceb levels constraints) ind bound mapper)
    (fun answer => p_ret (Some (match answer with Some _ => true | None => false end)))
 | _,_,_,_ => p_ret None
 end.

Definition bound_map_probe environment nat bound order subtract mapper :=
 match ExportJsonEnv.parse_env environment, ExportJsonTerm.parse_term_file nat,
 ExportJsonTerm.parse_term_file bound, ExportJsonTerm.parse_term_file order,
 ExportJsonTerm.parse_term_file subtract, ExportJsonTerm.parse_term_file mapper with
 | Some env, Some (Ast.tInd ind []), Some bound, Some order, Some subtract, Some mapper =>
   let levels := TemplateDirectEnvCheck.direct_ext_levels env.(Ast.Env.universes) Monomorphic_ctx in
   let constraints := TemplateDirectEnvCheck.direct_ext_constraints env.(Ast.Env.universes) Monomorphic_ctx in
   let universes := TemplateConversion.template_environment_universes (snd env.(Ast.Env.universes))
    env.(Ast.Env.retroknowledge) (template_summary_of env.(Ast.Env.declarations)) in
   p_bind (arithmetic_recursive_bound_check env.(Ast.Env.declarations) universes
    (TemplateDirectEnvCheck.direct_sortb true levels)
    (TemplateDirectCheck.direct_instanceb levels constraints) ind bound order subtract
    (Ast.tNat ind (NatLit.of_N 0)) mapper)
    (fun answer => p_ret (Some (match answer with Some _ => true | None => false end)))
 | _,_,_,_,_,_ => p_ret None
 end.


Definition dependencies_probe environment nat bound worker order predecessor subtract mapper :=
 match ExportJsonEnv.parse_env environment, ExportJsonTerm.parse_term_file nat,
 ExportJsonTerm.parse_term_file bound, ExportJsonTerm.parse_term_file worker,
 ExportJsonTerm.parse_term_file order, ExportJsonTerm.parse_term_file predecessor,
 ExportJsonTerm.parse_term_file subtract, ExportJsonTerm.parse_term_file mapper with
 | Some env, Some (Ast.tInd ind []), Some bound, Some worker, Some order,
   Some predecessor, Some subtract, Some mapper =>
   let levels := TemplateDirectEnvCheck.direct_ext_levels env.(Ast.Env.universes) Monomorphic_ctx in
   let constraints := TemplateDirectEnvCheck.direct_ext_constraints env.(Ast.Env.universes) Monomorphic_ctx in
   let universes := TemplateConversion.template_environment_universes (snd env.(Ast.Env.universes))
    env.(Ast.Env.retroknowledge) (template_summary_of env.(Ast.Env.declarations)) in
   p_bind (arithmetic_worker_dependencies_check env.(Ast.Env.declarations) universes
    (TemplateDirectEnvCheck.direct_sortb true levels)
    (TemplateDirectCheck.direct_instanceb levels constraints) ind bound worker order predecessor subtract mapper)
    (fun answer => p_ret (Some (match answer with Some _ => true | None => false end)))
 | _,_,_,_,_,_,_,_ => p_ret None
 end.

Set Extraction Output Directory "extracted".

Definition function_probe environment nat bound zero function :=
 match ExportJsonEnv.parse_env environment, ExportJsonTerm.parse_term_file nat,
 ExportJsonTerm.parse_term_file bound, ExportJsonTerm.parse_term_file zero,
 ExportJsonTerm.parse_term_file function with
 | Some env, Some (Ast.tInd ind []), Some bound, Some zero, Some function =>
   let levels := TemplateDirectEnvCheck.direct_ext_levels env.(Ast.Env.universes) Monomorphic_ctx in
   let constraints := TemplateDirectEnvCheck.direct_ext_constraints env.(Ast.Env.universes) Monomorphic_ctx in
   let universes := TemplateConversion.template_environment_universes (snd env.(Ast.Env.universes))
    env.(Ast.Env.retroknowledge) (template_summary_of env.(Ast.Env.declarations)) in
   p_bind (arithmetic_worker_signature_check env.(Ast.Env.declarations) universes
    (TemplateDirectEnvCheck.direct_sortb true levels)
    (TemplateDirectCheck.direct_instanceb levels constraints) ind bound function)
    (fun answer => p_ret (Some (match answer with Some _ => true | None => false end)))
 | _,_,_,_,_ => p_ret None
 end.
Definition step_probe environment nat bound function rhs :=
 match ExportJsonEnv.parse_env environment, ExportJsonTerm.parse_term_file nat,
 ExportJsonTerm.parse_term_file bound, ExportJsonTerm.parse_term_file function,
 ExportJsonTerm.parse_term_file rhs with
 | Some env, Some (Ast.tInd ind []), Some bound, Some function, Some rhs =>
   let levels := TemplateDirectEnvCheck.direct_ext_levels env.(Ast.Env.universes) Monomorphic_ctx in
   let constraints := TemplateDirectEnvCheck.direct_ext_constraints env.(Ast.Env.universes) Monomorphic_ctx in
   let universes := TemplateConversion.template_environment_universes (snd env.(Ast.Env.universes))
    env.(Ast.Env.retroknowledge) (template_summary_of env.(Ast.Env.declarations)) in
   let rhs := snd (worker_open rhs) in
   p_bind (arithmetic_worker_step_registration_check env.(Ast.Env.declarations) universes
    (TemplateDirectEnvCheck.direct_sortb true levels)
    (TemplateDirectCheck.direct_instanceb levels constraints) ind bound function rhs)
    (fun answer => p_ret (Some (match answer with Some _ => true | None => false end)))
 | _,_,_,_,_ => p_ret None
 end.
Definition code_probe environment expression expected :=
 match ExportJsonEnv.parse_env environment, ExportJsonTerm.parse_term_file expression,
 ExportJsonTerm.parse_term_file expected with
 | Some raw, Some lhs, Some rhs =>
   let '(context,lhs_term) := worker_open lhs in
   let '(right_context,rhs_term) := worker_open rhs in
   let levels := direct_ext_levels raw.(Ast.Env.universes) Monomorphic_ctx in
   let constraints := direct_ext_constraints raw.(Ast.Env.universes) Monomorphic_ctx in
   let universes := template_environment_universes constraints raw.(Ast.Env.retroknowledge)
    (template_summary_of raw.(Ast.Env.declarations)) in
   if arithmetic_context_same context right_context then
   direct_bind (arithmetic_context_validate raw.(Ast.Env.declarations) universes
     (direct_sortb true levels) (direct_instanceb levels constraints) context)
    (fun _ => p_bind (arithmetic_worker_codes_check raw.(Ast.Env.declarations) universes
      (direct_sortb true levels) (direct_instanceb levels constraints) context lhs_term rhs_term)
      (fun answer => p_ret (Some (match answer with Some _ => true | None => false end))))
   else p_ret None
 | _,_,_ => p_ret None end.

From MetaRocq.SafeChecker Require Import TemplateNatWorkerRegistration TemplateNatWorkerEntryRegistration.
Definition registration_probe environment inputs (quotient : bool) :=
 match ExportJsonEnv.parse_env environment,
   map_option_out (map ExportJsonTerm.parse_term_file inputs) with
 | Some raw, Some [Ast.tInd nind [];Ast.tInd bind [];bound;worker;order;predecessor;
     subtract;mapper;comparison;negate;positive;negative;body;map_yes;map_no] =>
 let levels := direct_ext_levels raw.(Ast.Env.universes) Monomorphic_ctx in
 let constraints := direct_ext_constraints raw.(Ast.Env.universes) Monomorphic_ctx in
 let universes := template_environment_universes constraints raw.(Ast.Env.retroknowledge)
   (template_summary_of raw.(Ast.Env.declarations)) in
 p_bind (arithmetic_worker_registration_check raw.(Ast.Env.declarations) universes
   (direct_sortb true levels) (direct_instanceb levels constraints) nind bind
   {| registration_quotient := quotient;registration_bound := bound;registration_worker := worker;
      registration_order := order;registration_predecessor := predecessor;registration_subtract := subtract;
      registration_mapper := mapper;registration_comparison := comparison;registration_negate := negate;
      registration_positive := positive;registration_negative := negative;registration_frame := body;
      registration_map_yes := map_yes;registration_map_no := map_no |})
   (fun result => p_ret (Some (match result with Some _ => true | None => false end)))
 | _,_ => p_ret None
 end.


Definition entry_registration_probe environment inputs (quotient : bool) :=
 match ExportJsonEnv.parse_env environment,
   map_option_out (map ExportJsonTerm.parse_term_file inputs) with
 | Some raw, Some [Ast.tInd nind [];Ast.tInd bind [];bound;worker;order;predecessor;
     subtract;mapper;comparison;negate;positive;negative;body;map_yes;map_no;initial_map;entry_function] =>
 let levels := direct_ext_levels raw.(Ast.Env.universes) Monomorphic_ctx in
 let constraints := direct_ext_constraints raw.(Ast.Env.universes) Monomorphic_ctx in
 let universes := template_environment_universes constraints raw.(Ast.Env.retroknowledge)
   (template_summary_of raw.(Ast.Env.declarations)) in
 p_bind (arithmetic_worker_entry_check raw.(Ast.Env.declarations) universes
   (direct_sortb true levels) (direct_instanceb levels constraints) nind bind
   {| entry_registration := {| registration_quotient := quotient;registration_bound := bound;registration_worker := worker;
      registration_order := order;registration_predecessor := predecessor;registration_subtract := subtract;
      registration_mapper := mapper;registration_comparison := comparison;registration_negate := negate;
      registration_positive := positive;registration_negative := negative;registration_frame := body;
      registration_map_yes := map_yes;registration_map_no := map_no |};
      entry_initial_map := initial_map;entry_function := entry_function |})
   (fun result => p_ret (Some (match result with Some _ => true | None => false end)))
 | _,_ => p_ret None
 end.


Separate Extraction entry_registration_probe initial_bound_probe registration_probe code_probe dependencies_probe bound_map_probe worker_probe frame_probe function_probe step_probe.

"""

MAIN = r'''
let () =
  let read n = Byte_string.read_snapshot Sys.argv.(n) in
  let answer =
    if Sys.argv.(1) = "--entry-registration" then
      WorkerEquationRuntime.entry_registration_probe (read 3)
        (Stdlib.List.init 17 (fun i -> read (i + 4))) (Sys.argv.(2) = "division")
    else if Sys.argv.(1) = "--registration" then
      WorkerEquationRuntime.registration_probe (read 3)
        (Stdlib.List.init 15 (fun i -> read (i + 4))) (Sys.argv.(2) = "division")
    else if Sys.argv.(1) = "--codes" then
      WorkerEquationRuntime.code_probe (read 2) (read 3) (read 4)
    else if Sys.argv.(1) = "--dependencies" then
      WorkerEquationRuntime.dependencies_probe (read 2) (read 3) (read 4) (read 5) (read 6) (read 7) (read 8) (read 9)
    else if Sys.argv.(1) = "--initial-bound" then
      WorkerEquationRuntime.initial_bound_probe (read 2) (read 3) (read 4) (read 5)
    else if Sys.argv.(1) = "--bound-map" then
      WorkerEquationRuntime.bound_map_probe (read 2) (read 3) (read 4) (read 5) (read 6) (read 7)
    else if Array.length Sys.argv >= 8 then
      WorkerEquationRuntime.frame_probe (read 1) (read 2) (read 3) (read 4) (read 5) (read 6) (read 7)
        (Array.length Sys.argv = 9)
    else if Array.length Sys.argv = 7 then
      WorkerEquationRuntime.step_probe (read 1) (read 2) (read 3) (read 4) (read 5)
    else if Array.length Sys.argv = 6 then
      WorkerEquationRuntime.function_probe (read 1) (read 2) (read 3) (read 4) (read 5)
    else WorkerEquationRuntime.worker_probe (read 1) (read 2) (read 3) in
  match answer.Partial.value (Obj.repr ()) with
  | None -> print_endline "PARSE ERROR"; exit 2
  | Some true -> print_endline (if Array.length Sys.argv = 6 || Sys.argv.(1) = "--initial-bound" || Sys.argv.(1) = "--bound-map" || Sys.argv.(1) = "--dependencies" then "TYPED" else "CERTIFIED")
  | Some false -> print_endline "REJECT"; exit 1
'''



def run(command, *, cwd=None):
    result = subprocess.run(command, cwd=cwd, capture_output=True, text=True, timeout=TIMEOUT)
    if result.returncode:
        raise RuntimeError(f"command failed ({result.returncode}): {command}\n{result.stdout}{result.stderr}")
    return result


def build_probe(directory, *, probe_source=PROBE, probe_main=MAIN):
    extracted = directory / "extracted"
    extracted.mkdir()
    source = directory / "WorkerEquationRuntime.v"
    source.write_text(probe_source)
    command = ["rocq", "compile", "-q", "-native-compiler", "no"]
    for line in (ROOT / "safechecker/_RocqProject").read_text().splitlines():
        words = shlex.split(line, comments=True)
        if len(words) == 3 and words[0] == "-R":
            command += ["-R", str((ROOT / "safechecker" / words[1]).resolve()), words[2]]
    command += ["-R", str(ROOT / "pipeline"), "MetaRocq.Pipeline", str(source)]
    run(command, cwd=directory)
    runtime = ["byte_string.ml", "shell.ml", "natlit_glue.ml"]
    extracted_text = "\n".join(p.read_text() for p in extracted.iterdir()
                               if p.suffix in (".ml", ".mli"))
    # Pruned extractions can omit the importer or unused numeric operations.
    # Copy optional realizations only when their extracted module is needed.
    for module, files in [
        ("Declaration_index_cache", ["declaration_index_cache.ml"]),
        ("Environment_preparation_cache", ["environment_preparation_cache.ml"]),
        ("Context_evidence", ["context_evidence.ml"]),
        ("Context_prefix", ["context_prefix.ml"]),
        ("Whnf_evidence", ["context_evidence.ml", "whnf_evidence.ml"]),
        ("Syntax_sharing", ["syntax_sharing.ml"]),
        ("Whnf_memo", ["syntax_sharing.ml", "whnf_memo.ml"]),
        ("Oracle_memo", ["syntax_sharing.ml", "whnf_memo.ml", "oracle_memo.ml"]),
        ("Argument_memo", ["syntax_sharing.ml", "whnf_memo.ml", "argument_memo.ml"]),
        ("Lean_name_key_cache", ["lean_name_key_cache.ml", "lean_name_key_cache.mli"]),
        ("Numeral_candidate_cache", ["numeral_candidate_cache.ml", "numeral_candidate_cache.mli"]),
    ]:
        if module + "." in extracted_text:
            runtime += files
    for name in runtime:
        shutil.copyfile(ROOT / "pipeline" / name, extracted / name)
    # The replay runtimes call the extracted replay policy, which the pipeline
    # build writes next to its other extractions rather than in this probe.
    if any("Ln_replay_policy." in (extracted / name).read_text() for name in runtime):
        for name in ["ln_replay_policy.ml", "ln_replay_policy.mli"]:
            shutil.copyfile(ROOT / "pipeline" / "extracted_recent" / name, extracted / name)
    (extracted / "main.ml").write_text(probe_main)
    sources = sorted(p.name for p in extracted.iterdir() if p.suffix in (".ml", ".mli"))
    order = run(["ocamlfind", "ocamldep", "-sort", *sources], cwd=extracted).stdout.split()
    packages = "rocq-runtime.kernel,unix,zarith"
    run(["ocamlfind", "ocamlopt", "-w", "-a", "-package", packages, "-c", *order], cwd=extracted)
    order = run(["ocamlfind", "ocamldep", "-sort", *sorted(p.name for p in extracted.glob("*.ml"))],
                cwd=extracted).stdout.split()
    executable = directory / "worker-equations.exe"
    run(["ocamlfind", "ocamlopt", "-package", packages, "-linkpkg",
         *(p[:-3] + ".cmx" for p in order if p != "main.ml"), "main.cmx", "-o", str(executable)],
        cwd=extracted)
    return executable


def equations(base, kind, entry=False):
    """Build an open successor equation, preserving all proof binder annotations."""
    names = {r["in"]: r for r in base if "in" in r}
    expressions = {r["ie"]: r for r in base if "ie" in r}
    identifiers = {r["str"]["str"]: i for i, r in names.items() if "str" in r}
    name = lambda *parts: identifiers[json.dumps(parts, separators=(",", ":")) + "@0"]
    declarations = {r["rconst"]["name"]: r["rconst"] for r in base if "rconst" in r}
    bank = [r for r in base if any(k in r for k in ("in", "il", "ie"))]
    next_expression = max(expressions) + 1

    def emit(tag, value):
        nonlocal next_expression
        number = next_expression
        next_expression += 1
        row = {"ie": number, tag: value}
        bank.append(row)
        expressions[number] = row
        return number

    def var(index):
        return emit("bvar", index)

    def app(head, *arguments):
        for argument in arguments:
            head = emit("app", {"fn": head, "arg": argument})
        return head

    def constant(*parts):
        return emit("const", {"name": name(*parts), "us": []})

    nat = name("Nat")
    zero = emit("natLit", {"name": nat, "idx": 0, "value": 0})
    successor = emit("construct", {"name": nat, "idx": 0, "cidx": 1, "us": []})
    nat_type = emit("ind", {"name": nat, "idx": 0, "us": []})

    def rewrite(root, rename, depth=0):
        node = expressions[root]
        if "bvar" in node:
            index = node["bvar"]
            return var(index) if index < depth else rename(index - depth, depth)
        if "app" in node:
            return app(rewrite(node["app"]["fn"], rename, depth),
                       rewrite(node["app"]["arg"], rename, depth))
        for tag in ("lam", "forallE"):
            if tag in node:
                data = dict(node[tag])
                data["type"] = rewrite(data["type"], rename, depth)
                data["body"] = rewrite(data["body"], rename, depth + 1)
                return emit(tag, data)
        return root

    if entry:
        entry_name = name("Nat", "div" if kind == "division" else "modCore")
        domains = []
        current = declarations[entry_name]["type"]
        for _ in range(2):
            data = dict(expressions[current]["forallE"])
            domains.append(data)
            current = data["body"]
        current = declarations[entry_name]["body"]
        for _ in range(2):
            current = expressions[current]["lam"]["body"]
        arguments = []
        while "app" in expressions[current]:
            arguments.append(expressions[current]["app"]["arg"])
            current = expressions[current]["app"]["fn"]
        arguments.reverse()
        assert len(arguments) == 5 and expressions[current]["const"]["name"] == name("dite")
        condition = arguments[1]
        worker = constant("Nat", "div" if kind == "division" else "modCore", "go")
        positive = emit("lam", {"name": 0, "binderInfo": "default", "relevance": "irrelevant",
            "type": condition, "body": app(worker, var(1), var(0), app(successor, var(2)),
                var(2), app(constant("Nat", "lt_succ_self"), var(2)))})
        negative = emit("lam", {"name": 0, "binderInfo": "default", "relevance": "irrelevant",
            "type": app(constant("Not"), condition), "body": zero if kind == "division" else var(2)})
        lhs = app(emit("const", {"name": entry_name, "us": []}), var(1), var(0))
        rhs = app(current, *arguments[:3], positive, negative)
        def close_entry(root):
            for declaration in reversed(domains):
                data = dict(declaration)
                data["body"] = root
                root = emit("lam", data)
            return root
        return bank, close_entry(lhs), close_entry(rhs), close_entry(zero)

    worker = name("Nat", "div" if kind == "division" else "modCore", "go")
    domains = []
    current = declarations[worker]["type"]
    for _ in range(5):
        data = dict(expressions[current]["forallE"])
        domains.append(data)
        current = data["body"]
    domains[-1]["type"] = rewrite(domains[-1]["type"],
        lambda index, depth: app(successor, var(index + depth)) if index == 1 else var(index + depth))
    worker_head = emit("const", {"name": worker, "us": []})
    lhs = app(worker_head, var(4), var(3), app(successor, var(2)), var(1), var(0))
    lemma = name("Nat", "div_rec_fuel_lemma")
    current = declarations[lemma]["type"]
    lemma_domains = []
    for _ in range(6):
        data = expressions[current]["forallE"]
        lemma_domains.append(data)
        current = data["body"]
    condition = rewrite(lemma_domains[4]["type"], lambda index, depth: var([3, 2, 4, 1][index] + depth))
    bound = app(emit("const", {"name": lemma, "us": []}),
                var(2), var(5), var(3), var(4), var(0), var(1))
    recursive = app(worker_head, var(5), var(4), var(3),
                    app(constant("Nat", "sub"), var(2), var(5)), bound)
    yes = emit("lam", {"name": 0, "binderInfo": "default", "relevance": "irrelevant",
                       "type": condition, "body": app(successor, recursive) if kind == "division" else recursive})
    no = emit("lam", {"name": 0, "binderInfo": "default", "relevance": "irrelevant",
                      "type": app(constant("Not"), condition), "body": zero if kind == "division" else var(2)})
    current = declarations[name("Nat", "div")]["body"]
    while "lam" in expressions[current]:
        current = expressions[current]["lam"]["body"]
    while "app" in expressions[current]:
        current = expressions[current]["app"]["fn"]
    choice = expressions[current]["const"]
    assert choice["name"] == name("dite")
    rhs = app(emit("const", choice), nat_type, condition,
              app(constant("Nat", "decLe"), var(4), var(1)), yes, no)

    def close(root):
        for declaration in reversed(domains):
            data = dict(declaration)
            data["body"] = root
            root = emit("lam", data)
        return root

    closed_lhs, closed_rhs, closed_forgery = close(lhs), close(rhs), close(zero)
    return bank, closed_lhs, closed_rhs, closed_forgery


def decision_frame_cases(base, directory):
    """Actual dite/Decidable/Bool-equality frame, with arbitrary proof maps.

    Proof lambdas are irrelevant; the certificate checks typing and Nat data
    equations, without evaluating any SProp proof body.
    """
    names = {r["in"]: r for r in base if "in" in r}
    identifiers = {r["str"]["str"]: i for i, r in names.items() if "str" in r}
    def key(*parts, mask=0):
        return identifiers[json.dumps(parts, separators=(",", ":")) + "@" + str(mask)]
    def var(n): return ("var", n)
    def ind(n, us=()): return ("ind", n, list(us))
    def ctor(n, k, us=()): return ("construct", n, k, list(us))
    def const(n, us=()): return ("const", n, list(us))
    def app(f, *args): return ("app", f, args)
    def lam(n, t, body): return ("lam", n, t, body)
    prop, bit = var("P"), var("b")
    nat, boolean = ind(key("Nat")), ind(key("Bool"))
    true = ctor(key("Bool"), 1)
    def equal(b): return app(ind(key("Eq"), [1]), boolean, b, true)
    def negate(p): return app(const(key("Not")), p)
    def decidable(p): return app(ind(key("Decidable")), p)
    def choose(t, p, decision, yes, no):
        return app(const(key("dite"), [1]), t, p, decision, yes, no)
    decision = choose(decidable(prop), equal(bit), app(const(key("instDecidableEqBool")), bit, true),
        lam("h", equal(bit), app(ctor(key("Decidable"), 1), prop, app(var("mapY"), var("h")))),
        lam("h", negate(equal(bit)), app(ctor(key("Decidable"), 0), prop, app(var("mapN"), var("h")))))
    body = choose(nat, prop, decision, var("yes"), var("no"))
    bank = [r for r in base if any(k in r for k in ("in", "il", "ie"))]
    next_expression = max(r["ie"] for r in bank if "ie" in r) + 1
    def emit(tag, data):
        nonlocal next_expression
        number = next_expression
        next_expression += 1
        bank.append({"ie": number, tag: data})
        return number
    def write_term(t, context=()):
        tag = t[0]
        if tag == "var": return emit("bvar", context[::-1].index(t[1]))
        if tag == "const": return emit(tag, {"name": t[1], "us": t[2]})
        if tag == "ind": return emit(tag, {"name": t[1], "idx": 0, "us": t[2]})
        if tag == "construct": return emit(tag, {"name": t[1], "idx": 0, "cidx": t[2], "us": t[3]})
        if tag == "sprop": return emit("sort", 0)
        if tag == "natLit": return emit(tag, {"name": key("Nat"), "idx": 0, "value": 0})
        if tag == "app":
            head = write_term(t[1], context)
            for argument in t[2]:
                head = emit("app", {"fn": head, "arg": write_term(argument, context)})
            return head
        assert tag == "lam", tag
        data = {"name": 0, "binderInfo": "default", "type": write_term(t[2], context),
                "body": write_term(t[3], context + (t[1],))}
        if t[1] == "h": data["relevance"] = "irrelevant"
        return emit(tag, data)
    def file(label, term, context=()):
        write_term(term, context)
        path = directory / ("frame-" + label + ".ndjson")
        path.write_text("".join(json.dumps(r, separators=(",", ":")) + "\n" for r in bank))
        return path
    prefix = [file("nat", nat), file("bool", boolean),
              file("negate", lam("P", ("sprop",), negate(prop))),
              file("positive", lam("b", boolean, equal(bit))),
              file("negative", lam("b", boolean, negate(equal(bit))))]
    context = ("P", "b", "mapY", "mapN", "yes", "no")
    actual_body = file("body", body, context)
    yield "actual_decision_frame", [*prefix, actual_body], 0
    yield "ill_typed_frame_argument", [*prefix, actual_body, "--bad-argument"], 1
    yield "forged_constant_frame", [*prefix, file("constant", ("natLit",), context)], 1


def worker_signature_cases(base, directory):
    names = {}
    for row in base:
        if "in" not in row or "str" not in row:
            continue
        rendered = row["str"].get("str", "")
        if "@" in rendered:
            try:
                names[tuple(json.loads(rendered.rsplit("@", 1)[0]))] = row["in"]
            except (ValueError, TypeError):
                pass
    bank = [r for r in base if any(k in r for k in ("in", "il", "ie"))]
    next_id = max(r.get("ie", -1) for r in bank) + 1
    def emit(kind, data):
        nonlocal next_id
        number = next_id
        next_id += 1
        bank.append({"ie": number, kind: data})
        return number
    def file(label, root):
        # Keep the selected expression last, including when it is a prior node.
        record = dict(next(r for r in bank if r.get("ie") == root))
        record["ie"] = next_id
        path = directory / ("signature-" + label + ".ndjson")
        path.write_text("".join(json.dumps(r, separators=(",", ":")) + "\n" for r in [*bank, record]))
        return path
    def constant(*name):
        return emit("const", {"name": names[name], "us": []})
    nat = file("nat", emit("ind", {"name": names[("Nat",)], "idx": 0, "us": []}))
    bound = file("bound", constant("Nat", "lt"))
    zero_id = emit("natLit", {"name": names[("Nat",)], "idx": 0, "value": 0})
    zero = file("zero", zero_id)
    # The bound mapper returns a proof, never an arithmetic value. Check its
    # actual dependent type independently, without evaluating that proof.
    le = emit("ind", {"name": names[("Nat", "le")], "idx": 0, "us": []})
    nat_id = emit("ind", {"name": names[("Nat",)], "idx": 0, "us": []})
    left = emit("bvar", 1)
    right = emit("bvar", 0)
    ordered = emit("app", {"fn": emit("app", {"fn": le, "arg": left}), "arg": right})
    ordered = emit("lam", {"name": 0, "binderInfo": "default", "type": nat_id, "body": ordered})
    ordered = emit("lam", {"name": 0, "binderInfo": "default", "type": nat_id, "body": ordered})
    order = file("order", ordered)
    subtract = file("subtract", constant("Nat", "sub"))
    predecessor = file("predecessor", constant("Nat", "pred"))
    identity = file("identity-predecessor", emit("lam", {"name": 0, "binderInfo": "default",
        "type": nat_id, "body": right}))
    projection = file("projection-subtract", emit("lam", {"name": 0, "binderInfo": "default", "type": nat_id,
        "body": emit("lam", {"name": 0, "binderInfo": "default", "type": nat_id, "body": left})}))
    for role, target in (("division", ("Nat", "div", "go")), ("remainder", ("Nat", "modCore", "go"))):
        worker = file(role + "-dependencies", constant(*target))
        mapper = file(role + "-bound-helper", constant("Nat", "div_rec_fuel_lemma"))
        inputs = [nat, bound, worker, order, predecessor, subtract, mapper]
        yield role + "_dependencies", inputs, 0
        # All wrong functions have real types; equations must deny authorization.
        for label, position, replacement in (("identity_predecessor", 4, identity),
            ("projection_subtract", 5, projection),
            ("wrong_mapper", 6, file(role + "-wrong-mapper", constant("Nat", "lt_succ_self"))),
            ("wrong_order_type", 3, file(role + "-wrong-order", constant("Nat", "add")))):
            changed = inputs.copy()
            changed[position] = replacement
            yield role + "_dependencies_" + label, changed, 1
    yield "actual_initial_bound_map", [nat, bound,
        file("initial-bound", constant("Nat", "lt_succ_self"))], 0
    yield "wrong_initial_bound_map_arity", [nat, bound,
        file("bad-initial-bound", constant("Nat", "div_rec_fuel_lemma"))], 1
    yield "wrong_initial_bound_result", [nat, bound,
        file("bad-initial-result", constant("Nat", "add"))], 1
    yield "actual_recursive_bound_map", [nat, bound, order, subtract,
        file("recursive-bound", constant("Nat", "div_rec_fuel_lemma"))], 0
    yield "wrong_recursive_bound_map_arity", [nat, bound, order, subtract,
        file("bad-recursive-bound", constant("Nat", "lt_succ_self"))], 1
    for role, name in (("division", ("Nat", "div", "go")), ("remainder", ("Nat", "modCore", "go"))):
        yield role + "_dependent_signature", [nat, bound, zero, file(role, constant(*name))], 0
    yield "wrong_worker_arity", [nat, bound, zero, file("add", constant("Nat", "add"))], 1
    yield "wrong_bound_predicate", [nat, file("bad-bound", constant("Nat", "add")), zero,
        file("bound-go", constant("Nat", "div", "go"))], 1
    # A constant-zero implementation can have the correct dependent type.
    # This positive typing control is NOT an arithmetic authorization: the
    # independent forged-equation controls below must still reject it.
    worker_decl = next(r["rconst"] for r in base if r.get("rconst", {}).get("name") == names[("Nat", "div", "go")])
    expressions = {r["ie"]: r for r in bank if "ie" in r}
    cursor, domains = worker_decl["type"], []
    while "forallE" in expressions[cursor]:
        domain = dict(expressions[cursor]["forallE"])
        cursor = domain.pop("body")
        domains.append(domain)
    assert len(domains) == 5
    body = zero_id
    for domain in reversed(domains):
        body = emit("lam", {**domain, "body": body})
    yield "typed_zero_worker_still_requires_equations", [nat, bound, zero, file("zero-body", body)], 0


def typed_zero_worker_equation(base):
    bank, lhs, rhs, _ = equations(base, "division", False)
    names = {}
    for row in base:
        if "in" in row and "str" in row and "@" in row["str"].get("str", ""):
            try:
                names[tuple(json.loads(row["str"]["str"].rsplit("@", 1)[0]))] = row["in"]
            except (ValueError, TypeError):
                pass
    worker = names[("Nat", "div", "go")]
    decl = next(r["rconst"] for r in base if r.get("rconst", {}).get("name") == worker)
    expressions = {r["ie"]: r for r in bank if "ie" in r}
    domains, cursor = [], decl["type"]
    while "forallE" in expressions[cursor]:
        item = dict(expressions[cursor]["forallE"])
        cursor = item.pop("body")
        domains.append(item)
    next_id = max(expressions) + 1
    def emit(tag, value):
        nonlocal next_id
        result = next_id
        next_id += 1
        bank.append({"ie": result, tag: value})
        return result
    fake = emit("natLit", {"name": names[("Nat",)], "idx": 0, "value": 0})
    for domain in reversed(domains):
        fake = emit("lam", {**domain, "body": fake})
    copied = {}
    def replace(number):
        if number in copied:
            return copied[number]
        row = expressions[number]
        tag = next(k for k in row if k != "ie")
        data = row[tag]
        if tag == "const" and data["name"] == worker:
            return fake
        if tag == "app":
            data = {"fn": replace(data["fn"]), "arg": replace(data["arg"])}
        elif tag in ("lam", "forallE"):
            data = {**data, "type": replace(data["type"]), "body": replace(data["body"])}
        else:
            assert tag in ("const", "ind", "construct", "natLit", "bvar", "sort"), tag
        result = emit(tag, data)
        copied[number] = result
        return result
    return bank, replace(lhs), replace(rhs)


def worker_frame_equation(base, frame_path, kind, entry=False):
    """Instantiate the independently tested Boolean frame in a real worker step.

    This is capture-avoiding syntax construction, not a certificate. The extracted
    reference checker must independently validate the complete open equation.
    """
    bank, lhs, rhs, _ = equations(base, kind, entry)
    expressions = {r["ie"]: r for r in bank if "ie" in r}
    frame_rows = [json.loads(line) for line in frame_path.read_text().splitlines()]
    frame_expressions = {r["ie"]: r for r in frame_rows if "ie" in r}
    names = {}
    for row in base:
        if "in" in row and "str" in row:
            try:
                names[tuple(json.loads(row["str"]["str"].rsplit("@", 1)[0]))] = row["in"]
            except (ValueError, TypeError, KeyError):
                pass
    def tree(nodes, number):
        row = nodes[number]
        tag = next(k for k in row if k != "ie")
        value = copy.deepcopy(row[tag])
        if tag == "app":
            value = {**value, "fn": tree(nodes, value["fn"]), "arg": tree(nodes, value["arg"])}
        elif tag in ("lam", "forallE"):
            value = {**value, "type": tree(nodes, value["type"]), "body": tree(nodes, value["body"])}
        else:
            assert tag in ("const", "ind", "construct", "natLit", "bvar", "sort"), tag
        return tag, value
    def transform(term, variable, depth=0):
        tag, value = term
        if tag == "bvar":
            return variable(value, depth)
        if tag == "app":
            return tag, {**value, "fn": transform(value["fn"], variable, depth),
                         "arg": transform(value["arg"], variable, depth)}
        if tag in ("lam", "forallE"):
            return tag, {**value, "type": transform(value["type"], variable, depth),
                         "body": transform(value["body"], variable, depth + 1)}
        return term
    def lifted(term, amount):
        return transform(term, lambda i, d: ("bvar", i + amount if i >= d else i))
    def call(name):
        head = ("const", {"name": names[name], "us": []})
        for argument in ((("natLit", {"name": names[("Nat",)], "idx": 0, "value": 1}), ("bvar", 0))
                         if entry else (("bvar", 4), ("bvar", 1))):
            head = "app", {"fn": head, "arg": argument}
        return head
    original = tree(expressions, rhs)
    domains = []
    while original[0] == "lam":
        domains.append({k: v for k, v in original[1].items() if k != "body"})
        original = original[1]["body"]
    parts = []
    while original[0] == "app":
        parts.insert(0, original[1]["arg"])
        original = original[1]["fn"]
    assert len(parts) == 5
    substitutions = [parts[4], parts[3], call(("Nat", "not_le_of_not_ble_eq_true")),
                     call(("Nat", "le_of_ble_eq_true")), call(("Nat", "ble")), parts[1]]
    frame = tree(frame_expressions, max(frame_expressions))
    body = transform(frame, lambda i, d: ("bvar", i) if i < d else
                     lifted(substitutions[i - d], d) if i - d < 6 else ("bvar", i - 6))
    for domain in reversed(domains):
        body = "lam", {**domain, "body": body}
    next_id = max(expressions) + 1
    def emit(term):
        nonlocal next_id
        tag, value = term
        if tag == "app":
            value = {**value, "fn": emit(value["fn"]), "arg": emit(value["arg"])}
        elif tag in ("lam", "forallE"):
            value = {**value, "type": emit(value["type"]), "body": emit(value["body"])}
        number = next_id
        next_id += 1
        bank.append({"ie": number, tag: value})
        return number
    return bank, lhs, emit(body)


def worker_registration_cases(base, directory):
    """Joint real implementation/frame/argument/equation checks, not GMP grants."""
    signatures = {name: paths for name, paths, _ in worker_signature_cases(base, directory)}
    frame = next(iter(decision_frame_cases(base, directory)))[1]
    bank = [r for r in base if any(k in r for k in ("in", "il", "ie"))]
    names = {r["str"]["str"]: r["in"] for r in bank if "in" in r and "str" in r}
    next_id = max(r["ie"] for r in bank if "ie" in r) + 1
    def constant_file(label, *parts):
        nonlocal next_id
        name = names[json.dumps(parts, separators=(",", ":")) + "@0"]
        path = directory / ("registration-" + label + ".ndjson")
        rows = [*bank, {"ie": next_id, "const": {"name": name, "us": []}}]
        next_id += 1
        path.write_text("\n".join(json.dumps(row) for row in rows) + "\n")
        return path
    # Well-typed but false comparison implementation: type checking alone
    # cannot authorize branch selection.
    nat_name = names['["Nat"]@0']; bool_name = names['["Bool"]@0']
    literal_type = next_id; false_value = next_id + 1
    inner = next_id + 2; outer = next_id + 3; next_id += 4
    forged_comparison = directory / "registration-false-comparison.ndjson"
    forged_rows = [*bank,
        {"ie": literal_type, "ind": {"name": nat_name, "idx": 0, "us": []}},
        {"ie": false_value, "construct": {"name": bool_name, "idx": 0, "cidx": 0, "us": []}},
        {"ie": inner, "lam": {"name": 0, "binderInfo": "default", "type": literal_type, "body": false_value}},
        {"ie": outer, "lam": {"name": 0, "binderInfo": "default", "type": literal_type, "body": inner}}]
    forged_comparison.write_text("\n".join(json.dumps(row) for row in forged_rows) + "\n")
    comparison = constant_file("ble", "Nat", "ble")
    map_yes = constant_file("map-yes", "Nat", "le_of_ble_eq_true")
    map_no = constant_file("map-no", "Nat", "not_le_of_not_ble_eq_true")
    for role in ("division", "remainder"):
        deps = signatures[role + "_dependencies"]
        actual = [deps[0], frame[1], *deps[1:], comparison, *frame[2:], map_yes, map_no]
        assert len(actual) == 15
        yield role + "_joint_registration", [role, *actual], 0
        # Each candidate below has been independently checked by earlier controls.
        # Registering it must still fail when its law/type/frame is wrong.
        yield role + "_joint_wrong_role", ["remainder" if role == "division" else "division", *actual], 1
        changes = [("forged_comparison", 8, forged_comparison),
                   ("wrong_mapper", 7, signatures[role + "_dependencies_wrong_mapper"][-1]),
                   ("wrong_comparison", 8, deps[5]),
                   ("wrong_proof_map", 13, deps[5]),
                   ("forged_frame", 12, next(paths[-1] for name, paths, _ in decision_frame_cases(base, directory)
                                             if name == "forged_constant_frame"))]
        if role == "division":
            changes.append(("typed_zero_worker", 3, signatures["typed_zero_worker_still_requires_equations"][-1]))
        for label, index, replacement in changes:
            changed = actual.copy(); changed[index] = replacement
            yield role + "_joint_" + label, [role, *changed], 1


def worker_entry_registration_cases(base, directory):
    bank = [row for row in base if any(k in row for k in ("in", "il", "ie"))]
    names = {row["str"]["str"]: row["in"] for row in bank if "in" in row and "str" in row}
    fresh = max(row.get("ie", -1) for row in bank) + 1
    def constant(label, *parts):
        nonlocal fresh
        key = names[json.dumps(parts, separators=(",", ":")) + "@0"]
        path = directory / ("entry-registration-" + label + ".ndjson")
        path.write_text("\n".join(json.dumps(row) for row in [*bank,
            {"ie": fresh, "const": {"name": key, "us": []}}]) + "\n")
        fresh += 1
        return path
    initial = constant("initial", "Nat", "lt_succ_self")
    bad_initial = constant("bad-initial", "Nat", "div_rec_fuel_lemma")
    nat = names['["Nat"]@0']
    index = fresh; fresh += 4
    forged = directory / "entry-registration-zero-function.ndjson"
    forged.write_text("\n".join(json.dumps(row) for row in [*bank,
        {"ie": index, "ind": {"name": nat, "idx": 0, "us": []}},
        {"ie": index + 1, "natLit": {"name": nat, "idx": 0, "value": 0}},
        {"ie": index + 2, "lam": {"name": 0, "binderInfo": "default", "type": index, "body": index + 1}},
        {"ie": index + 3, "lam": {"name": 0, "binderInfo": "default", "type": index, "body": index + 2}}]) + "\n")
    actuals = {case: paths for case, paths, expected in worker_registration_cases(base, directory) if expected == 0}
    for role, function in (("division", "div"), ("remainder", "modCore")):
        paths = actuals[role + "_joint_registration"]
        entry = constant(role, "Nat", function)
        yield role + "_entry_registration", [*paths, initial, entry], 0
        yield role + "_entry_wrong_initial", [*paths, bad_initial, entry], 1
        yield role + "_entry_typed_forgery", [*paths, initial, forged], 1


def worker_code_cases(base, directory):
    """Actual predicate beta conversion is checked as code, never as a proof."""
    bank = [row for row in base if any(k in row for k in ("in", "il", "ie"))]
    names = {row["in"]: row["str"]["str"] for row in bank if "str" in row}
    def name(*parts):
        return next(i for i, text in names.items() if text == json.dumps(list(parts), separators=(",", ":")) + "@0")
    next_id = max(row["ie"] for row in bank if "ie" in row) + 1
    def emit(tag, value):
        nonlocal next_id
        n = next_id; next_id += 1
        bank.append({"ie": n, tag: value}); return n
    def app(f, *args):
        for arg in args: f = emit("app", {"fn": f, "arg": arg})
        return f
    def var(n): return emit("bvar", n)
    nat = emit("ind", {"name": name("Nat"), "idx": 0, "us": []})
    le = emit("ind", {"name": name("Nat", "le"), "idx": 0, "us": []})
    lt = emit("const", {"name": name("Nat", "lt"), "us": []})
    def lam(body): return emit("lam", {"name": 0, "binderInfo": "default", "type": nat, "body": body})
    direct = app(le, var(1), var(0))
    eta = lam(lam(app(le, var(1), var(0))))
    expanded = app(eta, var(1), var(0))
    different = app(lt, var(1), var(0))
    roots = {"worker_predicate_code_beta": (lam(lam(direct)), lam(lam(expanded)), 0),
             "worker_distinct_predicate_codes": (lam(lam(direct)), lam(lam(different)), 1)}
    for case, (left, right, expected) in roots.items():
        paths = []
        for suffix, root in (("left", left), ("right", right)):
            path = directory / f"{case}-{suffix}.ndjson"
            alias = dict(next(row for row in bank if row.get("ie") == root))
            alias["ie"] = next_id
            path.write_text("".join(json.dumps(row, separators=(",", ":")) + "\n" for row in [*bank, alias]))
            paths.append(path)
        yield case, paths, expected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checker", type=Path)
    parser.add_argument("--validator", type=Path, help="reuse a compatible validator extracted by this script")
    args = parser.parse_args()
    os.environ["OCAMLPATH"] = str(ROOT / "template") + os.pathsep + os.environ.get("OCAMLPATH", "")
    with tempfile.TemporaryDirectory(prefix="verified-worker-equations-") as temporary:
        directory = Path(temporary)
        environment = directory / "environment.ndjson"
        imported = run([str(args.checker.resolve()), "--lean",
                        str(ROOT / "pipeline/fixtures/lean/VerifiedDivisionWorkers.ndjson"), str(environment)])
        assert imported.stdout.strip() == "ACCEPT", imported
        base = [json.loads(line) for line in environment.read_text().splitlines()]
        validator = args.validator.resolve() if args.validator else build_probe(directory)
        for kind, entry in (("division", False), ("remainder", False),
                            ("division", True), ("remainder", True)):
            bank, lhs, rhs, forged = equations(base, kind, entry)
            label = kind + (" entry" if entry else " successor worker")
            for case, expected in (("reflexive", 0), ("successor", 0), ("forged", 1)):
                left_path, right_path = directory / "left.ndjson", directory / "right.ndjson"
                selected = lhs if case == "reflexive" else rhs if case == "successor" else forged
                for path, root in ((left_path, lhs), (right_path, selected)):
                    # The term-file reader takes the largest expression id as root.
                    final = max(r["ie"] for r in bank if "ie" in r) + 1
                    alias = dict(next(r for r in bank if r.get("ie") == root))
                    alias["ie"] = final
                    path.write_text("".join(json.dumps(r, separators=(",", ":")) + "\n" for r in [*bank, alias]))
                started = time.monotonic()
                result = subprocess.run([str(validator), str(environment), str(left_path), str(right_path)],
                                        capture_output=True, text=True, timeout=TIMEOUT)
                assert result.returncode == expected, (kind, case, result.returncode, result.stdout, result.stderr)
                assert result.stdout.strip() == ("CERTIFIED" if expected == 0 else "REJECT"), result.stdout
                print(f"{label} {case}: {result.stdout.strip()} ({time.monotonic() - started:.3f}s)", flush=True)
        for case, paths, expected in worker_registration_cases(base, directory):
            result = subprocess.run([str(validator), "--registration", paths[0], str(environment),
                          *map(str, paths[1:])], capture_output=True, text=True, timeout=TIMEOUT)
            wanted = "CERTIFIED" if expected == 0 else "REJECT"
            if result.returncode != expected or result.stdout.strip() != wanted:
                raise AssertionError((case, result.returncode, result.stdout, result.stderr))
            print(case, result.stdout.strip(), flush=True)
        for case, paths, expected in worker_entry_registration_cases(base, directory):
            role, *inputs = paths
            result = subprocess.run([str(validator), "--entry-registration", role, str(environment),
                *(str(path) for path in inputs)], capture_output=True, text=True, timeout=TIMEOUT)
            assert result.returncode == expected and result.stdout.strip() == ("CERTIFIED" if expected == 0 else "REJECT"), (case, result.returncode, result.stdout, result.stderr)
            print(case, result.stdout.strip(), flush=True)
        for case, paths, expected in worker_code_cases(base, directory):
            started = time.monotonic()
            result = subprocess.run([str(validator), "--codes", str(environment), *(str(p) for p in paths)],
                                    capture_output=True, text=True, timeout=TIMEOUT)
            print(case, result.returncode, result.stdout.strip(), f"{time.monotonic() - started:.3f}s", flush=True)
            assert result.returncode == expected and result.stdout.strip() == ("CERTIFIED" if expected == 0 else "REJECT"), result
        signatures = {name: (paths, expected) for name, paths, expected in worker_signature_cases(base, directory)}
        for case, (paths, expected) in signatures.items():
            result = subprocess.run([str(validator), *(["--dependencies"] if "_dependencies" in case else ["--initial-bound"] if "initial_bound" in case else ["--bound-map"] if "recursive_bound_map" in case else []), str(environment), *(str(p) for p in paths)],
                                    capture_output=True, text=True, timeout=TIMEOUT)
            assert result.returncode == expected, (case, result.returncode, result.stdout, result.stderr)
            assert result.stdout.strip() == ("TYPED" if expected == 0 else "REJECT"), result.stdout
            print(f"{case}: {result.stdout.strip()}", flush=True)
        bank, lhs, rhs = typed_zero_worker_equation(base)
        paths = []
        for label, root in (("zero-worker-left", lhs), ("zero-worker-right", rhs)):
            alias = dict(next(r for r in bank if r.get("ie") == root))
            alias["ie"] = max(r["ie"] for r in bank if "ie" in r) + 1
            path = directory / (label + ".ndjson")
            path.write_text("".join(json.dumps(r, separators=(",", ":")) + "\n" for r in [*bank, alias]))
            paths.append(path)
        rejected = subprocess.run([str(validator), str(environment), *(str(p) for p in paths)],
                                  capture_output=True, text=True, timeout=TIMEOUT)
        assert (rejected.returncode, rejected.stdout.strip()) == (1, "REJECT"), rejected
        print("typed_zero_worker_step_equation: REJECT", flush=True)
        for kind in ("division", "remainder", "typed_zero"):
            if kind == "typed_zero":
                bank, _, rhs = typed_zero_worker_equation(base)
                paths, _ = signatures["typed_zero_worker_still_requires_equations"]
                expected = 1
            else:
                bank, _, rhs, _ = equations(base, kind, False)
                paths, _ = signatures[kind + "_dependent_signature"]
                expected = 0
            alias = dict(next(r for r in bank if r.get("ie") == rhs))
            alias["ie"] = max(r["ie"] for r in bank if "ie" in r) + 1
            rhs_path = directory / (kind + "-registered-step.ndjson")
            rhs_path.write_text("".join(json.dumps(r, separators=(",", ":")) + "\n" for r in [*bank, alias]))
            result = subprocess.run([str(validator), str(environment), str(paths[0]), str(paths[1]),
                str(paths[3]), str(rhs_path), "--step"], capture_output=True, text=True, timeout=TIMEOUT)
            assert (result.returncode, result.stdout.strip()) == (expected, "CERTIFIED" if expected == 0 else "REJECT"), (kind, result)
            print(kind + "_signature_and_step: " + result.stdout.strip(), flush=True)
        for case, paths, expected in decision_frame_cases(base, directory):
            started = time.monotonic()
            result = subprocess.run([str(validator), str(environment), *(str(p) for p in paths)],
                                    capture_output=True, text=True, timeout=TIMEOUT)
            assert result.returncode == expected, (case, result.returncode, result.stdout, result.stderr)
            print(f"{case}: {result.stdout.strip()} ({time.monotonic() - started:.3f}s)", flush=True)
        actual_frame = next(decision_frame_cases(base, directory))[1][-1]
        for kind, entry in (("division", False), ("remainder", False),
                            ("division", True), ("remainder", True)):
            bank, lhs, rhs = worker_frame_equation(base, actual_frame, kind, entry)
            paths = []
            for label, root in (("left", lhs), ("right", rhs)):
                alias = dict(next(r for r in bank if r.get("ie") == root))
                alias["ie"] = max(r["ie"] for r in bank if "ie" in r) + 1
                path = directory / (kind + ("-entry" if entry else "-step") + "-frame-" + label + ".ndjson")
                path.write_text("".join(json.dumps(r, separators=(",", ":")) + "\n" for r in [*bank, alias]))
                paths.append(path)
            result = subprocess.run([str(validator), str(environment), *(str(p) for p in paths)],
                                    capture_output=True, text=True, timeout=TIMEOUT)
            assert (result.returncode, result.stdout.strip()) == (0, "CERTIFIED"), result
            print(kind + ("_entry" if entry else "_step") + "_instantiated_decision_frame: CERTIFIED", flush=True)
        print("all verified worker equation checks passed", flush=True)


if __name__ == "__main__":
    main()
