#!/usr/bin/env python3
"""Check genuine Lean Nat-measure worker equations, without enabling shortcuts.

The fixture is Lean 4.34.1's Init export of Nat.gcd, Nat.land, Nat.lor and
Nat.xor. The gcd entry uses WellFounded.Nat.fix.go with an opaque bound proof.
Its open public recursive equation is not a definitional worker equation.
Run in the project's opam environment; requires the compiled Pipeline Driver
and measure-worker proof modules. Fixture generation: export Init declarations
Nat.gcd Nat.land Nat.lor Nat.xor with the Lean 4.34.1 exporter.
"""
import argparse
import json
from itertools import chain
import os
from pathlib import Path
import subprocess
import tempfile
import time

import test_verified_worker_equations as probe_support
from test_verified_worker_equations import ROOT, TIMEOUT, run


MEASURE_PROBE = r"""
Definition bit_entry_registration_probe environment nat boolean function (is_or is_xor badproof badfunction : bool) :=
 match ExportJsonEnv.parse_env environment, ExportJsonTerm.parse_term_file nat,
 ExportJsonTerm.parse_term_file boolean, ExportJsonTerm.parse_term_file function with
 | Some env, Some (Ast.tInd ind []), Some (Ast.tInd boolean []), Some function =>
   let operation := if is_or then bit_or else if is_xor then bit_xor else bit_and in
   match arithmetic_bit_entry_candidate env.(Ast.Env.declarations) ind boolean operation function with
   | None => p_ret (Some false)
   | Some proposed =>
     let input := {| bit_entry_worker := proposed.(bit_entry_worker);bit_entry_eager := proposed.(bit_entry_eager);
       bit_entry_function := if badfunction then Ast.tLambda arithmetic_raw_binder (Ast.tInd ind [])
        (Ast.tLambda arithmetic_raw_binder (Ast.tInd ind []) (Ast.tRel 1)) else proposed.(bit_entry_function);
       bit_entry_initial_proof := if badproof then Ast.tNat ind (NatLit.of_N 0) else proposed.(bit_entry_initial_proof) |} in
     let levels := TemplateDirectEnvCheck.direct_ext_levels env.(Ast.Env.universes) Monomorphic_ctx in
     let constraints := TemplateDirectEnvCheck.direct_ext_constraints env.(Ast.Env.universes) Monomorphic_ctx in
     let universes := TemplateConversion.template_environment_universes (snd env.(Ast.Env.universes))
      env.(Ast.Env.retroknowledge) (template_quot_names_of env.(Ast.Env.declarations)) in
     p_bind (arithmetic_bit_entry_check env.(Ast.Env.declarations) universes
      (TemplateDirectEnvCheck.direct_sortb true levels) (TemplateDirectCheck.direct_instanceb levels constraints)
      ind boolean input) (fun answer => p_ret (Some (match answer with Some _ => true | None => false end)))
   end
 | _,_,_,_ => p_ret None
 end.


Definition bit_frame_registration_probe environment nat boolean addition frame (is_or is_xor : bool) :=
 match ExportJsonEnv.parse_env environment, ExportJsonTerm.parse_term_file nat,
 ExportJsonTerm.parse_term_file boolean, ExportJsonTerm.parse_term_file addition, ExportJsonTerm.parse_term_file frame with
 | Some env, Some (Ast.tInd ind []), Some (Ast.tInd boolean []), Some addition, Some frame =>
   let levels := TemplateDirectEnvCheck.direct_ext_levels env.(Ast.Env.universes) Monomorphic_ctx in
   let constraints := TemplateDirectEnvCheck.direct_ext_constraints env.(Ast.Env.universes) Monomorphic_ctx in
   let universes := TemplateConversion.template_environment_universes (snd env.(Ast.Env.universes))
    env.(Ast.Env.retroknowledge) (template_quot_names_of env.(Ast.Env.declarations)) in
   let input := {| bit_frame_operation := if is_or then bit_or else if is_xor then bit_xor else bit_and;
     bit_frame_addition := addition;bit_frame_function := frame |} in
   p_bind (arithmetic_bit_frame_check env.(Ast.Env.declarations) universes
    (TemplateDirectEnvCheck.direct_sortb true levels)
    (TemplateDirectCheck.direct_instanceb levels constraints) ind boolean input)
    (fun answer => p_ret (Some (match answer with Some _ => true | None => false end)))
 | _,_,_,_,_ => p_ret None
 end.


Definition gcd_entry_registration_probe environment nat boolean function (badproof badfunction : bool) :=
 match ExportJsonEnv.parse_env environment, ExportJsonTerm.parse_term_file nat,
 ExportJsonTerm.parse_term_file boolean, ExportJsonTerm.parse_term_file function with
 | Some env, Some (Ast.tInd ind []), Some (Ast.tInd boolean []), Some function =>
   let levels := TemplateDirectEnvCheck.direct_ext_levels env.(Ast.Env.universes) Monomorphic_ctx in
   let constraints := TemplateDirectEnvCheck.direct_ext_constraints env.(Ast.Env.universes) Monomorphic_ctx in
   let universes := TemplateConversion.template_environment_universes (snd env.(Ast.Env.universes))
    env.(Ast.Env.retroknowledge) (template_quot_names_of env.(Ast.Env.declarations)) in
   match arithmetic_gcd_entry_candidate env.(Ast.Env.declarations) ind boolean function with
   | None => p_ret (Some false)
   | Some candidate =>
     let input := {| gcd_entry_worker := candidate.(gcd_entry_worker);
       gcd_entry_eager := candidate.(gcd_entry_eager);
       gcd_entry_function := if badfunction then
        Ast.tLambda arithmetic_raw_binder (Ast.tInd ind [])
         (Ast.tLambda arithmetic_raw_binder (Ast.tInd ind []) (Ast.tRel 1))
        else candidate.(gcd_entry_function);
       gcd_entry_initial_proof := if badproof then Ast.tNat ind (NatLit.of_N 0)
        else candidate.(gcd_entry_initial_proof) |} in
     p_bind (arithmetic_gcd_entry_check env.(Ast.Env.declarations) universes
      (TemplateDirectEnvCheck.direct_sortb true levels)
      (TemplateDirectCheck.direct_instanceb levels constraints) ind boolean input)
      (fun answer => p_ret (Some (match answer with Some _ => true | None => false end)))
   end
 | _,_,_,_ => p_ret None
 end.

Definition eager_registration_probe environment nat boolean function equality frame :=
 match ExportJsonEnv.parse_env environment, ExportJsonTerm.parse_term_file nat,
 ExportJsonTerm.parse_term_file boolean, ExportJsonTerm.parse_term_file function,
 ExportJsonTerm.parse_term_file equality, ExportJsonTerm.parse_term_file frame with
 | Some env, Some (Ast.tInd ind []), Some (Ast.tInd boolean []), Some function, Some equality, Some frame =>
   let levels := TemplateDirectEnvCheck.direct_ext_levels env.(Ast.Env.universes) Monomorphic_ctx in
   let constraints := TemplateDirectEnvCheck.direct_ext_constraints env.(Ast.Env.universes) Monomorphic_ctx in
   let universes := TemplateConversion.template_environment_universes (snd env.(Ast.Env.universes))
    env.(Ast.Env.retroknowledge) (template_quot_names_of env.(Ast.Env.declarations)) in
   let input := {| eager_function := function;eager_equality := equality;eager_frame := frame |} in
   p_bind (arithmetic_eager_check env.(Ast.Env.declarations) universes
    (TemplateDirectEnvCheck.direct_sortb true levels)
    (TemplateDirectCheck.direct_instanceb levels constraints) ind boolean input)
    (fun answer => p_ret (Some (match answer with Some _ => true | None => false end)))
 | _,_,_,_,_,_ => p_ret None
 end.

Definition gcd_worker_registration_probe environment nat boolean bound function core remainder proof quotient :=
 match ExportJsonEnv.parse_env environment, ExportJsonTerm.parse_term_file nat,
 ExportJsonTerm.parse_term_file boolean, ExportJsonTerm.parse_term_file bound,
 ExportJsonTerm.parse_term_file function, ExportJsonTerm.parse_term_file core,
 ExportJsonTerm.parse_term_file remainder, ExportJsonTerm.parse_term_file proof with
 | Some env, Some (Ast.tInd ind []), Some (Ast.tInd boolean []), Some bound,
   Some function, Some core, Some remainder, Some proof =>
   let levels := TemplateDirectEnvCheck.direct_ext_levels env.(Ast.Env.universes) Monomorphic_ctx in
   let constraints := TemplateDirectEnvCheck.direct_ext_constraints env.(Ast.Env.universes) Monomorphic_ctx in
   let universes := TemplateConversion.template_environment_universes (snd env.(Ast.Env.universes))
    env.(Ast.Env.retroknowledge) (template_quot_names_of env.(Ast.Env.declarations)) in
   let input := {| gcd_bound := bound; gcd_function := function;
    gcd_remainder_core := arithmetic_worker_entry_candidate ind boolean core quotient;
    gcd_remainder := remainder; gcd_recursive_proof := proof |} in
   p_bind (arithmetic_gcd_worker_check env.(Ast.Env.declarations) universes
    (TemplateDirectEnvCheck.direct_sortb true levels)
    (TemplateDirectCheck.direct_instanceb levels constraints) ind boolean input)
    (fun answer => p_ret (Some (match answer with Some _ => true | None => false end)))
 | _,_,_,_,_,_,_,_ => p_ret None
 end.

Definition measure_function_probe environment nat bound function :=
 match ExportJsonEnv.parse_env environment, ExportJsonTerm.parse_term_file nat,
 ExportJsonTerm.parse_term_file bound, ExportJsonTerm.parse_term_file function with
 | Some env, Some (Ast.tInd ind []), Some bound, Some function =>
   let levels := TemplateDirectEnvCheck.direct_ext_levels env.(Ast.Env.universes) Monomorphic_ctx in
   let constraints := TemplateDirectEnvCheck.direct_ext_constraints env.(Ast.Env.universes) Monomorphic_ctx in
   let universes := TemplateConversion.template_environment_universes (snd env.(Ast.Env.universes))
    env.(Ast.Env.retroknowledge) (template_quot_names_of env.(Ast.Env.declarations)) in
   p_bind (arithmetic_measure_signature_check env.(Ast.Env.declarations) universes
    (TemplateDirectEnvCheck.direct_sortb true levels)
    (TemplateDirectCheck.direct_instanceb levels constraints) ind bound function)
    (fun answer => p_ret (Some (match answer with Some _ => true | None => false end)))
 | _,_,_,_ => p_ret None
 end.
Definition measure_step_probe environment nat bound function rhs positive :=
 match ExportJsonEnv.parse_env environment, ExportJsonTerm.parse_term_file nat,
 ExportJsonTerm.parse_term_file bound, ExportJsonTerm.parse_term_file function,
 ExportJsonTerm.parse_term_file rhs with
 | Some env, Some (Ast.tInd ind []), Some bound, Some function, Some rhs =>
   let levels := TemplateDirectEnvCheck.direct_ext_levels env.(Ast.Env.universes) Monomorphic_ctx in
   let constraints := TemplateDirectEnvCheck.direct_ext_constraints env.(Ast.Env.universes) Monomorphic_ctx in
   let universes := TemplateConversion.template_environment_universes (snd env.(Ast.Env.universes))
    env.(Ast.Env.retroknowledge) (template_quot_names_of env.(Ast.Env.declarations)) in
   p_bind (arithmetic_measure_step_check env.(Ast.Env.declarations) universes
    (TemplateDirectEnvCheck.direct_sortb true levels)
    (TemplateDirectCheck.direct_instanceb levels constraints) ind bound function positive rhs)
    (fun answer => p_ret (Some (match answer with Some _ => true | None => false end)))
 | _,_,_,_,_ => p_ret None
 end.
"""


def build_measure_probe(directory):
    source = probe_support.PROBE.replace(
        'From Stdlib Require Import Extraction.',
        'From Stdlib Require Import Extraction.\n'
        'From MetaRocq.SafeChecker Require Import TemplateNatMeasureWorkerSignature TemplateNatMeasureWorkerStep TemplateNatGcdWorkerRegistration TemplateNatWorkerCandidates TemplateNatEagerValidation TemplateNatGcdEntryRegistration TemplateNatGcdCandidates TemplateNatArithmeticValidation TemplateNatBitFrameValidation TemplateNatBitEntryRegistration TemplateNatBitCandidates.\nFrom MetaRocq.Common Require Import NatArithmeticBits.')
    source = source.replace(
        'Separate Extraction entry_registration_probe',
        MEASURE_PROBE + '\nSeparate Extraction bit_entry_registration_probe bit_frame_registration_probe gcd_entry_registration_probe eager_registration_probe gcd_worker_registration_probe measure_function_probe measure_step_probe entry_registration_probe')
    main = probe_support.MAIN.replace(
        'if Sys.argv.(1) = "--entry-registration" then',
        'if Sys.argv.(1) = "--bit-entry-registration" then\n'
        '      WorkerEquationRuntime.bit_entry_registration_probe (read 2) (read 3) (read 4) (read 5) (Sys.argv.(6) = "lor") (Sys.argv.(6) = "xor") (Sys.argv.(7) = "1") (Sys.argv.(7) = "2")\n'
        '    else if Sys.argv.(1) = "--bit-frame-registration" then\n'
        '      WorkerEquationRuntime.bit_frame_registration_probe (read 2) (read 3) (read 4) (read 5) (read 6) (Sys.argv.(7) = "lor") (Sys.argv.(7) = "xor")\n'
        '    else if Sys.argv.(1) = "--gcd-entry-registration" then\n'
        '      WorkerEquationRuntime.gcd_entry_registration_probe (read 2) (read 3) (read 4) (read 5) (Sys.argv.(6) = "1") (Sys.argv.(6) = "2")\n'
        '    else if Sys.argv.(1) = "--eager-registration" then\n'
        '      WorkerEquationRuntime.eager_registration_probe (read 2) (read 3) (read 4) (read 5) (read 6) (read 7)\n'
        '    else if Sys.argv.(1) = "--gcd-worker-registration" || Sys.argv.(1) = "--gcd-quotient-core" then\n'
        '      WorkerEquationRuntime.gcd_worker_registration_probe (read 2) (read 3) (read 4) (read 5) (read 6) (read 7) (read 8) (read 9) (Sys.argv.(1) = "--gcd-quotient-core")\n'
        '    else if Sys.argv.(1) = "--measure-signature" then\n'
        '      WorkerEquationRuntime.measure_function_probe (read 2) (read 3) (read 4) (read 5)\n'
        '    else if Sys.argv.(1) = "--measure-step" then\n'
        '      WorkerEquationRuntime.measure_step_probe (read 2) (read 3) (read 4) (read 5) (read 6) (Sys.argv.(7) = "successor")\n'
        '    else if Sys.argv.(1) = "--entry-registration" then')
    return probe_support.build_probe(directory, probe_source=source, probe_main=main)


class Wire:
    def __init__(self, rows):
        self.names = {r["str"]["str"]: r["in"] for r in rows if "in" in r and "str" in r}
        self.expressions = {r["ie"]: r for r in rows if "ie" in r}
        self.declarations = {r["rconst"]["name"]: r["rconst"] for r in rows if "rconst" in r}
        self.bank = [r for r in rows if any(k in r for k in ("in", "il", "ie"))]
        self.next_id = max(self.expressions) + 1
        self.nat = self.emit("ind", {"name": self.key("Nat"), "idx": 0, "us": []})
        self.zero = self.emit("natLit", {"name": self.key("Nat"), "idx": 0, "value": 0})
        self.succ = self.emit("construct", {"name": self.key("Nat"), "idx": 0, "cidx": 1, "us": []})

    def key(self, *parts):
        return self.names[json.dumps(parts, separators=(",", ":")) + "@0"]

    def emit(self, tag, value):
        identifier = self.next_id
        self.next_id += 1
        row = {"ie": identifier, tag: value}
        self.bank.append(row)
        self.expressions[identifier] = row
        return identifier

    def const(self, *parts, universes=()):
        return self.emit("const", {"name": self.key(*parts), "us": list(universes)})

    def var(self, index):
        return self.emit("bvar", index)

    def app(self, function, *arguments):
        for argument in arguments:
            function = self.emit("app", {"fn": function, "arg": argument})
        return function

    def lam(self, domain, body, proof=False):
        return self.emit("lam", {"name": 0, "binderInfo": "default", "type": domain,
                                 "body": body, "relevance": "irrelevant" if proof else "relevant"})

    def lt(self, left, right):
        return self.app(self.const("Nat", "lt"), left, right)

    def next(self, term):
        return self.app(self.succ, term)

    def decompose(self, expression):
        arguments = []
        while "app" in self.expressions[expression]:
            application = self.expressions[expression]["app"]
            arguments.append(application["arg"])
            expression = application["fn"]
        return expression, list(reversed(arguments))

    def pair(self, left, right):
        constructor = self.emit("construct", {"name": self.key("PSigma"), "idx": 0,
                                               "cidx": 0, "us": [1, 1]})
        return self.app(constructor, self.nat, self.lam(self.nat, self.nat), left, right)

    def write(self, path, expression):
        # The term reader selects the largest expression id as its root.
        alias = dict(self.expressions[expression], ie=self.next_id)
        self.next_id += 1
        path.write_text("".join(json.dumps(row, separators=(",", ":")) + "\n"
                                for row in [*self.bank, alias]))


def measure_worker(w, body, argument=None):
    if argument is not None:
        abstraction = w.expressions[body]["lam"]
        body = abstraction["body"]
    root, parameters = w.decompose(body)
    if argument is not None:
        parameters = [w.app(w.lam(abstraction["type"], p), argument) for p in parameters]
    assert len(parameters) == 4, "expected actual Nat-measure fixpoint specialization"
    assert w.expressions[root]["const"]["name"] == w.key("WellFounded", "Nat", "fix")
    go = w.const("WellFounded", "Nat", "fix", "go",
                 universes=w.expressions[root]["const"]["us"])
    body = w.app(go, *parameters, w.var(3), w.pair(w.var(2), w.var(1)), w.var(0))
    worker = w.lam(w.nat, w.lam(w.nat, w.lam(w.nat,
               w.lam(w.lt(w.var(1), w.var(2)), body, proof=True))))

    return parameters, worker


def gcd_equations(wire):
    w = wire
    parameters, worker = measure_worker(w, w.declarations[w.key("Nat", "gcd", "_unary")]["body"])
    def call(fuel, first, second, proof):
        return w.app(worker, fuel, first, second, proof)

    def two(term):
        return w.lam(w.nat, w.lam(w.nat, term))

    zero_bound = w.lt(w.zero, w.next(w.var(1)))

    def zero_context(term, irrelevant=True):
        return w.lam(w.nat, w.lam(w.nat, w.lam(zero_bound, term, proof=irrelevant)))

    zero_lhs = call(w.next(w.var(2)), w.zero, w.var(1), w.var(0))
    yield "gcd_worker_zero", zero_context(zero_lhs), zero_context(w.var(1)), True
    yield "gcd_worker_zero_forged", zero_context(zero_lhs), zero_context(w.zero), False
    yield "gcd_proof_binder_relevance", zero_context(zero_lhs, False), zero_context(w.var(1), False), False

    step_bound = w.lt(w.next(w.var(1)), w.next(w.var(2)))

    def step_context(term):
        return w.lam(w.nat, w.lam(w.nat, w.lam(w.nat, w.lam(step_bound, term, proof=True))))

    fuel, first, second, proof = w.var(3), w.next(w.var(2)), w.var(1), w.var(0)
    modulo = w.app(w.const("Nat", "mod"), second, first)
    positive = w.app(w.const("Nat", "zero_lt_succ"), w.var(2))
    mod_bound = w.app(w.const("Nat", "mod_lt"), second, first, positive)
    fuel_bound = w.app(w.const("Nat", "le_of_lt_add_one"), first, fuel, proof)
    mapped = w.app(w.const("Nat", "lt_of_lt_of_le"), modulo, first, fuel, mod_bound, fuel_bound)
    step_lhs = step_context(call(w.next(fuel), first, second, proof))
    yield "gcd_worker_successor", step_lhs, step_context(call(fuel, modulo, first, mapped)), True
    yield "gcd_worker_forged_state", step_lhs, step_context(call(fuel, modulo, second, mapped)), False
    yield "gcd_worker_forged_bound", step_lhs, step_context(call(fuel, modulo, first, proof)), False

    a, b = w.var(1), w.var(0)
    initial = w.const("WellFounded", "Nat", "fix", "_proof_2", universes=[1])
    initial = w.app(initial, parameters[0], parameters[2], w.pair(a, b))
    eager = w.app(w.const("WellFounded", "Nat", "eager"), w.next(a))
    entry = two(w.app(w.const("Nat", "gcd"), a, b))
    yield "gcd_public_entry", entry, two(call(eager, a, b, initial)), True
    yield "gcd_public_entry_forged_state", entry, two(call(eager, a, w.next(b), initial)), False
    yield "gcd_public_zero", two(w.app(w.const("Nat", "gcd"), w.zero, b)), two(b), True
    successor = w.next(a)
    recursive = w.app(w.const("Nat", "gcd"), w.app(w.const("Nat", "mod"), b, successor), successor)
    yield "gcd_public_recursion_requires_bound_independence", two(w.app(w.const("Nat", "gcd"), successor, b)), two(recursive), False


def bitwise_equations(w):
    for operation in ("land", "lor", "xor"):
        _, public_arguments = w.decompose(w.declarations[w.key("Nat", operation)]["body"])
        assert len(public_arguments) == 1
        parameters, worker = measure_worker(w, w.declarations[w.key("Nat", "bitwise", "_unary")]["body"], public_arguments[0])

        def call(fuel, first, second, proof):
            return w.app(worker, fuel, first, second, proof)

        def zero_context(term):
            bound = w.lt(w.zero, w.next(w.var(1)))
            return w.lam(w.nat, w.lam(w.nat, w.lam(bound, term, proof=True)))

        left = zero_context(call(w.next(w.var(2)), w.zero, w.var(1), w.var(0)))
        expected = w.zero if operation == "land" else w.var(1)
        yield operation + "_worker_zero_left", left, zero_context(expected), True
        yield operation + "_worker_zero_left_forged", left, zero_context(w.next(expected)), False

        def positive_context(term):
            bound = w.lt(w.next(w.var(0)), w.next(w.var(1)))
            return w.lam(w.nat, w.lam(w.nat, w.lam(bound, term, proof=True)))

        first = w.next(w.var(1))
        left = positive_context(call(w.next(w.var(2)), first, w.zero, w.var(0)))
        expected = w.zero if operation == "land" else first
        yield operation + "_worker_zero_right", left, positive_context(expected), True
        yield operation + "_worker_zero_right_forged", left, positive_context(w.next(expected)), False

        a, b = w.var(1), w.var(0)
        initial = w.const("WellFounded", "Nat", "fix", "_proof_2", universes=[1])
        initial = w.app(initial, parameters[0], parameters[2], w.pair(a, b))
        eager = w.app(w.const("WellFounded", "Nat", "eager"), w.next(a))

        def two(term):
            return w.lam(w.nat, w.lam(w.nat, term))

        public = two(w.app(w.const("Nat", operation), a, b))
        yield operation + "_public_entry", public, two(call(eager, a, b, initial)), True
        yield operation + "_public_entry_forged", public, two(call(eager, a, w.next(b), initial)), False


def eager_registration_cases(w):
    boolean = w.emit("ind", {"name": w.key("Bool"), "idx": 0, "us": []})
    _, _, rhs, _ = next(eager_equations(w))
    body = w.expressions[rhs]["lam"]["body"]
    frame_head, _ = w.decompose(body)
    eager = w.const("WellFounded", "Nat", "eager")
    beq = w.const("Nat", "beq")
    yield "eager_registration", eager, beq, frame_head, True
    yield "eager_eta_registration", w.lam(w.nat, w.app(eager, w.var(0))), beq, frame_head, True
    yield "eager_wrong_function", w.lam(w.nat, w.next(w.var(0))), beq, frame_head, False
    true = w.emit("construct", {"name": w.key("Bool"), "idx": 0, "cidx": 1, "us": []})
    yield "eager_wrong_equality", eager, w.lam(w.nat, w.lam(w.nat, true)), frame_head, False
    yield "eager_inequality_condition", eager, w.const("Nat", "ble"), frame_head, False
    yield "eager_wrong_frame_result", eager, beq, w.lam(w.nat, w.lam(boolean, w.next(w.var(1)))), False
    yield "eager_wrong_frame_domain", eager, beq, w.lam(w.nat, w.lam(w.nat, w.var(1))), False


def eager_equations(w):
    boolean = w.emit("ind", {"name": w.key("Bool"), "idx": 0, "us": []})
    true = w.emit("construct", {"name": w.key("Bool"), "idx": 0, "cidx": 1, "us": []})
    false = w.emit("construct", {"name": w.key("Bool"), "idx": 0, "cidx": 0, "us": []})
    equality = w.emit("ind", {"name": w.key("Eq"), "idx": 0, "us": [1]})
    condition = w.app(equality, boolean, w.var(0), true)
    decision = w.app(w.const("instDecidableEqBool"), w.var(0), true)
    body = w.app(w.const("ite", universes=[1]), w.nat, condition, decision, w.var(1), w.var(1))
    frame = w.lam(w.nat, w.lam(boolean, body))
    n = w.var(0)
    beq = w.app(w.const("Nat", "beq"), n, n)
    wrapped = lambda term: w.lam(w.nat, term)
    yield "eager_actual_frame", wrapped(w.app(w.const("WellFounded", "Nat", "eager"), n)), wrapped(w.app(frame, n, beq)), True
    yield "eager_frame_true", wrapped(w.app(frame, n, true)), wrapped(n), True
    yield "eager_frame_false", wrapped(w.app(frame, n, false)), wrapped(n), True
    yield "eager_frame_wrong_result", wrapped(w.app(frame, n, true)), wrapped(w.next(n)), False


def signature_cases(w):
    parameters, actual = measure_worker(w, w.declarations[w.key("Nat", "gcd", "_unary")]["body"])
    bound = w.const("Nat", "lt")
    yield "gcd_dependent_signature", bound, actual, True

    def constant(body, irrelevant=True):
        return w.lam(w.nat, w.lam(w.nat, w.lam(w.nat,
            w.lam(w.lt(w.var(1), w.var(2)), body, proof=irrelevant))))

    yield "constant_zero_requires_separate_equation_checks", bound, constant(w.zero), True
    yield "dependent_signature_bad_bound", w.const("Nat", "add"), actual, False
    yield "dependent_signature_bad_relevance", bound, constant(w.zero, False), False
    false = w.emit("construct", {"name": w.key("Bool"), "idx": 0, "cidx": 0, "us": []})
    yield "dependent_signature_bad_result_type", bound, constant(false), False
    for operation in ("land", "lor", "xor"):
        _, arguments = w.decompose(w.declarations[w.key("Nat", operation)]["body"])
        _, worker = measure_worker(w, w.declarations[w.key("Nat", "bitwise", "_unary")]["body"], arguments[0])
        yield operation + "_dependent_signature", bound, worker, True


def step_cases(w):
    _, worker = measure_worker(w, w.declarations[w.key("Nat", "gcd", "_unary")]["body"])
    selected = {"gcd_worker_zero": False, "gcd_worker_successor": True, "gcd_worker_forged_state": True,
                "gcd_worker_forged_bound": True}
    for name, _, right, expected in gcd_equations(w):
        if name not in selected:
            continue
        while "lam" in w.expressions[right]:
            right = w.expressions[right]["lam"]["body"]
        yield name + "_dependent_step", worker, right, selected[name], expected


def registration_cases(w):
    _, actual = measure_worker(w, w.declarations[w.key("Nat", "gcd", "_unary")]["body"])
    worker_rhs = next(rhs for name, _, rhs, _ in gcd_equations(w) if name == "gcd_worker_successor")
    while "lam" in w.expressions[worker_rhs]:
        worker_rhs = w.expressions[worker_rhs]["lam"]["body"]
    _, arguments = w.decompose(worker_rhs)
    mapper = arguments[-1]
    core, remainder = w.const("Nat", "modCore"), w.const("Nat", "mod")
    yield "gcd_actual_complete_worker_registration", actual, core, remainder, mapper, False, True
    yield "gcd_registration_bad_mapper", actual, core, remainder, w.var(1), False, False
    yield "gcd_registration_bad_remainder", actual, core, w.const("Nat", "add"), mapper, False, False
    yield "gcd_registration_bad_core", actual, w.const("Nat", "div"), remainder, mapper, False, False
    yield "gcd_registration_quotient_role", actual, w.const("Nat", "div"), remainder, mapper, True, False
    zero = w.lam(w.nat, w.lam(w.nat, w.lam(w.nat,
        w.lam(w.lt(w.var(1), w.var(2)), w.zero, proof=True))))
    yield "gcd_registration_typed_zero_worker", zero, core, remainder, mapper, False, False



def bit_frame_cases(w):
    boolean = w.emit("ind", {"name": w.key("Bool"), "idx": 0, "us": []})
    true = w.emit("construct", {"name": w.key("Bool"), "idx": 0, "cidx": 1, "us": []})
    equality = w.emit("ind", {"name": w.key("Eq"), "idx": 0, "us": [1]})
    addition = w.const("Nat", "add")
    projection = w.lam(w.nat, w.lam(w.nat, w.var(1)))
    for operation in ("land", "lor", "xor"):
        _, public_arguments = w.decompose(w.declarations[w.key("Nat", operation)]["body"])
        bit = w.app(public_arguments[0], w.var(1), w.var(0))
        condition = w.app(equality, boolean, bit, true)
        decision = w.app(w.const("instDecidableEqBool"), bit, true)
        doubled = w.app(addition, w.var(2), w.var(2))
        body = w.app(w.const("ite", universes=[1]), w.nat, condition, decision, w.next(doubled), doubled)
        frame = w.lam(w.nat, w.lam(boolean, w.lam(boolean, body)))
        yield operation + "_bit_frame", operation, addition, frame, True
        # Each result depends on the Nat argument; finite checks must be open equations.
        wrong = w.lam(w.nat, w.lam(boolean, w.lam(boolean, w.zero)))
        yield operation + "_bit_frame_constant_zero", operation, addition, wrong, False
        yield operation + "_bit_frame_wrong_addition", operation, projection, frame, False
        wrong_domain = w.lam(w.nat, w.lam(w.nat, w.lam(boolean, body)))
        yield operation + "_bit_frame_wrong_domain", operation, addition, wrong_domain, False
        other = "lor" if operation == "land" else "land"
        yield operation + "_bit_frame_wrong_operation", other, addition, frame, False


def check_bit_entries(w, validator, environment, directory):
    boolean = w.emit("ind", {"name": w.key("Bool"), "idx": 0, "us": []})
    nat_path, bool_path = directory / "bit-entry-nat.ndjson", directory / "bit-entry-bool.ndjson"
    w.write(nat_path, w.nat)
    w.write(bool_path, boolean)
    for operation in ("land", "lor", "xor"):
        for suffix, function, mode, expected in (
            ("actual", w.const("Nat", operation), "0", True),
            ("bad_initial", w.const("Nat", operation), "1", False),
            ("bad_function", w.const("Nat", operation), "2", False),
            ("unrelated_function", w.const("Nat", "add"), "0", False),
        ):
            path = directory / (operation + "-" + suffix + ".ndjson")
            w.write(path, function)
            observed = subprocess.run([str(validator), "--bit-entry-registration", str(environment), str(nat_path), str(bool_path), str(path), operation, mode], capture_output=True, text=True, timeout=TIMEOUT)
            want = "CERTIFIED" if expected else "REJECT"
            print(operation + "_entry_" + suffix + ": " + observed.stdout.strip(), flush=True)
            assert (observed.returncode, observed.stdout.strip()) == (0 if expected else 1, want), observed.stderr


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checker", type=Path)
    parser.add_argument("--validator", type=Path, help="reuse the worker-equation validator")
    parser.add_argument("--only-bit-frames", action="store_true")
    parser.add_argument("--only-bit-entries", action="store_true")
    args = parser.parse_args()
    os.environ["OCAMLPATH"] = str(ROOT / "template") + os.pathsep + os.environ.get("OCAMLPATH", "")
    with tempfile.TemporaryDirectory(prefix="verified-measure-workers-") as temporary:
        directory = Path(temporary)
        environment = directory / "environment.ndjson"
        imported = run([str(args.checker.resolve()), "--lean",
                        str(ROOT / "pipeline/fixtures/lean/VerifiedMeasureWorkers.ndjson"), str(environment)])
        assert imported.stdout.strip() == "ACCEPT", imported
        wire = Wire([json.loads(line) for line in environment.read_text().splitlines()])
        validator = args.validator.resolve() if args.validator else build_measure_probe(directory)
        if args.only_bit_entries:
            check_bit_entries(wire, validator, environment, directory)
            print("all verified bit entry checks passed", flush=True)
            return
        if not args.only_bit_frames:
            for name, left, right, expected in chain(gcd_equations(wire), bitwise_equations(wire), eager_equations(wire)):
                lhs, rhs = directory / "left.ndjson", directory / "right.ndjson"
                wire.write(lhs, left)
                wire.write(rhs, right)
                started = time.monotonic()
                result = subprocess.run([str(validator), str(environment), str(lhs), str(rhs)],
                                        capture_output=True, text=True, timeout=TIMEOUT)
                verdict = "CERTIFIED" if expected else "REJECT"
                assert (result.returncode, result.stdout.strip()) == (0 if expected else 1, verdict), (name, result)
                print(f"{name}: {verdict} ({time.monotonic() - started:.3f}s)", flush=True)
            for name, bound, worker, expected in signature_cases(wire):
                paths = [directory / part for part in ("nat", "bound", "worker")]
                for path, term in zip(paths, (wire.nat, bound, worker)):
                    wire.write(path, term)
                result = subprocess.run([str(validator), "--measure-signature", str(environment), *map(str, paths)],
                                        capture_output=True, text=True, timeout=TIMEOUT)
                verdict = "TYPED" if expected else "REJECT"
                assert (result.returncode, result.stdout.strip()) == (0 if expected else 1, verdict), (name, result)
                print(f"{name}: {verdict}", flush=True)
            for name, worker, rhs, positive, expected in step_cases(wire):
                paths = [directory / part for part in ("nat", "bound", "worker", "rhs")]
                for path, term in zip(paths, (wire.nat, wire.const("Nat", "lt"), worker, rhs)):
                    wire.write(path, term)
                result = subprocess.run([str(validator), "--measure-step", str(environment), *map(str, paths),
                                         "successor" if positive else "zero"], capture_output=True, text=True, timeout=TIMEOUT)
                verdict = "CERTIFIED" if expected else "REJECT"
                assert (result.returncode, result.stdout.strip()) == (0 if expected else 1, verdict), (name, result)
                print(f"{name}: {verdict}", flush=True)
            for name, worker, core, remainder, mapper, quotient, expected in registration_cases(wire):
                boolean = wire.emit("ind", {"name": wire.key("Bool"), "idx": 0, "us": []})
                paths = [directory / part for part in ("nat", "boolean", "bound", "worker", "core", "remainder", "mapper")]
                for path, term in zip(paths, (wire.nat, boolean, wire.const("Nat", "lt"), worker, core, remainder, mapper)):
                    wire.write(path, term)
                mode = "--gcd-quotient-core" if quotient else "--gcd-worker-registration"
                result = subprocess.run([str(validator), mode, str(environment), *map(str, paths)],
                                        capture_output=True, text=True, timeout=TIMEOUT)
                verdict = "CERTIFIED" if expected else "REJECT"
                assert (result.returncode, result.stdout.strip()) == (0 if expected else 1, verdict), (name, result)
                print(f"{name}: {verdict}", flush=True)
            for name, function, equality, frame, expected in eager_registration_cases(wire):
                boolean = wire.emit("ind", {"name": wire.key("Bool"), "idx": 0, "us": []})
                paths = [directory / part for part in ("nat", "boolean", "function", "equality", "frame")]
                for path, term in zip(paths, (wire.nat, boolean, function, equality, frame)):
                    wire.write(path, term)
                result = subprocess.run([str(validator), "--eager-registration", str(environment), *map(str, paths)],
                                        capture_output=True, text=True, timeout=TIMEOUT)
                verdict = "CERTIFIED" if expected else "REJECT"
                assert (result.returncode, result.stdout.strip()) == (0 if expected else 1, verdict), (name, result)
                print(f"{name}: {verdict}", flush=True)
            for name, function, mode, expected in [
                    ("gcd_public_registration", wire.const("Nat", "gcd"), 0, True),
                    ("gcd_public_bad_initial_proof", wire.const("Nat", "gcd"), 1, False),
                    ("gcd_public_bad_function", wire.const("Nat", "gcd"), 2, False),
                    ("gcd_public_unrelated_candidate", wire.const("Nat", "mod"), 0, False)]:
                boolean = wire.emit("ind", {"name": wire.key("Bool"), "idx": 0, "us": []})
                paths = [directory / part for part in ("nat", "boolean", "function")]
                for path, term in zip(paths, (wire.nat, boolean, function)):
                    wire.write(path, term)
                result = subprocess.run([str(validator), "--gcd-entry-registration", str(environment),
                                         *map(str, paths), str(mode)], capture_output=True, text=True, timeout=TIMEOUT)
                verdict = "CERTIFIED" if expected else "REJECT"
                assert (result.returncode, result.stdout.strip()) == (0 if expected else 1, verdict), (name, result)
                print(f"{name}: {verdict}", flush=True)
        for name, operation, addition, frame, expected in bit_frame_cases(wire):
            boolean = wire.emit("ind", {"name": wire.key("Bool"), "idx": 0, "us": []})
            paths = [directory / part for part in ("nat", "boolean", "addition", "frame")]
            for path, term in zip(paths, (wire.nat, boolean, addition, frame)):
                wire.write(path, term)
            result = subprocess.run([str(validator), "--bit-frame-registration", str(environment), *map(str, paths), operation],
                                    capture_output=True, text=True, timeout=TIMEOUT)
            verdict = "CERTIFIED" if expected else "REJECT"
            assert (result.returncode, result.stdout.strip()) == (0 if expected else 1, verdict), (name, result)
            print(f"{name}: {verdict}", flush=True)
        if not args.only_bit_frames:
            check_bit_entries(wire, validator, environment, directory)
        print("all verified measure worker equation checks passed", flush=True)


if __name__ == "__main__":
    main()
