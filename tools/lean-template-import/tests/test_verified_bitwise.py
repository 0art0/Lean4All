#!/usr/bin/env python3
"""Check genuine Lean bitwise calls through dependent conversion, including
large literals, overloaded instances, nested calls and adversarial fallbacks.
The fixture comes from Lean 4.34.1 and VerifiedArithmeticInterfaces.lean.
"""
import argparse
import copy
from concurrent.futures import ThreadPoolExecutor, as_completed
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time

from test_verified_measure_worker_equations import Wire

ROOT = Path(__file__).resolve().parents[3]
TIMEOUT = int(os.environ.get("R4A_TIMEOUT", "120"))
OPERATIONS = {"land": (lambda a, b: a & b, "HAnd", "hAnd", "AndOp", "and"),
              "lor": (lambda a, b: a | b, "HOr", "hOr", "OrOp", "or"),
              "xor": (lambda a, b: a ^ b, "HXor", "hXor", "XorOp", "xor")}


def check_case(checker, path, operation, label, verdict):
    started = time.monotonic()
    result = subprocess.run([str(checker), str(path)], capture_output=True,
                            text=True, timeout=TIMEOUT)
    assert result.returncode == verdict, (
        operation, label, verdict, result.returncode, result.stdout, result.stderr)
    return (f"verified bitwise {operation}_{label}: {result.stdout.strip()} "
            f"({time.monotonic()-started:.3f}s)")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checker", type=Path)
    parser.add_argument("--only", choices=OPERATIONS)
    args = parser.parse_args()
    checker = args.checker.resolve()
    fixture = ROOT / "pipeline/fixtures/lean/VerifiedBitwiseWorkers.ndjson"
    with tempfile.TemporaryDirectory(prefix="verified-bitwise-") as temporary, \
            ThreadPoolExecutor(max_workers=int(os.environ.get("R4A_BITWISE_JOBS", "3"))) as executor:
        directory = Path(temporary)
        imported = directory / "environment.ndjson"
        result = subprocess.run([str(checker), "--lean", str(fixture), str(imported)],
                                capture_output=True, text=True, timeout=TIMEOUT)
        assert result.returncode == 0, (result.stdout, result.stderr)
        rows = [json.loads(line) for line in imported.read_text().splitlines()]
        def declaration(row):
            return any(k in row for k in ("rconst", "rinductive", "rcinductive"))
        banks = [r for r in rows if not declaration(r)]
        declarations = [r for r in rows if declaration(r)]
        original_ids = {r["ie"] for r in banks if "ie" in r}
        futures = []
        for operation, (calculate, heterogeneous, method, homogeneous, member) in OPERATIONS.items():
            if args.only and args.only != operation:
                continue
            huge = (1 << 4096) + (1 << 2048) + 17
            alternating = int("a5" * 512, 16)
            inner_operation = {"land": "xor", "lor": "land", "xor": "lor"}[operation]
            cases = [("zero_left", 0, huge, calculate(0, huge), "", 0),
                     ("zero_right", huge, 0, calculate(huge, 0), "", 0),
                     ("both_zero", 0, 0, 0, "", 0),
                     ("small", 17, 5, calculate(17, 5), "", 0),
                     ("huge", huge, alternating, calculate(huge, alternating), "", 0),
                     ("equal", huge, huge, calculate(huge, huge), "", 0),
                     ("disjoint", 1 << 4096, (1 << 2048) - 1,
                      calculate(1 << 4096, (1 << 2048) - 1), "", 0),
                     ("wrong_result", 17, 5, calculate(17, 5) + 1, "", 1),
                     ("forged_public_claim", 17, 5, calculate(17, 5), "public", 1),
                     ("public_fallback", 17, 5, 17, "public", 0),
                     ("forged_functional_claim", 17, 5, calculate(17, 5), "functional", 1),
                     ("functional_fallback", 17, 5, 0, "functional", 0),
                     ("heterogeneous_huge", huge, alternating, calculate(huge, alternating), "heterogeneous", 0),
                     ("homogeneous_huge", huge, alternating, calculate(huge, alternating), "homogeneous", 0),
                     ("forged_instance_claim", 17, 5, calculate(17, 5), "instance", 1),
                     ("instance_fallback", 17, 5, 17, "instance", 0),
                     ("nested", huge, alternating, calculate(calculate(huge, 65535), alternating), "nested", 0),
                     ("mixed_nested", huge, alternating,
                      calculate(OPERATIONS[inner_operation][0](huge, 65535), alternating), "mixed_nested", 0),
                     ("nested_wrong", huge, alternating, calculate(calculate(huge, 65535), alternating) + 1, "nested", 1)]
            for label, a, b, expected, mode, verdict in cases:
                w = Wire(copy.deepcopy(rows))
                decls = copy.deepcopy(declarations)
                def lit(n):
                    return w.emit("natLit", {"name": w.key("Nat"), "idx": 0, "value": n})
                def binder(tag, domain, body):
                    return w.emit(tag, {"name": 0, "binderInfo": "default", "type": domain, "body": body})
                def mono(*parts):
                    prefix = json.dumps(parts, separators=(",", ":")) + "@"
                    ids = {r["rconst"]["name"] for r in decls if "rconst" in r
                           and not r["rconst"]["univs"]["poly"]["names"]}
                    return next(i for name, i in w.names.items() if name.startswith(prefix) and i in ids)
                def const_id(identifier):
                    return w.emit("const", {"name": identifier, "us": []})
                projection = w.lam(w.nat, w.lam(w.nat, w.var(1)))
                if mode == "public":
                    next(r["rconst"] for r in decls
                         if r.get("rconst", {}).get("name") == w.key("Nat", operation))["body"] = projection
                if mode == "functional":
                    unary = next(r["rconst"] for r in decls
                                 if r.get("rconst", {}).get("name") == w.key("Nat", "bitwise", "_unary"))
                    outer = copy.deepcopy(w.expressions[unary["body"]]["lam"])
                    head, parameters = w.decompose(outer["body"])
                    assert len(parameters) == 4
                    cursor, domains = parameters[3], []
                    while "lam" in w.expressions[cursor]:
                        domain = copy.deepcopy(w.expressions[cursor]["lam"])
                        domains.append(domain)
                        cursor = domain["body"]
                    fake = lit(0)
                    for domain in reversed(domains):
                        domain["body"] = fake
                        fake = w.emit("lam", domain)
                    outer["body"] = w.app(head, *parameters[:3], fake)
                    unary["body"] = w.emit("lam", outer)
                head = w.const("Nat", operation)
                if mode in ("heterogeneous", "homogeneous", "instance"):
                    instance_name = w.key("Nat", "inst" + homogeneous)
                    instance = const_id(instance_name)
                    if mode == "instance":
                        cursor = next(r["rconst"]["type"] for r in decls
                                      if r.get("rconst", {}).get("name") == instance_name)
                        family, _ = w.decompose(cursor)
                        family_name = w.expressions[family]["ind"]["name"]
                        constructor = w.emit("construct", {"name": family_name, "idx": 0, "cidx": 0, "us": []})
                        instance = w.app(constructor, w.nat, projection)
                    if mode == "homogeneous":
                        head = w.app(const_id(mono(homogeneous, member)), w.nat, instance)
                    else:
                        instance = w.app(const_id(mono("inst" + heterogeneous + "Of" + homogeneous)), w.nat, instance)
                        head = w.app(const_id(mono(heterogeneous, method)), w.nat, w.nat, w.nat, instance)
                left = lit(a)
                if mode == "nested":
                    left = w.app(w.const("Nat", operation), left, lit(65535))
                if mode == "mixed_nested":
                    left = w.app(w.const("Nat", inner_operation), left, lit(65535))
                call = w.app(head, left, lit(b))
                level = next(r["il"] for r in banks if r.get("succ") == 0)
                predicate = binder("forallE", w.nat, w.emit("sort", level))
                witness = w.app(w.var(0), lit(expected))
                target = w.app(w.var(1), call)
                typ = binder("forallE", predicate, binder("forallE", witness, target))
                body = w.lam(predicate, w.lam(witness, w.var(0)))
                name = max(r.get("in", -1) for r in banks) + 1
                parent = next(r["str"]["pre"] for r in banks if r.get("in") == w.key("Nat"))
                records = [*banks, *(r for r in w.bank if r.get("ie") not in original_ids and "ie" in r),
                           {"in": name, "str": {"pre": parent, "str": "VerifiedBitwise_" + operation + "_" + label}},
                           *decls, {"rconst": {"name": name, "type": typ, "body": body, "univs": "mono"}}]
                path = directory / (operation + "_" + label + ".ndjson")
                path.write_text("".join(json.dumps(r, separators=(",", ":")) + "\n" for r in records))
                futures.append(executor.submit(check_case, checker, path, operation, label, verdict))
        for future in as_completed(futures):
            print(future.result(), flush=True)
        print(f"all {len(futures)} verified bitwise checks passed")


if __name__ == "__main__":
    main()
