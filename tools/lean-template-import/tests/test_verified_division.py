#!/usr/bin/env python3
"""Actual Lean division, remainder, shift and gcd entries, with adversarial controls.

These tests exercise dependent data conversion; checking an expression merely
has type Nat would not test the proposed GMP answer.
"""
import argparse
import copy
import json
import math
import os
from pathlib import Path
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[3]
TIMEOUT = int(os.environ.get("R4A_TIMEOUT", "120"))


def main(*, fixture=ROOT / "pipeline/fixtures/lean/VerifiedDivisionWorkers.ndjson", only=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checker", type=Path)
    parser.add_argument("--only", default=only, help="run cases for one operation")
    parser.add_argument("--fixture", type=Path, default=fixture)
    options = parser.parse_args()
    checker = options.checker.resolve()
    with tempfile.TemporaryDirectory(prefix="verified-division-") as temporary:
        directory = Path(temporary)
        exported = directory / "environment.ndjson"
        imported = subprocess.run([str(checker), "--lean", str(options.fixture), str(exported)],
                                  capture_output=True, text=True, timeout=TIMEOUT)
        assert imported.returncode == 0, (imported.stdout, imported.stderr)
        rows = [json.loads(line) for line in exported.read_text().splitlines()]
        names = {r["str"]["str"]: r["in"] for r in rows if "in" in r and "str" in r}
        def key(*parts):
            return names[json.dumps(parts, separators=(",", ":")) + "@0"]
        def monomorphic_key(*parts):
            prefix = json.dumps(parts, separators=(",", ":")) + "@"
            monomorphic = {r["rconst"]["name"] for r in rows if "rconst" in r
                           and not r["rconst"]["univs"]["poly"]["names"]}
            return next(i for rendered, i in names.items()
                        if i in monomorphic and rendered.startswith(prefix))
        nat = key("Nat")
        functions = {
            "div": key("Nat", "div"), "modCore": key("Nat", "modCore"),
            "mod": key("Nat", "mod"), "shiftRight": key("Nat", "shiftRight"),
            "hdiv": monomorphic_key("HDiv", "hDiv"),
            "divInterface": monomorphic_key("Div", "div"),
            "hmod": monomorphic_key("HMod", "hMod"),
            "modInterface": monomorphic_key("Mod", "mod"),
        }
        declarations = [r for r in rows if any(k in r for k in ("rconst", "rinductive", "rcinductive"))]
        banks = [r for r in rows if not any(k in r for k in ("rconst", "rinductive", "rcinductive"))]
        if json.dumps(("Nat", "gcd"), separators=(",", ":")) + "@0" in names:
            functions["gcd"] = key("Nat", "gcd")
        assert not options.only or options.only in functions, options.only
        cases = []
        for operation, calculate in (("div", lambda a,b: a // b if b else 0),
                                     ("modCore", lambda a,b: a % b if b else a),
                                     ("mod", lambda a,b: a % b if b else a)):
            for label, a, b in (("zero_divisor", 123456789, 0), ("zero_input", 0, 17),
                                ("small", 17, 5), ("smaller_input", 17, 1000000000), ("both_zero", 0, 0), ("million", 10**6 + 7, 3),
                                ("huge", (1 << 4096) + 17, 37),
                                ("large_divisor", (1 << 4096) + 7, 1 << 4096)):
                cases.append((operation + "_" + label, operation, a, b, calculate(a,b), False, 0))
            cases += [(operation + "_wrong_result", operation, 10**6 + 7, 3, calculate(10**6+7,3)+1, False, 1),
                      (operation + "_forged_claim", operation, 17, 5, calculate(17,5), True, 1),
                      (operation + "_forged_fallback", operation, 17, 5, 17, True, 0),
                      (operation + "_worker_forged_claim", operation, 17, 5, calculate(17,5), "worker", 1),
                      (operation + "_worker_fallback", operation, 17, 5, 0, "worker", 0)]
        cases += [("right_zero_count", "shiftRight", 123456789, 0, 123456789, False, 0),
                  ("right_million", "shiftRight", 10**6+7, 7, (10**6+7) >> 7, False, 0),
                  ("right_huge", "shiftRight", (1 << 4096)+17, 4000, ((1 << 4096)+17) >> 4000, False, 0),
                  ("right_large_count", "shiftRight", 123456789, 10**6, 0, False, 0),
                  ("right_wrong_result", "shiftRight", 100, 3, 13, False, 1),
                  ("right_forged_claim", "shiftRight", 100, 3, 12, True, 1),
                  ("right_forged_fallback", "shiftRight", 100, 3, 100, True, 0)]
        cases += [("hdiv_huge", "hdiv", (1 << 4096) + 17, 37, ((1 << 4096) + 17) // 37, False, 0),
                  ("div_interface_huge", "divInterface", (1 << 4096) + 17, 37, ((1 << 4096) + 17) // 37, False, 0),
                  ("hdiv_wrong_result", "hdiv", 17, 5, 4, False, 1),
                  ("hdiv_forged_instance", "hdiv", 17, 5, 3, "instance", 1),
                  ("hdiv_instance_fallback", "hdiv", 17, 5, 17, "instance", 0)]
        cases += [("hmod_huge", "hmod", (1 << 4096) + 17, 37, ((1 << 4096) + 17) % 37, False, 0),
                  ("mod_interface_huge", "modInterface", (1 << 4096) + 17, 37, ((1 << 4096) + 17) % 37, False, 0),
                  ("hmod_wrong_result", "hmod", 17, 5, 3, False, 1),
                  ("hmod_forged_instance", "hmod", 17, 5, 2, "instance", 1),
                  ("hmod_instance_fallback", "hmod", 17, 5, 17, "instance", 0)]
        huge = (1 << 4096) + 17
        cases += [("nested_mod_div", "div", huge, 37, (huge % 1000003) // 37, False, 0),
                  ("nested_div_mod", "mod", huge, 37, (huge // 1000003) % 37, False, 0),
                  ("nested_div_mod_wrong", "mod", huge, 37, (huge // 1000003) % 37 + 1, False, 1)]
        for label, a, b in (("zero_left", 0, (1 << 4096)+17), ("zero_right", (1 << 4096)+17, 0),
                            ("both_zero", 0, 0), ("small", 17, 5), ("equal", (1 << 4096)+17, (1 << 4096)+17),
                            ("huge_coprime", (1 << 4096)+17, 37), ("common_factor", ((1 << 512)+3)*6, ((1 << 512)+3)*35),
                            ("power_of_two", 1 << 4096, 1 << 2048)):
            cases.append(("gcd_"+label, "gcd", a, b, math.gcd(a,b), False, 0))
        cases += [("gcd_wrong_result", "gcd", 17, 5, 2, False, 1),
                  ("gcd_forged_claim", "gcd", 17, 5, 1, True, 1),
                  ("gcd_forged_fallback", "gcd", 17, 5, 17, True, 0),
                  ("gcd_functional_claim", "gcd", 17, 5, 1, "functional", 1),
                  ("gcd_functional_fallback", "gcd", 17, 5, 0, "functional", 0)]
        for case, operation, a, b, expected, forged, verdict in cases:
            if operation not in functions or (options.only and operation != options.only):
                continue
            records, decls = copy.deepcopy(banks), copy.deepcopy(declarations)
            fresh = max(r.get("ie", -1) for r in records) + 1
            def emit(tag, value):
                nonlocal fresh
                result = fresh; fresh += 1
                records.append({"ie": result, tag: value}); return result
            def literal(value):
                return emit("natLit", {"name": nat, "idx": 0, "value": value})
            def app(function, argument):
                return emit("app", {"fn": function, "arg": argument})
            def binder(tag, domain, body):
                return emit(tag, {"name": 0, "binderInfo": "default", "type": domain, "body": body})
            typ_nat = emit("ind", {"name": nat, "idx": 0, "us": []})
            if forged == "functional":
                expressions = {r["ie"]: r for r in records if "ie" in r}
                unary = next(r["rconst"] for r in decls if r.get("rconst", {}).get("name") == key("Nat", "gcd", "_unary"))
                cursor, arguments = unary["body"], []
                while "app" in expressions[cursor]:
                    arguments.append(expressions[cursor]["app"]["arg"])
                    cursor = expressions[cursor]["app"]["fn"]
                arguments.reverse()
                assert len(arguments) == 4
                functional, domains = arguments[3], []
                while "lam" in expressions[functional]:
                    domain = copy.deepcopy(expressions[functional]["lam"])
                    domains.append(domain); functional = domain["body"]
                fake = literal(0)
                for domain in reversed(domains):
                    domain["body"] = fake; fake = emit("lam", domain)
                rebuilt = cursor
                for argument in arguments[:3] + [fake]:
                    rebuilt = app(rebuilt, argument)
                unary["body"] = rebuilt
            elif forged == "worker":
                worker_name = key("Nat", "div" if operation == "div" else "modCore", "go")
                worker = next(r["rconst"] for r in decls if r.get("rconst", {}).get("name") == worker_name)
                expressions = {r["ie"]:r for r in records if "ie" in r}
                cursor, domains = worker["type"], []
                for _ in range(5):
                    domain = expressions[cursor]["forallE"]
                    domains.append(copy.deepcopy(domain)); cursor = domain["body"]
                fake = literal(0)
                for domain in reversed(domains):
                    domain["body"] = fake; fake = emit("lam", domain)
                worker["body"] = fake
            elif forged and forged != "instance":
                projection = binder("lam", typ_nat, binder("lam", typ_nat, emit("bvar", 1)))
                next(r["rconst"] for r in decls if r.get("rconst", {}).get("name") == functions[operation])["body"] = projection
            if operation in ("hdiv", "divInterface", "hmod", "modInterface"):
                interface = "Div" if operation in ("hdiv", "divInterface") else "Mod"
                instance = emit("const", {"name": key("Nat", "inst" + interface), "us": []})
                if forged == "instance":
                    expressions = {r["ie"]: r for r in records if "ie" in r}
                    cursor = next(r["rconst"]["type"] for r in decls
                                  if r.get("rconst", {}).get("name") == key("Nat", "inst" + interface))
                    while "app" in expressions[cursor]:
                        cursor = expressions[cursor]["app"]["fn"]
                    dictionary_family = expressions[cursor]["ind"]["name"]
                    projection = binder("lam", typ_nat, binder("lam", typ_nat, emit("bvar", 1)))
                    constructor = emit("construct", {"name": dictionary_family, "idx": 0, "cidx": 0, "us": []})
                    instance = app(app(constructor, typ_nat), projection)
                if operation in ("hdiv", "hmod"):
                    lift = emit("const", {"name": monomorphic_key("instH" + interface), "us": []})
                    instance = app(app(lift, typ_nat), instance)
                    head = emit("const", {"name": functions[operation], "us": []})
                    for domain in (typ_nat, typ_nat, typ_nat):
                        head = app(head, domain)
                else:
                    head = app(emit("const", {"name": functions[operation], "us": []}), typ_nat)
                head = app(head, instance)
            else:
                head = emit("const", {"name": functions[operation], "us": []})
            left = literal(a)
            if case.startswith("nested_"):
                inner = "mod" if case.startswith("nested_mod") else "div"
                inner_head = emit("const", {"name": functions[inner], "us": []})
                left = app(app(inner_head, left), literal(1000003))
            call = app(app(head, left), literal(b))
            # Type1 is a concrete universe: use an existing successor of zero.
            zero = 0  # The wire format reserves level zero; it need not emit a record.
            level = next((r["il"] for r in records if r.get("succ") == zero), None)
            if level is None:
                level = max(r.get("il", -1) for r in records) + 1
                records.append({"il": level, "succ": zero})
            predicate = binder("forallE", typ_nat, emit("sort", level))
            witness = app(emit("bvar", 0), literal(expected))
            result_type = app(emit("bvar", 1), call)
            typ = binder("forallE", predicate, binder("forallE", witness, result_type))
            body = binder("lam", predicate, binder("lam", witness, emit("bvar", 0)))
            new_name = max(r.get("in", -1) for r in records) + 1
            parent = next(r["str"]["pre"] for r in records if r.get("in") == nat)
            records.append({"in": new_name, "str": {"pre": parent, "str": "VerifiedDivision_" + case}})
            records.extend(decls)
            records.append({"rconst": {"name": new_name, "type": typ, "body": body, "univs": "mono"}})
            path = directory / (case + ".ndjson")
            path.write_text("".join(json.dumps(r, separators=(",", ":")) + "\n" for r in records))
            started = time.monotonic()
            result = subprocess.run([str(checker), str(path)], capture_output=True, text=True, timeout=TIMEOUT)
            assert result.returncode == verdict, (case, verdict, result.returncode, result.stdout, result.stderr)
            print(f"verified arithmetic {case}: {result.stdout.strip()} ({time.monotonic()-started:.3f}s)", flush=True)
    print("all verified arithmetic worker checks passed")


if __name__ == "__main__":
    main()
