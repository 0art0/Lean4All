#!/usr/bin/env python3
"""Validate actual Lean comparison functions, including forged same-type bodies.

Dependent predicates force Boolean data conversion; proof irrelevance cannot
accept a wrong result. The fixture includes Lean's real generated helpers.
"""
import argparse
import copy
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[3]
TIMEOUT = int(os.environ.get("R4A_TIMEOUT", "120"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checker", type=Path)
    checker = parser.parse_args().checker.resolve()

    def run(*arguments):
        return subprocess.run([str(checker), *map(str, arguments)], capture_output=True,
                              text=True, timeout=TIMEOUT)

    with tempfile.TemporaryDirectory(prefix="verified-boolean-arithmetic-") as directory:
        directory = Path(directory)
        exported = directory / "environment.ndjson"
        result = run("--lean", ROOT / "pipeline/fixtures/lean/VerifiedBooleanArithmetic.ndjson", exported)
        assert result.returncode == 0, ("Lean fixture", result.stdout, result.stderr)
        rows = [json.loads(line) for line in exported.read_text().splitlines()]
        names = {r["in"]: r["str"] for r in rows if "in" in r and "str" in r}

        def named(parts):
            rendered = json.dumps(parts, separators=(",", ":")) + "@0"
            return next(i for i, name in names.items() if name["str"] == rendered)

        nat, boolean = named(["Nat"]), named(["Bool"])
        functions = {"beq": named(["Nat", "beq"]), "ble": named(["Nat", "ble"])}
        addition = named(["Nat", "add"])
        declarations = [r for r in rows if any(k in r for k in ("rconst", "rinductive", "rcinductive"))]
        banks = [r for r in rows if r not in declarations]
        huge = 1 << 4096
        cases = []
        for operation in functions:
            calculate = (lambda a, b: a == b) if operation == "beq" else (lambda a, b: a <= b)
            for label, a, b in [("zz", 0, 0), ("zs", 0, 17), ("sz", 17, 0), ("ss", 17, 17),
                                ("million", 10**6, 10**6 + 1), ("huge_equal", huge, huge),
                                ("huge_less", huge, huge + 1), ("huge_greater", huge + 1, huge)]:
                cases.append((operation + "_" + label, operation, a, b, calculate(a, b), None, 0, False))
            cases.extend([
                (operation + "_wrong_result", operation, huge, huge, False, None, 1, False),
                (operation + "_false_body", operation, huge, huge, True, False, 1, False),
                (operation + "_false_fallback", operation, huge, huge, False, False, 0, False),
                (operation + "_true_body", operation, huge + 1, huge, False, True, 1, False),
                (operation + "_true_fallback", operation, huge + 1, huge, True, True, 0, False),
                (operation + "_nested_addition", operation, huge, huge + 1,
                 calculate(huge + 1, huge + 1), None, 0, True),
            ])
        for name, operation, a, b, expected, forged, verdict, nested in cases:
            records, decls = copy.deepcopy(banks), copy.deepcopy(declarations)
            next_expression = max(r.get("ie", -1) for r in rows) + 1
            new_name = max(r.get("in", 0) for r in rows) + 1
            level = max(r.get("il", 0) for r in rows) + 1
            records.extend([
                {"in": new_name, "str": {"pre": names[nat]["pre"], "str": '["VerifiedBoolean","' + name + '"]@0'}},
                {"il": level, "succ": 0},
            ])

            def emit(tag, payload):
                nonlocal next_expression
                index = next_expression
                next_expression += 1
                records.append({"ie": index, tag: payload})
                return index

            def typ(family):
                return emit("ind", {"idx": 0, "name": family, "us": []})

            def literal(value):
                return emit("natLit", {"idx": 0, "name": nat, "value": value})

            def bool_value(value):
                return emit("construct", {"idx": 0, "cidx": int(value), "name": boolean, "us": []})

            def binder(tag, domain, body):
                return emit(tag, {"name": 0, "binderInfo": "default", "type": domain, "body": body})

            def app(function, argument):
                return emit("app", {"fn": function, "arg": argument})

            if forged is not None:
                body = binder("lam", typ(nat), binder("lam", typ(nat), bool_value(forged)))
                next(r["rconst"] for r in decls if r.get("rconst", {}).get("name") == functions[operation])["body"] = body
            lhs = literal(a)
            if nested:
                lhs = app(app(emit("const", {"name": addition, "us": []}), lhs), literal(1))
            call = app(app(emit("const", {"name": functions[operation], "us": []}), lhs), literal(b))
            predicate = binder("forallE", typ(boolean), emit("sort", level))
            witness_type = app(emit("bvar", 0), bool_value(expected))
            result_type = app(emit("bvar", 1), call)
            expected_type = binder("forallE", predicate, binder("forallE", witness_type, result_type))
            body = binder("lam", predicate, binder("lam", witness_type, emit("bvar", 0)))
            records.extend(decls)
            records.append({"rconst": {"name": new_name, "type": expected_type, "body": body, "univs": "mono"}})
            fixture = directory / (name + ".ndjson")
            fixture.write_text("".join(json.dumps(r, separators=(",", ":")) + "\n" for r in records))
            started = time.monotonic()
            result = run(fixture)
            assert result.returncode == verdict, (name, verdict, result.returncode, result.stdout, result.stderr)
            print(f"verified Boolean {name}: {result.stdout.strip()} ({time.monotonic() - started:.3f}s)", flush=True)
    print("all verified Boolean arithmetic checks passed")


if __name__ == "__main__":
    main()
