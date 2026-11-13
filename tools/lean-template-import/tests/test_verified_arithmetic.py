#!/usr/bin/env python3
"""Check GMP addition/multiplication/power/subtraction/left shift against actual Lean and adversarial bodies.

The generic equations must validate Lean's generated brecOn/helper implementations.
A same-name, same-type projection must retain its actual semantics instead of
being authorized as addition. No external Lean installation is required.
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


def checked_run(checker, args):
    return subprocess.run([str(checker), *map(str, args)], capture_output=True,
                          text=True, timeout=TIMEOUT)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checker", type=Path)
    args = parser.parse_args()
    checker = args.checker.resolve()
    with tempfile.TemporaryDirectory(prefix="verified-arithmetic-") as directory:
        directory = Path(directory)
        exported = directory / "lean-environment.ndjson"
        actual = checked_run(checker, ["--lean", ROOT / "pipeline/fixtures/lean/VerifiedArithmetic.ndjson", exported])
        if actual.returncode != 0:
            raise AssertionError(("real Lean fixture", actual.returncode, actual.stdout, actual.stderr))
        rows = [json.loads(line) for line in exported.read_text().splitlines()]
        names = {r["in"]: r["str"] for r in rows if "in" in r and "str" in r}
        nat = next(i for i, n in names.items() if n["str"] == '["Nat"]@0')
        addition = next(i for i, n in names.items() if n["str"] == '["Nat","add"]@0')
        multiplication = next(i for i, n in names.items() if n["str"] == '["Nat","mul"]@0')
        power = next(i for i, n in names.items() if n["str"] == '["Nat","pow"]@0')
        subtraction = next(i for i, n in names.items() if n["str"] == '["Nat","sub"]@0')
        predecessor = next(i for i, n in names.items() if n["str"] == '["Nat","pred"]@0')
        shift_left = next(i for i, n in names.items() if n["str"] == '["Nat","shiftLeft"]@0')
        declarations = []
        for row in rows:
            if any(k in row for k in ("rconst", "rinductive", "rcinductive")):
                declarations.append(row)
                if row.get("rconst", {}).get("name") == shift_left:
                    break
        assert declarations[-1]["rconst"]["name"] == shift_left
        banks = [r for r in rows if not any(k in r for k in ("rconst", "rinductive", "rcinductive"))]
        cases = []
        for operation in ("add", "mul", "sub"):
            calculate = {"add": lambda a, b: a + b, "mul": lambda a, b: a * b,
                         "sub": lambda a, b: max(a - b, 0)}[operation]
            cases.extend([
                (operation + "_small", operation, 7, 5, calculate(7, 5), None, 0),
                (operation + "_million", operation, 10**6, 10**6 + 1, calculate(10**6, 10**6 + 1), None, 0),
                (operation + "_huge", operation, 1 << 4096, (1 << 4096) + 1,
                 calculate(1 << 4096, (1 << 4096) + 1), None, 0),
                (operation + "_wrong_result", operation, 10**6, 17, calculate(10**6, 17) + 1, None, 1),
                (operation + "_wrong_body", operation, 17, 25, calculate(17, 25), operation, 1),
                (operation + "_wrong_body_fallback", operation, 17, 25, 17, operation, 0),
            ])
        cases.extend([
            ("sub_large_positive", "sub", (1 << 4096) + 1, 1 << 4096, 1, None, 0),
            ("sub_zero", "sub", 123456789, 0, 123456789, None, 0),
            ("sub_wrong_predecessor", "sub", 17, 25, 0, "pred", 1),
            ("sub_predecessor_fallback", "sub", 17, 25, 17, "pred", 0),
            ("pow_small", "pow", 7, 5, 7**5, None, 0),
            ("pow_large_exponent", "pow", 2, 4096, 1 << 4096, None, 0),
            ("pow_large_base", "pow", 1 << 256, 16, 1 << 4096, None, 0),
            ("pow_wrong_result", "pow", 3, 17, 3**17 + 1, None, 1),
            ("pow_wrong_body", "pow", 17, 3, 17**3, "pow", 1),
            ("pow_wrong_body_fallback", "pow", 17, 3, 17, "pow", 0),
            ("pow_wrong_mul_dependency", "pow", 3, 4, 81, "mul", 1),
            ("pow_mul_dependency_fallback", "pow", 3, 4, 1, "mul", 0),
            ("pow_wrong_add_dependency", "pow", 3, 3, 27, "add", 1),
            ("pow_add_dependency_fallback", "pow", 3, 3, 0, "add", 0),
        ])
        cases.extend([
            ("shl_zero", "shl", 123456789, 0, 123456789, None, 0),
            ("shl_small", "shl", 5, 3, 40, None, 0),
            ("shl_million", "shl", 10**6, 20, 10**6 << 20, None, 0),
            ("shl_large_count", "shl", 1, 4096, 1 << 4096, None, 0),
            ("shl_large_input", "shl", (1 << 4096) + 1, 12, ((1 << 4096) + 1) << 12, None, 0),
            ("shl_wrong_result", "shl", 5, 3, 41, None, 1),
            ("shl_wrong_body", "shl", 5, 3, 40, "shl", 1),
            ("shl_wrong_body_fallback", "shl", 5, 3, 5, "shl", 0),
            ("shl_wrong_mul_dependency", "shl", 5, 3, 40, "mul", 1),
            ("shl_mul_dependency_fallback", "shl", 5, 3, 2, "mul", 0),
            ("shl_wrong_add_dependency", "shl", 5, 3, 40, "add", 1),
            ("shl_add_dependency_fallback", "shl", 5, 3, 0, "add", 0),
        ])
        # A same-type dependency is insufficient: a false addition makes this
        # multiplication implementation return zero, not its claimed product.
        cases.extend([
            ("mul_wrong_dependency", "mul", 3, 4, 12, "add", 1),
            ("mul_dependency_fallback", "mul", 3, 4, 0, "add", 0),
            ("nested_add_mul", "nested_add_mul", 3, 4, 17, None, 0),
            ("nested_mul_add", "nested_mul_add", 3, 4, 35, None, 0),
        ])
        for name, operation, a, b, expected_value, malicious, expected_code in cases:
            records = copy.deepcopy(banks)
            decls = copy.deepcopy(declarations)
            next_expr = max(r.get("ie", -1) for r in rows) + 1
            new_name = max(r.get("in", 0) for r in rows) + 1
            level = max(r.get("il", 0) for r in rows) + 1
            records.extend([
                {"in": new_name, "str": {"pre": names[nat]["pre"], "str": '["VerifiedArithmetic","' + name + '"]@0'}},
                {"il": level, "succ": 0},
            ])

            def emit(tag, payload):
                nonlocal next_expr
                result = next_expr
                next_expr += 1
                records.append({"ie": result, tag: payload})
                return result

            def nat_type():
                return emit("ind", {"idx": 0, "name": nat, "us": []})

            def literal(n):
                return emit("natLit", {"idx": 0, "name": nat, "value": n})

            def app(f, x):
                return emit("app", {"fn": f, "arg": x})

            def binder(tag, domain, body):
                return emit(tag, {"name": 0, "binderInfo": "default", "type": domain, "body": body})

            if malicious:
                projection = binder("lam", nat_type(), binder("lam", nat_type(), emit("bvar", 1)))
                if malicious == "pred":
                    projection = binder("lam", nat_type(), emit("bvar", 0))
                target = {"add": addition, "mul": multiplication, "pow": power,
                          "sub": subtraction, "pred": predecessor, "shl": shift_left}[malicious]
                next(r["rconst"] for r in decls if r.get("rconst", {}).get("name") == target)["body"] = projection
            def binary_call(operator, lhs, rhs):
                function = emit("const", {"name": {"add": addition, "mul": multiplication, "pow": power, "sub": subtraction, "shl": shift_left}[operator], "us": []})
                return app(app(function, lhs), rhs)

            if operation.startswith("nested_"):
                outer, inner = operation.removeprefix("nested_").split("_")
                call = binary_call(outer, binary_call(inner, literal(a), literal(b)), literal(5))
            else:
                call = binary_call(operation, literal(a), literal(b))
            predicate = binder("forallE", nat_type(), emit("sort", level))
            witness_type = app(emit("bvar", 0), literal(expected_value))
            result_type = app(emit("bvar", 1), call)
            typ = binder("forallE", predicate, binder("forallE", witness_type, result_type))
            body = binder("lam", predicate, binder("lam", witness_type, emit("bvar", 0)))
            records.extend(decls)
            records.append({"rconst": {"name": new_name, "type": typ, "body": body, "univs": "mono"}})
            fixture = directory / (name + ".ndjson")
            fixture.write_text("".join(json.dumps(r, separators=(",", ":")) + "\n" for r in records))
            start = time.monotonic()
            result = checked_run(checker, [fixture])
            elapsed = time.monotonic() - start
            if result.returncode != expected_code:
                raise AssertionError((name, expected_code, result.returncode, result.stdout, result.stderr))
            print(f"verified arithmetic {name}: {result.stdout.strip()} ({elapsed:.3f}s)", flush=True)
    print("all verified arithmetic checks passed")


if __name__ == "__main__":
    main()
