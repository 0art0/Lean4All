#!/usr/bin/env python3
"""Check computed scalar operands and reject hints contradicted by actual bodies.

Fixture: the pinned downstream nightly and its exporter, selecting computed-scalar and worker
ComputedScalarTests theorems. Original Kronecker proof and all dependencies
are replayed. Raw controls use valid function bodies that change the result.
"""
import copy
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from test_verified_measure_worker_equations import Wire

TIMEOUT = int(os.environ.get("R4A_TIMEOUT", "120"))


def main():
    checker = Path(sys.argv[1]).resolve()
    fixture = Path(__file__).with_name("ComputedScalars.ndjson")
    with tempfile.TemporaryDirectory(prefix="computed-scalars-") as temporary:
        directory = Path(temporary)
        raw = directory / "environment.ndjson"
        for mode in (["--lean"], ["--incremental", "--lean"]):
            result = subprocess.run([str(checker), *mode, str(fixture), str(raw)],
                                    capture_output=True, text=True, timeout=TIMEOUT)
            assert result.returncode == 0, (mode, result.stdout, result.stderr)
            replay = subprocess.run([str(checker), "--rocq", str(raw)],
                                    capture_output=True, text=True, timeout=TIMEOUT)
            assert replay.returncode == 0, (replay.stdout, replay.stderr)
            print("PASS computed scalars, original certificate and raw replay:", mode)
        rows = [json.loads(line) for line in raw.read_text().splitlines()]
        names = {r["str"]["str"]: r["in"] for r in rows if "in" in r and "str" in r}
        nat = names['["Nat"]@0']
        wrapper = names['["ComputedScalarTests","transparentId"]@0']
        monomial_code = names['["Lean","Grind","CommRing","Mon","code_k"]@0']
        theorem_names = {names['["ComputedScalarTests","'+name+'"]@0'] for name in
                         ["wrappedShift", "nestedIdShift", "monomialShift", "originalKron", "openBoolean", "proofIgnoredShift", "workerDivision", "nestedWorkerDivision"]}
        declarations = [r for r in rows if "rconst" in r or "rinductive" in r]
        banks = [r for r in rows if "rconst" not in r and "rinductive" not in r]
        source = Wire(copy.deepcopy(banks))
        expressions = {}
        for name in ["wrappedShift", "monomialShift", "nestedWorkerDivision"]:
            declaration = next(r["rconst"] for r in declarations if
                               r.get("rconst", {}).get("name") == names['["ComputedScalarTests","'+name+'"]@0'])
            _, arguments = source.decompose(declaration["type"])
            expressions[name] = arguments[-2]
        declarations = [r for r in declarations if r.get("rconst", {}).get("name") not in theorem_names]
        for label, actual, changed, expected, verdict in [
            ("tiny", "tiny", None, 3, 0),
            ("tiny_wrong", "tiny", None, 4, 1),
            ("tiny_forged_wrong", "tiny", "tiny_forged", 3, 1),
            ("tiny_forged_fallback", "tiny", "tiny_forged", 0, 0),
            ("nested_worker", "nestedWorkerDivision", None, 142858, 0),
            ("nested_worker_wrong", "nestedWorkerDivision", None, 142859, 1),
            ("wrapper", "wrappedShift", None, 2**106, 0),
            ("wrapper_wrong", "wrappedShift", None, 2**106+1, 1),
            ("wrapper_changed_wrong", "wrappedShift", wrapper, 2**106, 1),
            ("wrapper_changed_fallback", "wrappedShift", wrapper, 2, 0),
            ("monomial", "monomialShift", None, 2**106, 0),
            ("monomial_wrong", "monomialShift", None, 2**106+1, 1),
            ("monomial_changed_wrong", "monomialShift", monomial_code, 2**106, 1),
            ("monomial_changed_fallback", "monomialShift", monomial_code, 2, 0),
        ]:
            w = Wire(copy.deepcopy(banks))
            def emit(tag, value):
                return w.emit(tag, value)
            def number(value):
                return emit("natLit", {"name": nat, "idx": 0, "value": value})
            def binder(tag, domain, body):
                return emit(tag, {"name": 0, "binderInfo": "default", "type": domain, "body": body})
            decls = copy.deepcopy(declarations)
            if changed is not None and changed != "tiny_forged":
                def replace_body(expression):
                    value = w.expressions[expression]
                    if "lam" in value:
                        body = dict(value["lam"])
                        body["body"] = replace_body(body["body"])
                        return emit("lam", body)
                    return number(0)
                definition = next(r["rconst"] for r in decls if r.get("rconst", {}).get("name") == changed)
                definition["body"] = replace_body(definition["body"])
            typ_nat = emit("ind", {"name": nat, "idx": 0, "us": []})
            if actual == "tiny":
                # A fresh name matches the addition hint, but its actual body
                # is constant. Declining acceleration must still check that body.
                function = max(r.get("in", 0) for r in w.bank)+1
                parent = next(r["str"]["pre"] for r in banks if r.get("in") == nat)
                w.bank.append({"in": function, "str": {"pre": parent,
                               "str": '["Nat","add"]@tiny_scheduling'}})
                function_type = binder("forallE", typ_nat, binder("forallE", typ_nat, typ_nat))
                function_body = binder("lam", typ_nat, binder("lam", typ_nat,
                                       number(0 if changed == "tiny_forged" else 3)))
                decls.append({"rconst": {"name": function, "type": function_type,
                              "body": function_body, "univs": "mono"}})
                actual_expression = w.app(w.app(emit("const", {"name": function, "us": []}),
                                               number(1)), number(2))
            else:
                actual_expression = expressions[actual]
            level = next((r["il"] for r in banks if r.get("succ") == 0), None)
            if level is None:
                level = max(r.get("il", 0) for r in banks)+1
                w.bank.append({"il": level, "succ": 0})
            family = binder("forallE", typ_nat, emit("sort", level))
            witness = w.app(w.var(0), number(expected))
            typ = binder("forallE", family, binder("forallE", witness, w.app(w.var(1), actual_expression)))
            body = binder("lam", family, binder("lam", witness, w.var(0)))
            name = max(r.get("in", 0) for r in w.bank)+1
            parent = next(r["str"]["pre"] for r in banks if r.get("in") == nat)
            w.bank.append({"in": name, "str": {"pre": parent, "str": "ComputedScalar_"+label}})
            w.bank.extend(decls)
            w.bank.append({"rconst": {"name": name, "type": typ, "body": body, "univs": "mono"}})
            path = directory / (label+".ndjson")
            path.write_text("".join(json.dumps(r, separators=(",", ":"))+"\n" for r in (banks + w.bank[sum(any(k in r for k in ("in", "il", "ie")) for r in banks):])))
            result = subprocess.run([str(checker), "--rocq", str(path)],
                                    capture_output=True, text=True, timeout=TIMEOUT)
            assert result.returncode == verdict, (label, result.returncode, result.stdout, result.stderr)
            print("PASS", label, flush=True)


if __name__ == "__main__":
    main()
