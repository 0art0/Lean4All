#!/usr/bin/env python3
"""Verify OfNat and size candidates, including a valid nonstandard dictionary.

Fixture: Lean 4.34.0, lean4export Init -- UInt32.size. Every claim is tested
by an identity function at P expected -> P actual, through the public checker.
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
    fixture = Path(__file__).with_name("NumeralWrapper.ndjson")
    with tempfile.TemporaryDirectory(prefix="verified-numeral-") as temporary:
        directory = Path(temporary)
        raw = directory / "environment.ndjson"
        result = subprocess.run([str(checker), "--lean", str(fixture), str(raw)],
                                capture_output=True, text=True, timeout=TIMEOUT)
        assert result.returncode == 0, (result.stdout, result.stderr)
        rows = [json.loads(line) for line in raw.read_text().splitlines()]
        names = {r["str"]["str"]: r["in"] for r in rows if "in" in r and "str" in r}
        nat = names['["Nat"]@0']
        size = names['["UInt32","size"]@0']
        decls = [r for r in rows if "rconst" in r or "rinductive" in r]
        banks = [r for r in rows if "rconst" not in r and "rinductive" not in r]
        size_body = next(r["rconst"]["body"] for r in decls if r.get("rconst", {}).get("name") == size)
        for label, kind, expected, verdict in [
            ("wrapper", "wrapper", 2**32, 0), ("wrapper_wrong", "wrapper", 2**32+1, 1),
            ("dictionary_wrong", "dictionary", 2**32, 1), ("dictionary_fallback", "dictionary", 0, 0),
            ("size", "size", 2**32, 0), ("size_wrong", "size", 2**32+1, 1),
            ("size_forged_wrong", "forged_size", 2**32, 1), ("size_forged_fallback", "forged_size", 0, 0),
        ]:
            w = Wire(copy.deepcopy(banks))
            def emit(record):
                tag, value = next(iter(record.items()))
                return w.emit(tag, value)
            declarations = copy.deepcopy(decls)
            typ_nat = emit({"ind": {"name": nat, "idx": 0, "us": []}})
            def number(n):
                return emit({"natLit": {"name": nat, "idx": 0, "value": n}})
            def binder(tag, domain, body):
                return emit({tag: {"name": 0, "binderInfo": "default", "type": domain, "body": body}})
            actual = size_body
            if kind == "dictionary":
                head, args = w.decompose(size_body)
                instance, _ = w.decompose(args[-1])
                instance_name = w.expressions[instance]["const"]["name"]
                definition = next(r["rconst"] for r in declarations if r.get("rconst", {}).get("name") == instance_name)
                ctor, _ = w.decompose(w.expressions[definition["body"]]["lam"]["body"])
                dictionary = w.app(ctor, args[0], args[1], number(0))
                actual = w.app(head, args[0], args[1], dictionary)
            elif kind in ("size", "forged_size"):
                actual = emit({"const": {"name": size, "us": []}})
                if kind == "forged_size":
                    next(r["rconst"] for r in declarations if r.get("rconst", {}).get("name") == size)["body"] = number(0)
            level = next((r["il"] for r in banks if r.get("succ") == 0), None)
            if level is None:
                level = max(r.get("il", 0) for r in banks)+1
                w.bank.append({"il": level, "succ": 0})
            family = binder("forallE", typ_nat, emit({"sort": level}))
            witness = w.app(w.var(0), number(expected))
            typ = binder("forallE", family, binder("forallE", witness, w.app(w.var(1), actual)))
            body = binder("lam", family, binder("lam", witness, w.var(0)))
            name = max(r.get("in", 0) for r in banks)+1
            parent = next(r["str"]["pre"] for r in banks if r.get("in") == nat)
            w.bank.append({"in": name, "str": {"pre": parent, "str": "VerifiedNumeral_"+label}})
            w.bank.extend(declarations)
            w.bank.append({"rconst": {"name": name, "type": typ, "body": body, "univs": "mono"}})
            path = directory / (label+".ndjson")
            path.write_text("".join(json.dumps(r, separators=(",", ":"))+"\n" for r in ([r for r in banks if not any(k in r for k in ("in", "il", "ie"))] + w.bank)))
            result = subprocess.run([str(checker), str(path)], capture_output=True, text=True, timeout=TIMEOUT)
            assert result.returncode == verdict, (label, verdict, result.returncode, result.stdout, result.stderr)
            print(f"verified numeral {label}: {result.stdout.strip()}", flush=True)
    print("all 8 verified numeral wrapper checks passed")


if __name__ == "__main__":
    main()
