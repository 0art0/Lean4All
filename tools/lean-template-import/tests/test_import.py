#!/usr/bin/env python3
"""Run checked-in Lean exports and adversarial mutations through the direct importer."""
import argparse
import copy
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument("executable", type=Path)
parser.add_argument("--tutorial", type=Path, help="Also report the arena tutorial results")
args = parser.parse_args()
executable = args.executable.resolve()
records = [json.loads(line) for line in (HERE / "DirectImport.ndjson").read_text().splitlines()]


def run(path):
    result = subprocess.run(
        [str(executable), "--bisect", str(path)], capture_output=True, text=True,
        timeout=30, env={**os.environ, "METALEAN_CONVERSION": "both"},
    )
    if result.returncode not in (0, 1, 2):
        raise AssertionError(f"checker crashed on {path}: {result.stderr}")
    if "MetaLean conversion" in result.stdout:
        assert "0 disagreements" in result.stdout, result.stdout
    return result


def check(label, data, accepted):
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "input.ndjson"
        path.write_text("".join(json.dumps(record) + "\n" for record in data))
        result = run(path)
        assert (result.returncode == 0) == accepted, (
            f"{label}: unexpected verdict {result.returncode}\n{result.stdout}{result.stderr}"
        )
    print(f"PASS {label}")


check("original Lean proofs: unit/record eta, recursion, SProp elimination, indices", records, True)

bad = copy.deepcopy(records)
last_theorem = next(r["thm"] for r in reversed(bad) if "thm" in r)
prop = next(r["ie"] for r in bad if r.get("sort") == 0)
last_theorem["value"] = prop
check("a wrong proof body is rejected", bad, False)

bad = copy.deepcopy(records)
last_theorem = next(r["thm"] for r in reversed(bad) if "thm" in r)
last_theorem["type"] = prop
check("theorem metadata cannot turn a type into a proposition", bad, False)

bad = copy.deepcopy(records)
bad.append(next(r for r in reversed(bad) if "thm" in r))
check("duplicate declaration", bad, False)

bad = copy.deepcopy(records)
rec = next(r["inductive"]["recs"][0] for r in bad if "inductive" in r)
rec["name"] = next(r["thm"]["name"] for r in reversed(bad) if "thm" in r)
check("recursor names cannot reserve an unrelated constant", bad, False)

bad = copy.deepcopy(records)
rec = next(r["inductive"]["recs"][0] for r in bad if "inductive" in r)
rec["numMotives"] = 0
rec["type"] = prop
check("forged recursor metadata", bad, False)

bad = copy.deepcopy(records)
rec = next(r["inductive"]["recs"][0] for r in bad if "inductive" in r)
rec["rules"][0]["rhs"] = prop
check("a recursor computation rule must typecheck", bad, False)

bad = copy.deepcopy(records)
decl = next(r["thm"] for r in reversed(bad) if "thm" in r)
decl["levelParams"] = [next(r["in"] for r in bad if "in" in r)] * 2
check("duplicate universe parameters", bad, False)

# Distinct Lean names can print alike. Sparse ids and strings containing dots
# must also survive import with their components intact.
names = [
    records[0],
    {"in": 101, "str": {"pre": 0, "str": "7"}},
    {"in": 502, "num": {"pre": 0, "i": 7}},
    {"in": 607, "str": {"pre": 0, "str": "A.B"}},
    {"in": 608, "str": {"pre": 0, "str": "A"}},
    {"in": 609, "str": {"pre": 608, "str": "B"}},
    {"il": 99, "succ": 0},
    {"ie": 11, "sort": 0},
    {"ie": 27, "sort": 99},
]
for name in (101, 502, 607, 609):
    names.append({"def": {"name": name, "levelParams": [], "type": 27,
                          "value": 11, "hints": "opaque", "safety": "safe", "all": [name]}})
check("sparse ids, numeric names, and name component boundaries", names, True)

quotients = [json.loads(line) for line in (HERE / "QuotImport.ndjson").read_text().splitlines()]
check("quotients: all four lift specializations, induction, computation, and sound axiom", quotients, True)
quot_prop = next(r["ie"] for r in quotients if r.get("sort") == 0)
for kind in ("type", "ctor", "lift", "ind"):
    bad = copy.deepcopy(quotients)
    primitive = next(r["quot"] for r in bad if r.get("quot", {}).get("kind") == kind)
    primitive["type"] = quot_prop
    check(f"forged quotient {kind} signature", bad, False)

bad = copy.deepcopy(quotients)
primitive = next(r["quot"] for r in bad if "quot" in r)
primitive["levelParams"] = []
check("quotient universe arity", bad, False)

bad = copy.deepcopy(quotients)
primitive = next(r["quot"] for r in bad if "quot" in r)
primitive["kind"] = "unknown"
check("unknown quotient primitive", bad, False)

bad = copy.deepcopy(quotients)
bad.append(next(r for r in bad if "quot" in r))
check("duplicate quotient primitive", bad, False)

# The target wrapper must not create a new source projection operation.
bad = copy.deepcopy(quotients)
lift_name = next(r["in"] for r in bad if r.get("str", {}).get("str") == "liftTypeType")
quot_name = next(r["quot"]["name"] for r in bad if r.get("quot", {}).get("kind") == "type")
index = next(i for i, r in enumerate(bad) if r.get("def", {}).get("name") == lift_name)
definition = bad[index]["def"]
lam = copy.deepcopy(next(r["lam"] for r in bad if r.get("ie") == definition["value"]))
bound = next(r["ie"] for r in bad[:index] if r.get("bvar") == 0)
fresh = max(r["ie"] for r in bad if "ie" in r) + 100
lam["body"] = fresh
bad[index:index] = [{"ie": fresh, "proj": {"typeName": quot_name, "idx": 0, "struct": bound}},
                    {"ie": fresh + 1, "lam": lam}]
definition["value"] = fresh + 1
check("source terms cannot project a quotient representative", bad, False)

# Lean applies projections like any other head: `fun (p : PProd (Nat -> Nat) PUnit) a => p.1 a`.
applied = [json.loads(line) for line in (HERE / "AppliedProjection.ndjson").read_text().splitlines()]
check("applied projections", applied, True)
bad = copy.deepcopy(applied)
next(r["proj"] for r in reversed(bad) if "proj" in r)["idx"] = 1
check("an applied projection must yield a function", bad, False)

# A Type structure whose fields are all proofs has eta, as in Lean:
# `structure PR : Type where p : True; q : 1 = 1` with `x = PR.mk y.p y.q := rfl`.
proof_record = [json.loads(line) for line in (HERE / "ProofRecordEta.ndjson").read_text().splitlines()]
check("eta for a structure of proofs", proof_record, True)

if args.tutorial:
    # 055 declares its constructor parameter as `id Type`, convertible to the
    # arity's `Type`. Replacing it by `Type 1` must be rejected even though the
    # constructor is read back with the arity's parameters.
    records = [json.loads(line) for line in
               (args.tutorial / "good" / "055_reduceCtorParam.mk.ndjson").read_text().splitlines()]
    exprs = {r["ie"]: r for r in records if "ie" in r}
    check("constructor parameters convertible to the arity's", records, True)
    bad = copy.deepcopy(records)
    ctor = next(r["inductive"]["ctors"][0] for r in bad if "inductive" in r)
    param = next(r for r in bad if r.get("ie") == ctor["type"])["forallE"]
    id_level = exprs[exprs[param["type"]]["app"]["fn"]]["app"]["arg"]
    param["type"] = id_level
    check("constructor parameter type differing from the arity's", bad, False)

    results = []
    for path in sorted(args.tutorial.glob("*/*.ndjson")):
        result = run(path)
        expected = 0 if path.parent.name == "good" else 1
        results.append((path.stem, path.parent.name, result.returncode, expected))
        if result.returncode != expected:
            detail = next((line for line in result.stderr.splitlines() if line.startswith("verdict:")), "")
            print(f"tutorial difference: {path.stem}: {result.returncode}, {detail}")
    print(f"Tutorial: {sum(r[2] == r[3] for r in results)}/{len(results)} agree with Lean's verdicts")
    print(f"Tutorial: {sum(r[1] == 'bad' and r[2] == 0 for r in results)} bad inputs accepted")
