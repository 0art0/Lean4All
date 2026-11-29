#!/usr/bin/env python3
"""Run checked-in Lean exports and adversarial mutations through pipeline/checker.exe.

Exit codes of the checker: 0 accept, 1 reject, 2 declined or parse error,
3 usage.  A crash, another exit code or a timeout (R4A_TIMEOUT seconds,
default 300) is a failure; the script exits with 1 if any check fails."""
import argparse
import copy
import json
import os
from pathlib import Path
import resource
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument("executable", type=Path, nargs="?",
                    default=HERE.parent.parent.parent / "pipeline" / "checker.exe",
                    help="the checker (default: pipeline/checker.exe)")
parser.add_argument("--tutorial", type=Path, help="Also report the arena tutorial results")
args = parser.parse_args()
executable = args.executable.resolve()
timeout = int(os.environ.get("R4A_TIMEOUT", "300"))
records = [json.loads(line) for line in (HERE / "DirectImport.ndjson").read_text().splitlines()]

# Allow the independent deeply nested expression controls to use the
# available stack. Natural literals themselves remain compact.
_, hard = resource.getrlimit(resource.RLIMIT_STACK)
resource.setrlimit(resource.RLIMIT_STACK, (hard, hard))

failures = []


class Failure(Exception):
    pass


def run(path, *flags, output=None):
    command = [str(executable), "--bisect", *flags, str(path)]
    if output is not None:
        command.append(str(output))
    try:
        result = subprocess.run(command, capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        raise Failure(f"timeout after {timeout}s on {path}")
    if result.returncode not in (0, 1, 2):
        raise Failure(f"checker crashed ({result.returncode}) on {path}: {result.stderr}")
    if not result.stdout.strip():
        raise Failure(f"no verdict on {path}: {result.stderr}")
    return result


def write(path, data):
    path.write_text("".join(json.dumps(record) + "\n" for record in data))


def report(label, error):
    if error is None:
        print(f"PASS {label}")
    else:
        failures.append(label)
        print(f"FAIL {label}: {error}")


def check(label, data, accepted, flags=(), code=None):
    """accepted: whether exit code 0 is expected; code: the exact exit code."""
    try:
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "input.ndjson"
            write(path, data)
            result = run(path, *flags)
            ok = (result.returncode == 0) == accepted and code in (None, result.returncode)
            error = None if ok else (
                f"unexpected verdict {result.returncode}\n{result.stdout}{result.stderr}")
    except Failure as e:
        error = str(e)
    report(label, error)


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
def defs(ids):
    return names + [{"def": {"name": name, "levelParams": [], "type": 27, "value": 11, "hints": "opaque",
                             "safety": "safe", "all": [name]}} for name in ids]
check("sparse ids, numeric names, and name component boundaries", defs((502, 609)), True)
# With "7" next to 7 and "A.B" next to A.B, the translation keeps the four
# names apart and the checker accepts; the Lean normal form compares names
# by their rendering and identifies them, so the input is not admissible,
# a documented false negative (export/FORMAT.md 15).
check("names that render alike are kept apart by the checker, identified by the round trip",
      defs((101, 502, 607, 609)), True, code=0)

# Quot.sound is an ordinary axiom (TO_REVIEW 1.10, 1.11): an export declaring
# it is accepted, with any type, and a theorem of its statement needs a proof.
with_sound = [json.loads(line) for line in (HERE / "QuotImport.ndjson").read_text().splitlines()]
check("an export declaring Quot.sound is accepted", with_sound, True)
bad = copy.deepcopy(with_sound)
sound = next(r["axiom"] for r in bad if "axiom" in r)
sound["type"] = next(r["ie"] for r in bad if r.get("sort") == 0)
check("with Quot.sound of type Prop the theorems using it are rejected", bad, False, code=1)
bad = copy.deepcopy(with_sound)
index = next(i for i, r in enumerate(bad) if "axiom" in r)
sound = bad[index]["axiom"]
bad[index] = {"thm": {"all": [sound["name"]], "levelParams": sound["levelParams"],
                      "name": sound["name"], "type": sound["type"],
                      "value": next(r["ie"] for r in bad if r.get("sort") == 0)}}
check("Quot.sound as a theorem needs a proof", bad, False, code=1)
bad = [r for r in with_sound if "axiom" not in r]
check("a reference to an undeclared Quot.sound is declined", bad, False, code=2)

# QuotNoSound.ndjson is QuotImport.ndjson without the two theorems that use
# Quot.sound (its first 447 lines, what lean4export writes for the other roots).
quotients = [json.loads(line) for line in (HERE / "QuotNoSound.ndjson").read_text().splitlines()]
check("quotients: all four lift specializations, induction, computation", quotients, True)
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
# Not accepted: a parse error (2) here, a rejection (1) by the old OCaml importer.
check("unknown quotient primitive", bad, False)

bad = copy.deepcopy(quotients)
bad.append(next(r for r in bad if "quot" in r))
check("duplicate quotient primitive", bad, False)

# The quotient primitives must not create a new source projection operation.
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

# A higher-order inductive head is eta-expanded by constructor elaboration.
# Primitive projection metadata must use the same view (FreeM.Interprets regression).
eta_projection = [json.loads(line) for line in (HERE / "EtaProjection.ndjson").read_text().splitlines()]
check("projection metadata follows higher-order constructor elaboration", eta_projection, True)
eta_raw = [json.loads(line) for line in (HERE / "EtaProjection.raw.ndjson").read_text().splitlines()]
check("raw projection metadata follows higher-order constructor elaboration", eta_raw, True)
for label, mutate in [
    ("wrong projection type", lambda b: b["projs"][0].update(type=1)),
    ("wrong projection name", lambda b: b["projs"][0].update(name="wrong")),
    ("wrong projection relevance", lambda b: b["projs"][0].update(relevance="relevant")),
    ("extra projection", lambda b: b["projs"].append(copy.deepcopy(b["projs"][0]))),
]:
    bad = copy.deepcopy(eta_raw)
    body = next(r["rinductive"]["bodies"][0] for r in reversed(bad) if "rinductive" in r)
    mutate(body)
    check("eta projection repair still rejects " + label, bad, False, code=1)
bad = copy.deepcopy(eta_raw)
next(r["rinductive"] for r in reversed(bad) if "rinductive" in r)["finite"] = "finite"
check("eta projection repair still requires record finiteness", bad, False, code=1)


# Binary literals stay compact through import, checking and reporting;
# their values may exceed the old successor-chain limit.
nat_base = [
    records[0],
    {"in": 1, "str": {"pre": 0, "str": "Nat"}}, {"in": 2, "str": {"pre": 1, "str": "zero"}},
    {"in": 3, "str": {"pre": 1, "str": "succ"}}, {"in": 4, "str": {"pre": 0, "str": "n"}},
    {"in": 5, "str": {"pre": 0, "str": "five"}},
    {"il": 1, "succ": 0},
    {"ie": 0, "sort": 1}, {"ie": 1, "const": {"name": 1, "us": []}},
    {"ie": 2, "forallE": {"name": 4, "type": 1, "body": 1, "binderInfo": "default"}},
    {"inductive": {
        "types": [{"name": 1, "levelParams": [], "type": 0, "numParams": 0, "numIndices": 0,
                   "all": [1], "ctors": [2, 3], "numNested": 0, "isRec": True,
                   "isUnsafe": False, "isReflexive": False}],
        "ctors": [{"name": 2, "levelParams": [], "type": 1, "induct": 1, "cidx": 0,
                   "numParams": 0, "numFields": 0, "isUnsafe": False},
                  {"name": 3, "levelParams": [], "type": 2, "induct": 1, "cidx": 1,
                   "numParams": 0, "numFields": 1, "isUnsafe": False}],
        "recs": []}},
]


def nat_literal(value):
    return nat_base + [{"ie": 3, "natVal": value},
                       {"def": {"name": 5, "levelParams": [], "type": 1, "value": 3,
                                "hints": "opaque", "safety": "safe", "all": [5]}}]


check("natVal 3000 remains compact", nat_literal("3000"), True)
check("natVal 100001 remains compact", nat_literal("100001"), True)
check("natVal 2^4096 remains compact", nat_literal(str(1 << 4096)), True)
check("malformed natVal is declined", nat_literal("12x"), False, code=2)

# Dialects.  A Lean export under --rocq, a rocq4all file under --lean, and a
# rocq4all file whose meta line lacks format.dialect (read as a Lean export,
# which it is not) are not accepted (2).
check("DirectImport.ndjson under --rocq", records, False, flags=("--rocq",), code=2)
check("QuotNoSound.ndjson under --rocq", quotients, False, flags=("--rocq",), code=2)
with tempfile.TemporaryDirectory() as directory:
    output = Path(directory) / "output.ndjson"
    try:
        result = run(HERE / "DirectImport.ndjson", output=output)
        rocq = [json.loads(line) for line in output.read_text().splitlines()]
        error = None if result.returncode == 0 and "dialect" in rocq[0]["meta"]["format"] else (
            f"no rocq4all output ({result.returncode})")
    except (Failure, OSError, ValueError, KeyError) as e:
        rocq, error = None, str(e)
    report("the output of DirectImport.ndjson is of the rocq4all dialect", error)
if rocq is not None:
    check("the rocq4all output re-checks", rocq, True, code=0)
    check("the rocq4all output re-checks under --rocq", rocq, True, flags=("--rocq",), code=0)
    check("the rocq4all output under --lean", rocq, False, flags=("--lean",), code=2)
    no_dialect = copy.deepcopy(rocq)
    del no_dialect[0]["meta"]["format"]["dialect"]
    check("a rocq4all file without format.dialect", no_dialect, False, code=2)

# --reprint gives lean4export's own files back byte for byte.
for fixture in ("DirectImport.ndjson", "QuotImport.ndjson", "QuotNoSound.ndjson"):
    with tempfile.TemporaryDirectory() as directory:
        output = Path(directory) / "reprint.ndjson"
        try:
            result = subprocess.run([str(executable), "--reprint", str(HERE / fixture), str(output)],
                                    capture_output=True, text=True, timeout=timeout)
            same = result.returncode == 0 and output.read_bytes() == (HERE / fixture).read_bytes()
            error = None if same else f"reprint differs ({result.returncode})"
        except (subprocess.TimeoutExpired, OSError) as e:
            error = str(e)
        report(f"--reprint of {fixture} is byte-identical", error)

# --back writes the Lean file that the round-trip check compared: it is
# accepted, its own --back is identical, and it reprints to itself.
for fixture in ("DirectImport.ndjson", "QuotNoSound.ndjson"):
    with tempfile.TemporaryDirectory() as directory:
        back, back2 = Path(directory) / "back.ndjson", Path(directory) / "back2.ndjson"
        reprinted = Path(directory) / "reprint.ndjson"
        try:
            first = subprocess.run([str(executable), "--back", str(back), str(HERE / fixture)],
                                   capture_output=True, text=True, timeout=timeout)
            second = subprocess.run([str(executable), "--back", str(back2), str(back)],
                                    capture_output=True, text=True, timeout=timeout)
            again = subprocess.run([str(executable), "--reprint", str(back), str(reprinted)],
                                   capture_output=True, text=True, timeout=timeout)
            ok = (first.stdout.strip() == "ACCEPT" and second.stdout.strip() == "ACCEPT"
                  and back.read_bytes() == back2.read_bytes() and again.returncode == 0
                  and reprinted.read_bytes() == back.read_bytes())
            error = None if ok else f"--back: {first.stdout.strip()}, {second.stdout.strip()}"
        except (subprocess.TimeoutExpired, OSError) as e:
            error = str(e)
        report(f"--back of {fixture} is an accepted fixpoint", error)

# A theorem renamed to the one-component name "Chain.next", which renders as
# the constructor Chain.next: the checker accepts, the round trip does not
# (the Lean normal form identifies names that render alike).
clash = copy.deepcopy(records)
next_id = max(r["in"] for r in clash if "in" in r) + 1
clash.insert(next(i for i, r in enumerate(clash) if "in" not in r and "meta" not in r),
             {"in": next_id, "str": {"pre": 0, "str": "Chain.next"}})
theorem = next(r["thm"] for r in reversed(clash) if "thm" in r)
theorem["name"] = next_id
theorem["all"] = [next_id]
try:
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "input.ndjson"
        write(path, clash)
        result = run(path, "--explain")
        ok = (result.returncode == 0 and result.stdout.strip() == "ACCEPT"
              and result.stderr.startswith("not admissible:")
              and "First differing declaration" in result.stderr)
        error = None if ok else f"unexpected verdict {result.returncode}\n{result.stdout}{result.stderr}"
except Failure as e:
    error = str(e)
report("names that render alike are accepted, not admissible", error)

# Genuine Lean exports exercise record helpers, recursive List helpers,
# repeated nesting, indexed containers and universe-polymorphic parameters.
nested = [json.loads(line) for line in
          (HERE.parents[2] / "pipeline/fixtures/lean/NestedPipeline.ndjson").read_text().splitlines()]
check("nested eliminators and eight constructor computation proofs", nested, True)

def nested_group(data):
    return next(r["inductive"] for r in data
                if "inductive" in r and r["inductive"]["types"][0]["numNested"] > 0)

bad = copy.deepcopy(nested)
ordinary = next(r["inductive"] for r in bad if "inductive" in r and r["inductive"]["types"][0]["numNested"] == 0)
ordinary["recs"][0]["numMotives"] += 1
check("ordinary recursor metadata still checked beside nested groups", bad, False, code=1)
bad = copy.deepcopy(nested)
nested_group(bad)["recs"].pop()
check("incomplete nested recursor group", bad, False, code=1)
bad = copy.deepcopy(nested)
nested_group(bad)["recs"][0]["numMotives"] += 1
check("inconsistent nested motive count", bad, False, code=1)
bad = copy.deepcopy(nested)
nested_group(bad)["recs"][0]["name"] = nested_group(bad)["recs"][1]["name"]
check("duplicate nested recursor name", bad, False, code=1)
bad = copy.deepcopy(nested)
nested_group(bad)["recs"][0]["rules"][0]["nfields"] += 1
check("wrong nested recursor field count", bad, False, code=1)
bad = copy.deepcopy(nested)
ng = nested_group(bad)
ng["recs"][0]["rules"][0]["ctor"] = ng["ctors"][0]["name"]
check("nested helper rule for the wrong constructor", bad, False, code=1)
bad = copy.deepcopy(nested)
nested_group(bad)["recs"][0]["rules"][0]["rhs"] = next(r["ie"] for r in bad if r.get("sort") == 0)
check("ill-typed nested helper rule", bad, False)
# Every claimed reduction is independently checked; changing only its proof
# must fail, even though all inductives and recursor definitions are valid.
for j, theorem in enumerate(r["thm"] for r in nested if "thm" in r):
    bad = copy.deepcopy(nested)
    thm = next(r["thm"] for r in bad if "thm" in r and r["thm"]["name"] == theorem["name"])
    thm["value"] = next(r["ie"] for r in bad if r.get("sort") == 0)
    check(f"wrong nested computation proof {j + 1}", bad, False, code=1)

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
        try:
            result = run(path)
            code = result.returncode
            detail = next((line for line in result.stderr.splitlines()
                           if line.startswith(("rejected:", "declined:"))), result.stdout.strip())
        except Failure as e:
            code, detail = None, str(e)
            failures.append(f"tutorial {path.stem}")
        expected = 0 if path.parent.name == "good" else 1
        results.append((path.stem, path.parent.name, code, expected))
        if code != expected:
            print(f"tutorial difference: {path.stem}: {code}, {detail}")
    print(f"Tutorial: {sum(r[2] == r[3] for r in results)}/{len(results)} agree with Lean's verdicts")
    print(f"Tutorial: {sum(r[1] == 'bad' and r[2] == 0 for r in results)} bad inputs accepted")

if failures:
    print(f"{len(failures)} failures: {', '.join(failures)}")
    raise SystemExit(1)
print("all checks passed")
