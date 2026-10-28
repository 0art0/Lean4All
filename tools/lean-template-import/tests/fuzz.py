#!/usr/bin/env python3
"""Random well-referenced mutations of the Lean fixtures, run through the
checker alone.  Every run must end with exit code 0, 1 or 2 within
R4A_TIMEOUT seconds (default 120): no crash, no other exit code, no timeout.
The seed is fixed, so a run is reproducible.

    python3 -I fuzz.py [CHECKER] [--count N] [--seed S] [--keep DIR]

The mutations are those of the differential run of the port against the
old OCaml importer (README.md): an id field of a record is replaced by an
earlier id of the right table, a number is shifted, a boolean flipped.  The
verdicts were compared with upstream's there; here the absence of crashes
is checked, the verdict counts are printed, and on an accepted mutant that
is admissible (LeanAdmissible: its round trip is proved) the comparison of
normal forms that --explain runs must agree.  The sources are admissible,
so that their mutants often are: the exports DirectImport, QuotNoSound,
AppliedProjection and ProofRecordEta and nine crafted fixtures
(pipeline/fixtures/lean/crafted: constants, a constant at the sort mask 2,
an inductive type without recursor, inductive types with recursors,
constructor types the view eta-expands, inductive types with parameters, a
constructor parameter certificate, a projection in either form, the
quotient primitives)."""
import argparse
import copy
import json
import os
from pathlib import Path
import random
import resource
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument("executable", type=Path, nargs="?",
                    default=HERE.parent.parent.parent / "pipeline" / "checker.exe")
parser.add_argument("--count", type=int, default=300, help="mutations per fixture (default 300)")
parser.add_argument("--seed", type=int, default=2026, help="random seed (default 2026)")
parser.add_argument("--keep", type=Path, help="keep failing inputs in this directory")
args = parser.parse_args()
executable = args.executable.resolve()
timeout = int(os.environ.get("R4A_TIMEOUT", "120"))
_, hard = resource.getrlimit(resource.RLIMIT_STACK)
resource.setrlimit(resource.RLIMIT_STACK, (hard, hard))

def earlier(records, table, upto):
    ids = [r[table] for r in records[:upto] if table in r]
    if table in ("in", "il"): ids.append(0)
    return ids

def mutate(rng, recs):
    i = rng.randrange(1, len(recs))
    r = recs[i]
    kind = rng.random()
    def pick(table):
        ids = earlier(recs, table, i)
        return rng.choice(ids) if ids else None
    if "ie" in r:
        tag = next(k for k in r if k != "ie")
        p = r[tag]
        if tag == "app": p[rng.choice(["fn", "arg"])] = pick("ie")
        elif tag in ("lam", "forallE"): p[rng.choice(["type", "body", "name"])] = pick("ie") if rng.random() < .8 else pick("in")
        elif tag == "letE": p[rng.choice(["type", "body", "value"])] = pick("ie")
        elif tag == "sort": r["sort"] = pick("il")
        elif tag == "bvar": r["bvar"] = max(0, r["bvar"] + rng.choice([-1, 1, 2]))
        elif tag == "const":
            if rng.random() < .5 and p["us"]: p["us"][rng.randrange(len(p["us"]))] = pick("il")
            elif rng.random() < .5: p["us"] = p["us"] + [pick("il")] if rng.random() < .5 else p["us"][1:]
            else: p["name"] = pick("in")
        elif tag == "proj": p[rng.choice(["idx", "struct"])] = rng.randrange(3) if rng.random() < .5 else pick("ie")
        else: return None
    elif "il" in r:
        tag = next(k for k in r if k != "il")
        if tag == "succ": r["succ"] = pick("il")
        elif tag in ("max", "imax"): r[tag][rng.randrange(2)] = pick("il")
        elif tag == "param": r["param"] = pick("in")
    elif "in" in r:
        return None
    else:
        tag = next(iter(r)); p = r[tag]
        if tag in ("def", "thm", "opaque", "axiom"):
            f = rng.choice(["type", "value", "levelParams"] if tag != "axiom" else ["type", "levelParams"])
            if f == "levelParams": p[f] = p[f][1:] if rng.random() < .5 and p[f] else p[f] + [pick("in")]
            else: p[f] = pick("ie")
        elif tag == "quot":
            f = rng.choice(["type", "levelParams"])
            if f == "levelParams": p[f] = p[f][1:] if rng.random() < .5 and p[f] else p[f] + [pick("in")]
            else: p[f] = pick("ie")
        elif tag == "inductive":
            sub = rng.choice(["types", "ctors", "recs"])
            if not p[sub]: return None
            q = rng.choice(p[sub])
            if sub == "recs" and rng.random() < .4 and q["rules"]:
                rule = rng.choice(q["rules"])
                f = rng.choice(["rhs", "nfields", "ctor"])
                rule[f] = pick("ie") if f == "rhs" else (max(0, rule[f] + rng.choice([-1, 1])) if f == "nfields" else pick("in"))
            else:
                ints = [k for k in q if isinstance(q[k], int) and not isinstance(q[k], bool) and k not in ("name", "type", "induct")]
                f = rng.choice(["type"] + ints + (["isRec"] if "isRec" in q else []))
                if f == "type": q[f] = pick("ie")
                elif f == "isRec": q[f] = not q[f]
                else: q[f] = max(0, q[f] + rng.choice([-1, 1]))
        else: return None
    return recs


failures = 0
CRAFTED = HERE.parent.parent.parent / "pipeline" / "fixtures" / "lean" / "crafted"
admissible_checked = 0
for index, source in enumerate((HERE / "DirectImport.ndjson", HERE / "QuotNoSound.ndjson",
                                CRAFTED / "consts_admissible.ndjson", CRAFTED / "no_recs_nonrec.ndjson",
                                CRAFTED / "recs_admissible.ndjson", CRAFTED / "ctor_bare_head.ndjson",
                                CRAFTED / "recursors.ndjson", CRAFTED / "ctor_param_conv.ndjson",
                                HERE / "AppliedProjection.ndjson", HERE / "ProofRecordEta.ndjson",
                                CRAFTED / "record_dep_proj.ndjson", CRAFTED / "imax_mask.ndjson",
                                CRAFTED / "quot_primitives.ndjson")):
    fixture = source.name
    rng = random.Random(args.seed * 2 + index)
    records = [json.loads(line) for line in source.read_text().splitlines()]
    stats = {}
    for k in range(args.count):
        recs = None
        while recs is None:
            recs = mutate(rng, copy.deepcopy(records))
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "mutation.ndjson"
            path.write_text("".join(json.dumps(r) + "\n" for r in recs))
            try:
                result = subprocess.run([str(executable), "--explain", str(path)], capture_output=True,
                                        text=True, timeout=timeout)
                verdict = (result.stdout.strip() or "no verdict") + f" ({result.returncode})"
                bad = result.returncode not in (0, 1, 2) or not result.stdout.strip()
                if result.stdout.strip() == "ACCEPT" and result.stderr.startswith("admissible:"):
                    admissible_checked += 1
                    if "\nagrees:" not in result.stderr:
                        bad, verdict = True, "admissible ACCEPT whose normal forms differ"
            except subprocess.TimeoutExpired:
                verdict, bad = "TIMEOUT", True
            stats[verdict] = stats.get(verdict, 0) + 1
            if bad:
                failures += 1
                print(f"FAIL {fixture} mutation {k}: {verdict}")
                if args.keep:
                    args.keep.mkdir(parents=True, exist_ok=True)
                    (args.keep / f"fail_{args.seed}_{index}_{k}.ndjson").write_text(path.read_text())
    print(f"{fixture}: " + ", ".join(f"{v}: {n}" for v, n in sorted(stats.items())))
print(f"admissible accepted mutants, round trip checked: {admissible_checked}")
print(f"failures: {failures}")
raise SystemExit(1 if failures else 0)
