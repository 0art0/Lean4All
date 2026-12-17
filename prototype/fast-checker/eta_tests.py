"""Exercise typed record eta on two neutral terms."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile


FIXTURE = Path(__file__).resolve().parents[2] / "pipeline/fixtures/lean/VerifiedGcdWorkers.ndjson"


def example(data):
    # Reuse the exported prelude through PProd, True, Nat and Eq.refl.
    rows = []
    names = {0: ""}
    with FIXTURE.open() as stream:
        for line in stream:
            row = json.loads(line)
            if "in" in row:
                part = row.get("str", row.get("num"))
                name = str(part.get("str", part.get("i")))
                names[row["in"]] = (names[part["pre"]] + "." + name).lstrip(".")
            if "def" in row and names[row["def"]["name"]] == "Nat.gcd":
                break
            rows.append(row)
        else:
            raise ValueError("fixture does not define Nat.gcd")
    ids = {v: k for k, v in names.items()}
    one = next(r["il"] for r in rows if r.get("succ") == 0)
    index = max(r.get("ie", -1) for r in rows)

    def expr(**value):
        nonlocal index
        index += 1
        rows.append(dict(ie=index, **value))
        return index

    def const(name, *levels):
        return expr(const=dict(name=ids[name], us=levels))

    def apply(fn, *args):
        for arg in args:
            fn = expr(app=dict(fn=fn, arg=arg))
        return fn

    # Eq.refl x : x = y, where x and y are unrelated record variables.
    # PProd True True has only proofs. PProd True Nat also has a data field.
    record = apply(const("PProd", 0, one if data else 0), const("True"),
                   const("Nat" if data else "True"))
    x, y = expr(bvar=1), expr(bvar=0)
    goal = apply(const("Eq", one), record, x, y)
    proof = apply(const("Eq.refl", one), record, x)
    for _ in range(2):
        binder = dict(binderInfo="default", type=record, name=ids["x"])
        proof = expr(lam=dict(binder, body=proof))
        goal = expr(forallE=dict(binder, body=goal))
    name = max(names) + 1
    rows.append({"in": name, "str": {"pre": 0, "str": "EtaCheck"}})
    rows.append({"thm": dict(name=name, type=goal, value=proof, all=[name], levelParams=[])})
    return "".join(json.dumps(r, separators=(",", ":")) + "\n" for r in rows)


def main(checker):
    with tempfile.TemporaryDirectory() as work:
        source = Path(work) / "eta.ndjson"
        for data in (False, True):
            source.write_text(example(data))
            proc = subprocess.run(
                [checker, "--lean", "--template-first", source],
                capture_output=True, text=True, timeout=30,
            )
            expected = (1, "REJECT") if data else (0, "ACCEPT")
            if (proc.returncode, proc.stdout.strip()) != expected:
                raise RuntimeError(f"{data=} {proc.stdout} {proc.stderr}")
    print("Fast checker typed eta tests passed")


if __name__ == "__main__":
    main(sys.argv[1])
