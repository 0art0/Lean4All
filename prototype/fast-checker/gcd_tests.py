"""Check the GCD shortcut and its behavior with a different definition."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile


FIXTURE = Path(__file__).resolve().parents[2] / "pipeline/fixtures/lean/VerifiedGcdWorkers.ndjson"


def example(altered, expected):
    # Keep the exported dependencies and the original type of Nat.gcd.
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
    gcd = row["def"]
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

    nat = const("Nat")
    if altered:
        # Keep the name and signature, but return the first argument.
        body = expr(bvar=1)
        for _ in range(2):
            body = expr(lam=dict(binderInfo="default", body=body, type=nat, name=ids["x"]))
        gcd["value"] = body
    rows.append({"def": gcd})

    # GcdCheck : Nat.gcd 6 4 = expected := Eq.refl expected
    name = max(names) + 1
    rows.append({"in": name, "str": {"pre": 0, "str": "GcdCheck"}})
    lhs = apply(const("Nat.gcd"), expr(natVal="6"), expr(natVal="4"))
    rhs = expr(natVal=str(expected))
    goal = apply(const("Eq", one), nat, lhs, rhs)
    proof = apply(const("Eq.refl", one), nat, rhs)
    rows.append({"thm": dict(name=name, type=goal, value=proof, all=[name], levelParams=[])})
    return "".join(json.dumps(r, separators=(",", ":")) + "\n" for r in rows)


def main(checker):
    with tempfile.TemporaryDirectory() as work:
        source = Path(work) / "gcd.ndjson"
        for altered in (False, True):
            for value in (2, 6):
                source.write_text(example(altered, value))
                proc = subprocess.run(
                    [checker, "--lean", "--template-first", source],
                    capture_output=True, text=True, timeout=30,
                )
                expected = (0, "ACCEPT") if value == (6 if altered else 2) else (1, "REJECT")
                if (proc.returncode, proc.stdout.strip()) != expected:
                    raise RuntimeError(f"{altered=} {value=} {proc.stdout} {proc.stderr}")
    print("Fast checker GCD tests passed")


if __name__ == "__main__":
    main(sys.argv[1])
