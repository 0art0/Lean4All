"""Regression for a Lean index telescope exposed only by head reduction."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile


def example(indices, bad_arg):
    # Reuse the first block of the fixture, Eq (α : Sort u) (a : α).
    fixture = Path(__file__).resolve().parents[1] / "tools/lean-template-import/tests/ListFold.ndjson"
    rows = []
    with fixture.open() as stream:
        for line in stream:
            block = json.loads(line)
            if "inductive" in block:
                break
            rows.append(block)
    ty = block["inductive"]["types"][0]
    expr = {r["ie"]: r for r in rows if "ie" in r}
    first = expr[ty["type"]]["forallE"]
    second = expr[first["body"]]["forallE"]
    index = expr[second["body"]]["forallE"]
    assert expr[index["type"]]["bvar"] == 1
    bound = {r["bvar"]: i for i, r in expr.items() if "bvar" in r}

    def add(**node):
        i = len(expr)
        assert i not in expr
        expr[i] = dict(ie=i, **node)
        rows.append(expr[i])
        return i

    # Replace the last binder by (fun _ : α => α → Prop) a.
    body = add(forallE=dict(index, type=bound[2]))
    fn = add(lam=dict(index, body=body))
    # Using α itself as an inhabitant of α is ill-typed even though
    # reducing the lambda discards this argument.
    hidden = add(app=dict(fn=fn, arg=bound[1 if bad_arg else 0]))
    ty["type"] = add(forallE=dict(first, body=add(forallE=dict(second, body=hidden))))
    ty["numIndices"] = indices
    return rows + [block]


def main(checker):
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "hidden.ndjson"
        for indices, bad_arg in ((1, False), (2, False), (1, True)):
            path.write_text("".join(json.dumps(r) + "\n" for r in example(indices, bad_arg)))
            result = subprocess.run([checker, "--lean", "--template-first", path],
                                    capture_output=True, text=True, timeout=60)
            expected = (0, "ACCEPT") if indices == 1 and not bad_arg else (1, "REJECT")
            if (result.returncode, result.stdout.strip()) != expected or (
                indices == 2 and "inductive telescope length mismatch" not in result.stderr
            ):
                sys.exit(f"hidden arity with {indices} indices and bad_arg={bad_arg}\n{result.stdout}{result.stderr}")
    print("PASS hidden arity, wrong index count and ill-typed erased argument")


if __name__ == "__main__":
    main(sys.argv[1])
