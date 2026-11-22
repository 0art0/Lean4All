#!/usr/bin/env python3
"""Genuine UTF-8 literals, checked byte bridge, forged helpers and raw replay."""
import copy
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
import tempfile

# Match run.sh and the pipeline harness for deeply nested checked terms.
_, stack_limit = resource.getrlimit(resource.RLIMIT_STACK)
resource.setrlimit(resource.RLIMIT_STACK, (stack_limit, stack_limit))
HERE = Path(__file__).resolve().parent
CHECKER = Path(sys.argv[1] if len(sys.argv) > 1 else "pipeline/checker.exe").resolve()
TIMEOUT = int(os.environ.get("R4A_TIMEOUT", "120"))
BASE = [json.loads(line) for line in (HERE / "StringLiterals.ndjson").read_text().splitlines()]
NAMES = {0: ()}
for row in BASE:
    if "in" in row:
        tag = "str" if "str" in row else "num"
        node = row[tag]
        NAMES[row["in"]] = NAMES[node["pre"]] + (node.get("str", node.get("i")),)
IDS = {name: number for number, name in NAMES.items()}
DECLARATIONS = ("def", "thm", "theorem", "opaque", "axiom", "inductive", "quot")
COUNT = 0


def run(label, rows, expected, malformed=None):
    global COUNT
    with tempfile.TemporaryDirectory(prefix="string-literal-test-") as tmp:
        source, checked, replay = (Path(tmp) / name for name in ("input.ndjson", "checked.ndjson", "replay.ndjson"))
        content = "".join(json.dumps(row, ensure_ascii=False) + "\n" for row in rows).encode("utf-8")
        if malformed is not None:
            content = content.replace(b"__INVALID_UTF8__", malformed)
        source.write_bytes(content)
        result = subprocess.run([str(CHECKER), "--lean", str(source), str(checked)],
                                capture_output=True, text=True, timeout=TIMEOUT)
        if result.returncode != expected:
            raise AssertionError(f"{label}: expected {expected}, got {result.returncode}\n{result.stdout}\n{result.stderr}")
        if expected == 0:
            output = [json.loads(line) for line in checked.read_text().splitlines()]
            # The primitive carrier is reused by the bridge; kernel-visible
            # output keeps Lean's declared String and primitive-free model.
            assert not any("string" in row for row in output if "ie" in row), "escaped primitive registration"
            back = subprocess.run([str(CHECKER), str(checked), str(replay)], capture_output=True,
                                  text=True, timeout=TIMEOUT)
            assert back.returncode == 0, (label, "raw kernel replay", back.stdout, back.stderr)
        COUNT += 1
        print(f"PASS {label}", flush=True)
        return output if expected == 0 else []


def literal(value, helper=None):
    rows = copy.deepcopy(BASE)
    # Keep genuine dependencies but remove our assertions before replacing a
    # helper: positive controls must establish that the forged helper itself
    # remains well typed. Its literal bytes are checked independently.
    rows = [row for row in rows if not any(
        tag in row and isinstance(row[tag], dict) and
        NAMES.get(row[tag].get("name"), ())[:1] == ("PrimitiveStringImport",)
        for tag in DECLARATIONS)]
    fresh = max(row.get("ie", -1) for row in rows) + 1

    def emit(tag, data):
        nonlocal fresh
        number = fresh
        fresh += 1
        rows.append({"ie": number, tag: data})
        return number

    if helper:
        name, mode = helper
        definition = next(row["def"] for row in rows if "def" in row and NAMES[row["def"]["name"]] == name)
        body = next(row["lam"] for row in rows if row.get("ie") == definition["value"])
        if mode == "zero":
            argument = emit("natVal", "0")
            replacement = emit("app", {"fn": definition["value"], "arg": argument})
            if name == ("Char", "ofNatAux"):
                validity = emit("const", {"name": IDS[("Char", "ofNat", "_proof_2")], "us": []})
                replacement = emit("app", {"fn": replacement, "arg": validity})
                proof_binder = next(row["lam"] for row in rows if row.get("ie") == body["body"])
                replacement = emit("lam", {**proof_binder, "body": replacement})
        else:
            nil = emit("const", {"name": IDS[("List", "nil")], "us": [0]})
            char = emit("const", {"name": IDS[("Char",)], "us": []})
            argument = emit("app", {"fn": nil, "arg": char})
            replacement = emit("app", {"fn": definition["value"], "arg": argument})
        definition["value"] = emit("lam", {**body, "body": replacement})
    string_type = emit("const", {"name": IDS[("String",)], "us": []})
    string_value = emit("strVal", value)
    name = max(row.get("in", 0) for row in rows) + 1
    rows.append({"in": name, "str": {"pre": 0, "str": "checkedStringLiteral"}})
    rows.append({"def": {"name": name, "levelParams": [], "type": string_type,
                         "value": string_value, "hints": "opaque", "safety": "safe", "all": [name]}})
    bank = [row for row in rows if any(key in row for key in ("in", "il", "ie"))]
    declarations = [row for row in rows if any(key in row for key in DECLARATIONS)]
    header = [row for row in rows if not any(key in row for key in ("in", "il", "ie") + DECLARATIONS)]
    return header + bank + declarations


run("genuine literals, constructor equality and UTF-8 byte equation", BASE, 0)
for label, text in [("empty", ""), ("ASCII", "Lean"), ("embedded NUL", "a\x00b"),
                    ("Unicode", "\u0080"), ("UTF-8 boundary", "\x7f\u0080")]:
    run(label, literal(text), 0)
run("forged Char.ofNatAux fails nonzero bytes", literal("Lean", (("Char", "ofNatAux"), "zero")), 1)
run("well-typed forged Char.ofNatAux produces actual NUL", literal("\x00", (("Char", "ofNatAux"), "zero")), 0)
run("forged UInt8.ofNat fails byte certificate", literal("Lean", (("UInt8", "ofNat"), "zero")), 1)
run("well-typed forged UInt8.ofNat produces actual zero byte", literal("\x00", (("UInt8", "ofNat"), "zero")), 0)
run("forged String.ofList fails nonempty bytes", literal("Lean", (("String", "ofList"), "empty")), 1)
run("well-typed forged String.ofList produces actual empty bytes", literal("", (("String", "ofList"), "empty")), 0)
wrong_bytes = copy.deepcopy(BASE)
# Reach the false byte-list equation directly; unequal String record eta is
# retained separately as a performance stress case below.
wrong_bytes = [row for row in wrong_bytes if not any(
    isinstance(row.get(tag), dict) and
    NAMES.get(row[tag].get("name")) == ("PrimitiveStringImport", "unicode_equation")
    for tag in DECLARATIONS)]
next(row for row in wrong_bytes if row.get("strVal") == "\u0080")["strVal"] = "\x7f"
run("wrong literal contradicts exported UTF-8 byte equation", wrong_bytes, 1)
for label, data in [("overlong UTF-8", b"\xc0\x80"), ("surrogate UTF-8", b"\xed\xa0\x80"),
                    ("truncated UTF-8", b"\xf0\x9f\x8e"), ("out-of-range UTF-8", b"\xf4\x90\x80\x80")]:
    run(label, literal("__INVALID_UTF8__"), 1, data)

# Exercise all UTF-8 widths and actual imported constructor/byte equations.
run("mixed Unicode code points", literal("λ∃∀🎉"), 0)
high_unicode = [json.loads(line) for line in
    (HERE / "StringLiteralsStress.ndjson").read_text().splitlines()]
run("genuine high Unicode equations", high_unicode, 0)
wrong_high_bytes = copy.deepcopy(high_unicode)
# Alter only the exported byte equation's final byte, preserving the genuine
# string and constructor equality (U+1F389 encodes with final byte 137).
next(row for row in wrong_high_bytes if row.get("natVal") == "137")["natVal"] = "136"
run("wrong mixed Unicode byte equation", wrong_high_bytes, 1)
run("high scalar boundaries", literal("\ud7ff\ue000\uffff\U00010000\U0010ffff"), 0)
run("String arguments under an expensive shared head", [json.loads(line) for line in
    (HERE / "StringRouting.ndjson").read_text().splitlines()], 0)

run("genuine LCNF nested mutual/string closure", [json.loads(line) for line in
    (HERE / "LCNFStringClosure.ndjson").read_text().splitlines()], 0)

wrong = copy.deepcopy(BASE)
next(row for row in wrong if row.get("strVal") == "Lean")["strVal"] = "Leam"
run("unequal String record constructor equation", wrong, 1)
ordinary_characters = [json.loads(line) for line in
    (HERE / "StringCharacterStress.ndjson").read_text().splitlines()]
run("ordinary character-literal constructor equations", ordinary_characters, 0)
wrong_character = copy.deepcopy(ordinary_characters)
next(row for row in wrong_character if row.get("natVal") == "955")["natVal"] = "956"
run("wrong ordinary Unicode character equation", wrong_character, 1)
boundaries = [json.loads(line) for line in
    (HERE / "CharOfNatBoundaries.ndjson").read_text().splitlines()]
run("ordinary Char.ofNat scalar boundaries and huge invalid input", boundaries, 0)

# A name hint must not turn a forged, well-typed Char.ofNat into the genuine
# function. Replace its conditional body by its existing closed zero branch.
zero_character = copy.deepcopy(boundaries)
character_names = {0: ()}
for row in zero_character:
    if "in" in row:
        part = row.get("str", row.get("num"))
        character_names[row["in"]] = character_names[part["pre"]] + (
            part.get("str", str(part.get("i"))),)
expressions = {row["ie"]: row for row in zero_character if "ie" in row}
character = next(row["def"] for row in zero_character if "def" in row and
                 character_names[row["def"]["name"]] == ("Char", "ofNat"))
function = expressions[character["value"]]["lam"]
conditional = expressions[function["body"]]["app"]
function["body"] = expressions[conditional["arg"]]["lam"]["body"]
run("forged Char.ofNat cannot satisfy nonzero equations", zero_character, 1)
zero_equations = {"zero", "firstSurrogate", "lastSurrogate", "aboveScalars", "wordBoundary", "huge"}
zero_character = [row for row in zero_character if not (
    "thm" in row and character_names[row["thm"]["name"]][:1] == ("CharOfNatBoundaries",) and
    character_names[row["thm"]["name"]][-1] not in zero_equations)]
run("forged Char.ofNat retains its actual zero behavior", zero_character, 0)

# Cross several block boundaries, including multibyte scalar boundaries.
block_output = run("checked byte blocks across Unicode boundaries",
                   literal("0123456789abcde" + "λ" + "0123456789abcd" + "🎉"), 0)
raw_names = {row["in"]: row for row in block_output if "in" in row}
def name_parts(n):
    if n == 0:
        return ()
    row = raw_names[n]
    kind = "str" if "str" in row else "num"
    part = row[kind]
    return name_parts(part["pre"]) + (part["str"] if kind == "str" else str(part["i"]),)

# Modify only a retained block body; every dependency/type/certificate is kept.
# The replacement remains a list of naturals, so rejection checks byte fidelity.
block = next(row["rconst"] for row in block_output if "rconst" in row
             and "LeanDirectStringByteLists" in name_parts(row["rconst"]["name"]))
expressions = {row["ie"]: row for row in block_output if "ie" in row}
body = expressions[block["body"]]
head_application = expressions[body["app"]["fn"]]
head = expressions[head_application["app"]["arg"]]
assert "natLit" in head
next_expr = max(expressions) + 1
new_head = copy.deepcopy(head)
new_head["ie"] = next_expr
new_head["natLit"]["value"] = (new_head["natLit"]["value"] + 1) % 256
new_application = copy.deepcopy(head_application)
new_application["ie"] = next_expr + 1
new_application["app"]["arg"] = next_expr
new_body = copy.deepcopy(body)
new_body["ie"] = next_expr + 2
new_body["app"]["fn"] = next_expr + 1

def reject_block(label, replacement, new_expressions):
    global COUNT
    decl_tags = {"rconst", "rinductive", "rquot"}
    banks = [r for r in block_output if not (r.keys() & decl_tags)]
    declarations = copy.deepcopy([r for r in block_output if r.keys() & decl_tags])
    target = next(r["rconst"] for r in declarations if "rconst" in r
                  and r["rconst"]["name"] == block["name"])
    target["body"] = replacement
    with tempfile.TemporaryDirectory(prefix="string-block-forgery-") as tmp:
        source = Path(tmp) / "input.ndjson"
        source.write_text("".join(json.dumps(r, ensure_ascii=False) + "\n"
                                  for r in banks + new_expressions + declarations))
        p = subprocess.run([str(CHECKER), "--rocq", str(source)], capture_output=True,
                           text=True, timeout=TIMEOUT)
        assert p.returncode == 1, (label, p.returncode, p.stdout, p.stderr)
    COUNT += 1
    print(f"PASS {label}", flush=True)
reject_block("changed byte-block payload rejects original certificate", next_expr + 2,
             [new_head, new_application, new_body])
reject_block("ill-typed byte-block body is rejected", head["ie"], [])

print(f"all {COUNT} primitive-string bridge checks passed", flush=True)
