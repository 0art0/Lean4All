#!/usr/bin/env python3
"""Compile and check sort specialization and quotation compatibility regressions."""
import argparse
import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import tempfile

from selfcheck import CASES


def check_definition_replay(directory, env, switch, timeout, checker=None):
    fixture = "DefinitionReplayFixture"
    (directory / (fixture + ".v")).write_text(
        "Monomorphic Universe replay_upper.\n"
        "Polymorphic Definition bounded@{u | u < replay_upper} := Type@{u}.\n"
        "Lemma opaque_proof : True. Proof. pose (P := False : Type). exact I. Qed.\n"
        "Lemma opaque_dependency : True. Proof. exact I. Qed.\n"
        "Lemma opaque_with_dependency : True. Proof. exact opaque_dependency. Qed.\n"
        "Lemma transparent_proof : True. Proof. pose (P := False : Type). exact I. Defined.\n"
        "From Stdlib Require Import FMapAVL OrderedTypeEx.\n"
        "Module ReplayMap := FMapAVL.Make Nat_as_OT.\n"
        "Definition tree_valid {A} (tree : ReplayMap.Raw.tree A) : Prop :=\n"
        "  ReplayMap.Raw.bst tree.\n"
        "Definition nat_relation := nat -> nat -> Prop.\n"
        "Inductive aliased_arity : nat_relation := alias_refl n : aliased_arity n n.\n"
        "From Corelib Require Import PrimFloat.\n"
        "From Corelib Require Import PrimInt63 PrimString.\n"
        "Definition uint63_max := 9223372036854775807%uint63.\n"
        'Definition native_string := "abc"%pstring.\n'
    )
    roots = ("bounded", "opaque_proof", "transparent_proof", "tree_valid",
             "aliased_arity", "ReplayMap.add", "uint63_max", "native_string")
    (directory / "DefinitionReplay.v").write_text(
        'Declare ML Module "metalean-arena.plugin".\n'
        f"Require {fixture}.\n" +
        "".join(f'MetaLean Quote Definitions "{fixture}" Only "{fixture}.{root}" '
                f'To "{root}.ndjson".\n' for root in roots) +
        "".join(f'MetaLean Quote Definitions "{fixture}" Only "{fixture}.{root}" '
                f'Including Proof To "{root}_included.ndjson".\n'
                for root in ("opaque_proof", "opaque_with_dependency")) +
        'MetaLean Quote Definitions "Corelib.Floats.PrimFloat" Only '
        '"Corelib.Floats.PrimFloat.zero" To "float_zero.ndjson".\n'
    )
    command = ["opam", "exec", "--switch=" + switch, "--", "rocq", "compile"]
    for source in (fixture + ".v", "DefinitionReplay.v"):
        subprocess.run(command + [source], cwd=directory, env=env, check=True, timeout=timeout)
    exports = {root: [json.loads(row) for row in (directory / (root + ".ndjson"))
                     .read_text().splitlines()] for root in (
                         *roots, "float_zero", "opaque_proof_included",
                         "opaque_with_dependency_included")}
    bounded = exports["bounded"]
    header = next(record["univs"] for record in bounded if "univs" in record)
    constraints = bounded[-1]["rconst"]["univs"]["poly"]["cstrs"]
    assert constraints and all(c["r"] in header["levels"] for c in constraints)
    assert exports["opaque_proof"][-1]["rconst"]["body"] is None
    assert isinstance(exports["opaque_proof_included"][-1]["rconst"]["body"], int)
    proof_closure = [record["rconst"] for record in
                     exports["opaque_with_dependency_included"] if "rconst" in record]
    assert len(proof_closure) == 2
    assert proof_closure[0]["body"] is None and isinstance(proof_closure[1]["body"], int)
    assert isinstance(exports["transparent_proof"][-1]["rconst"]["body"], int)
    zero = exports["float_zero"]
    body = zero[-1]["rconst"]["body"]
    assert next(r["floatLit"] for r in zero if r.get("ie") == body) == {"zero": False}
    for root, tag, payload in (("uint63_max", "uint63Lit", 2**63 - 1),
                               ("native_string", "primStringLit", [97, 98, 99])):
        export = exports[root]
        body = export[-1]["rconst"]["body"]
        assert next(r[tag] for r in export if r.get("ie") == body) == payload
    if checker is not None:
        for root, expected in (("bounded", 0), ("opaque_proof", 0),
                               ("opaque_proof_included", 1), ("opaque_with_dependency_included", 0),
                               ("transparent_proof", 1), ("tree_valid", 0),
                               ("aliased_arity", 0), ("ReplayMap.add", 0), ("float_zero", 0),
                               ("uint63_max", 0), ("native_string", 0)):
            result = subprocess.run(
                [str(checker), "--rocq", "--incremental", "--prop", root + ".ndjson"],
                cwd=directory, env=env, capture_output=True, text=True, timeout=timeout,
            )
            assert result.returncode == expected, (root, result.stdout, result.stderr)
    print("DefinitionReplay: selected proofs, universe constraints, inductive annotations, and native scalars verified")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plugin-lib", type=Path, required=True)
    parser.add_argument("--checker", type=lambda p: Path(p).resolve(),
                        help="also check definition replay with this extracted checker")
    parser.add_argument("--switch", default="rocq-dev")
    parser.add_argument("--timeout", type=float, default=60)
    args = parser.parse_args()
    if args.timeout <= 0:
        parser.error("--timeout must be positive")
    source = Path(__file__).resolve().parent / "tests"
    cases = [("MaxCaseWrongType", "rocq"), ("MaxCaseWrongStatement", "rocq"),
             ("MaxCaseOpaque", "rocq"), ("MaxCaseSelf", "rocq"),
             ("SortPoly", "rocq"), ("SortPolySProp", "sprop"),
             ("SortPolyConstraints", "rocq"), ("RecursiveAliases", "rocq"),
             ("ReflexiveTransports", "rocq"),
             ("PositiveInduction", "rocq"), ("PositiveInductionWrongType", "rocq"),
             ("PositiveInductionOpaque", "rocq"),
             ("IntegerInductionWrongType", "rocq"),
             ("NaturalInduction", "rocq"), ("NaturalInductionWrongType", "rocq"),
             ("NaturalBiInductionWrongType", "rocq"),
             ("NaturalStrongInductionWrongType", "rocq")]
    with tempfile.TemporaryDirectory(prefix="sort-specialization-") as directory:
        env = os.environ.copy()
        env["OCAMLPATH"] = os.pathsep.join(filter(None,
            [str(args.plugin_lib.resolve()), env.get("OCAMLPATH")]))
        env.update(METALEAN_CHECKER="nested", METALEAN_TRACE="1", METALEAN_BISECT="1")
        check_definition_replay(Path(directory), dict(env, METALEAN_SORT_MODE="rocq"),
                                args.switch, args.timeout, args.checker)
        for name, mode in cases:
            if name.startswith("MaxCase"):
                imports, declaration = CASES["positive-max-case"]
                if name == "MaxCaseWrongType":
                    replacement = "Register Pos.succ as metarocq.quotation.positive_max_case.target."
                elif name == "MaxCaseSelf":
                    replacement = "Register Pos.max_case_strong as metarocq.quotation.positive_max_case.target."
                else:
                    signature = ("(n m : positive) (P : positive -> Prop) "
                        "(left : (m <= n)%positive -> P n) (right : (n <= m)%positive -> P m)")
                    replacement = (("Definition wrong " + signature + " : True := I.\n" +
                        "Register wrong as metarocq.quotation.positive_max_case.target.")
                        if name == "MaxCaseWrongStatement" else
                        ("Lemma hidden " + signature + " : P (Pos.max n m).\n"
                         "Proof. exact (positive_max_case_strong n m P left right). Qed.\n"
                         "Register hidden as metarocq.quotation.positive_max_case.target."))
                (Path(directory) / (name + ".v")).write_text(
                    'Declare ML Module "metalean-arena.plugin".\n' + imports +
                    "\n" + replacement + "\n" + declaration + "\nMetaLean Check Library.\n")
            elif name.startswith("Natural"):
                kind = ("bi-" if name.startswith("NaturalBi") else
                        "strong-" if name.startswith("NaturalStrong") else "")
                imports, declaration = CASES["natural-" + kind + "induction"]
                if name.endswith("WrongType"):
                    key = "natural_" + kind.replace("-", "_") + "induction"
                    source_name = {"": "peano_ind", "bi-": "bi_induction",
                                   "strong-": "strong_right_induction"}[kind]
                    declaration = ("Register N.succ as metarocq.quotation." + key +
                        ".target.\nDefinition subject := N." + source_name + ".")
                (Path(directory) / (name + ".v")).write_text(
                    'Declare ML Module "metalean-arena.plugin".\n' + imports +
                    "\n" + declaration + "\nMetaLean Check Library.\n")
            elif name == "IntegerInductionWrongType":
                imports, _ = CASES["integer-induction"]
                declaration = ("Register Pos.succ as "
                    "metarocq.quotation.integer_induction.target.\n"
                    "Definition subject := Z.strong_right_induction.")
                (Path(directory) / (name + ".v")).write_text(
                    'Declare ML Module "metalean-arena.plugin".\n' + imports +
                    "\n" + declaration + "\nMetaLean Check Library.\n")
            elif name.startswith("PositiveInduction"):
                imports, declaration = CASES["positive-induction"]
                if name == "PositiveInductionWrongType":
                    declaration = ("Register Pos.succ as "
                        "metarocq.quotation.positive_induction.target.\n"
                        "Definition subject := Pos.peano_ind.")
                elif name == "PositiveInductionOpaque":
                    declaration = (
                        "Lemma hidden (P : positive -> Prop) (base : P xH)\n"
                        "  (step : forall p, P p -> P (Pos.succ p)) : forall p, P p.\n"
                        "Proof. exact (positive_peano_ind P base step). Qed.\n"
                        "Register hidden as metarocq.quotation.positive_induction.target.\n"
                        "Definition subject := Pos.peano_ind.")
                (Path(directory) / (name + ".v")).write_text(
                    'Declare ML Module "metalean-arena.plugin".\n' + imports +
                    "\n" + declaration + "\nMetaLean Check Library.\n")
            elif name in ("RecursiveAliases", "ReflexiveTransports"):
                filename = ("RecursiveAliasExamples.v" if name == "RecursiveAliases"
                            else "ReflexiveTransportExamples.v")
                fixture = source.parents[2] / "export/theories" / filename
                (Path(directory) / (name + ".v")).write_text(
                    'Declare ML Module "metalean-arena.plugin".\n' + fixture.read_text() +
                    '\nMetaLean Check Library.\nMetaLean Check Library.\n')
            else:
                shutil.copy2(source / (name + ".v"), directory)
            env["METALEAN_SORT_MODE"] = mode
            process = subprocess.Popen(["opam", "exec", "--switch=" + args.switch,
                "--", "rocq", "compile", "-R", str(source.parents[2] / "utils/theories"),
                "MetaRocq.Utils", name + ".v"], cwd=directory, env=env,
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                start_new_session=True)
            try:
                log, _ = process.communicate(timeout=args.timeout)
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGKILL)
                log, _ = process.communicate()
                raise RuntimeError(name + " timed out\n" + log)
            if name.startswith("MaxCase") or name.endswith("WrongType") or name == "PositiveInductionOpaque":
                expected = ({"MaxCaseWrongType": "is not well typed",
                             "MaxCaseWrongStatement": "has a different type",
                             "MaxCaseSelf": "must differ from its source",
                             "MaxCaseOpaque": "must be transparent and monomorphic"}.get(name) or
                            ("has a different type" if name.endswith("WrongType") else
                             "must be transparent and monomorphic"))
                if expected not in log or "MetaLean: accepted." in log:
                    raise RuntimeError(name + " was not refused as expected\n" + log)
                print(name + ": invalid replacement refused")
                continue
            if process.returncode or "MetaLean: accepted." not in log:
                raise RuntimeError(name + " was not accepted\n" + log)
            if name in ("RecursiveAliases", "ReflexiveTransports"):
                assert log.count("MetaLean: accepted.") == 2, log
            if name == "SortPoly":
                for suffix in ["__sort_PP", "__sort_PT", "__sort_TP", "id__sort_P_1"]:
                    assert suffix in log, (suffix, log)
                assert log.count("quote constant SortPoly.Generic.id__sort_T\n") == 1, log
            if name == "SortPolySProp":
                assert "__sort_SS" in log, log
            if name == "SortPolyConstraints":
                assert "MetaLean: 1 roots" in log and "id__sort_T" in log, log
                assert "id__sort_P" not in log and "id__sort_S" not in log, log
            print(name + ": accepted")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
