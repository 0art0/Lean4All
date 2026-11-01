#!/usr/bin/env python3
"""Compile and check sort specialization and quotation compatibility regressions."""
import argparse
import os
from pathlib import Path
import shutil
import signal
import subprocess
import tempfile

from selfcheck import CASES


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plugin-lib", type=Path, required=True)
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
