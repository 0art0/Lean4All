#!/usr/bin/env python3
"""Probe actual repository definitions through the extracted arena checker.

Requires a built plugin and local .vo files. A source compilation, quoting
failure or timeout is never counted as checker acceptance. These are probes,
not a traversal of every declaration in the repository.
"""
import argparse
import json
import os
from pathlib import Path
import signal
import subprocess
import tempfile
import time

PCUIC_IMPORT = "From MetaRocq.PCUIC Require Import PCUICTyping."
PCUIC_DEFINITIONS = (
    "isArity", "typing", "has_nparams", "unlift_opt_pred", "welltyped",
    "isType_welltyped", "isTypeRel_welltyped", "has_sort_isType",
    "has_sort_isTypeRel", "isWfArity", "tybranches", "branches_size",
    "typing_size", "ind_body_weight", "ind_bodies_weight",
    "global_decl_weight", "global_declarations_size", "globenv_size",
    "pcuic_positivity_criterion", "wf", "wf_ext", "env_prop",
)

CASES = {
    "pcuic-lift-sorting": ("From MetaRocq.PCUIC Require Import PCUICAst.",
                           "Definition subject := @PCUICEnvTyping.lift_sorting."),
    "pcuic-isarity": (PCUIC_IMPORT, "Definition subject := @PCUICTyping.isArity."),
    "pcuic-typing": (PCUIC_IMPORT, "Definition subject := @PCUICTyping.typing."),
    "pcuic-conversion": (PCUIC_IMPORT, "Definition subject := @cumulSpec0."),
    "pcuic-wf": (PCUIC_IMPORT, "Definition subject := @PCUICTyping.wf."),
    "pcuic-definitions": (PCUIC_IMPORT, "\n".join(
        "Definition subject_" + name + " := @PCUICTyping." + name + "."
        for name in PCUIC_DEFINITIONS)),
    "boxed-noconfusion": ("From MetaRocq.Utils Require Import MRNoConfusion.",
                          "Definition package := @MRNoConfusion.NoConfusionPackage.\n"
                          "Definition eliminate := @MRNoConfusion.apply_noConfusion."),
    "boxed-noconfusion-derived": (
        "From Equations Require Import Equations.\n"
        "From MetaRocq.Utils Require Import MRNoConfusion.",
        "Unset Elimination Schemes.\nInductive sample := zero | next : sample -> sample.\n"
        "Derive NoConfusion for sample.\n"
        "Lemma next_injective a b : next a = next b -> a = b.\n"
        "Proof. intro h; noconf h; reflexivity. Qed.\n"
        "Definition next_boxed a b (h : next a = next b) : Box (a = b).\n"
        "Proof. noconf h; constructor; reflexivity. Defined."),
    "boxed-noconfusion-partial": (
        "From MetaRocq.SafeChecker Require Import PartialFixpointGraph.",
        "Definition package := @PartialFixpointGraph.NoConfusionPackage_orec.\n"
        "Definition homogeneous := @PartialFixpointGraph.NoConfusionHomPackage_orec."),
    "boxed-noconfusion-byte": (
        "From MetaRocq.Utils Require Import ByteCompareSpec.",
        "Definition subject := @ByteCompareSpec.compare_eq."),
    "boxed-noconfusion-indexed": (
        "From Equations Require Import Equations.\n"
        "From MetaRocq.Utils Require Import MRNoConfusion.",
        "Unset Elimination Schemes.\nInductive indexed (A : Type) : nat -> Type :=\n"
        "| empty : indexed A 0\n"
        "| more : forall n, A -> indexed A n -> indexed A (S n).\n"
        "Derive Signature NoConfusionHom for indexed."),
    "boxed-prop": ("From MetaRocq.Utils Require Import MRSquash.",
                   "Polymorphic Definition lifted@{u} (P : Prop) : Type@{u} := Box@{u} P.\n"
                   "Definition packed (P : Prop) (p : P) : Box P := box p.\n"
                   "Definition unpacked (P : Prop) (b : Box P) : P := unbox b."),
    "rocq-prop": ("", "Unset Elimination Schemes.\nInductive subject : Prop := witness."),
    "natural": ("", "Definition subject := Nat.add."),
    "ground-product": ("", "Definition subject := (O, O)."),
    "utility": ("From MetaRocq.Utils Require Import MRProd.",
                "Definition subject := @MRProd.map_pair."),
    "checker": ("From MetaRocq.SafeChecker Require Import TemplateNestedKernelEnvironment.",
                "Definition subject := @run_template_nested_kernel_environment."),
    "soundness": ("From MetaRocq.SafeChecker Require Import TemplateNestedKernelEnvironment.",
                  "Definition subject := @run_template_nested_kernel_environment_sound."),
    "sort-polymorphism": ("From Stdlib Require Import ssreflect.",
                          "Definition subject := @ssr_have_upoly."),
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plugin-lib", type=Path, required=True,
                        help="plugin's _build/install/default/lib directory")
    parser.add_argument("--output", type=Path, help="directory for sources, logs, and results.json")
    parser.add_argument("--case", action="append", choices=CASES, dest="cases")
    parser.add_argument("--timeout", type=float, default=180)
    parser.add_argument("--switch", default="rocq-dev")
    args = parser.parse_args()
    if args.timeout <= 0:
        parser.error("--timeout must be positive")
    root = Path(__file__).resolve().parents[2]
    output = (args.output or Path(tempfile.mkdtemp(prefix="rocq4all-selfcheck-"))).resolve()
    output.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    env["OCAMLPATH"] = os.pathsep.join(filter(None, [str(args.plugin_lib.resolve()),
                                str(root / "template-rocq"), env.get("OCAMLPATH")]))
    env.update(METALEAN_SORT_MODE="rocq", METALEAN_CHECKER="nested", METALEAN_BISECT="1")
    cmd = ["opam", "exec", "--switch=" + args.switch, "--", "rocq", "compile"]
    for directory, namespace in [("utils", "Utils"), ("common", "Common"),
            ("pcuic", "PCUIC"), ("template-rocq", "Template"),
            ("template-pcuic", "TemplatePCUIC"), ("safechecker", "SafeChecker"),
            ("export", "Export")]:
        cmd += ["-R", str(root / directory / "theories"), "MetaRocq." + namespace]
    results = []
    print("Results:", output, flush=True)
    for case in args.cases or CASES:
        imports, declaration = CASES[case]
        source = output / ("SelfCheck_" + case.replace("-", "_") + ".v")
        source.write_text('Declare ML Module "metalean-arena.plugin".\n' + imports +
                          "\n" + declaration + "\nMetaLean Check Library.\n")
        start = time.monotonic()
        process = subprocess.Popen(cmd + [source.name], cwd=output, env=env,
                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                    text=True, start_new_session=True)
        try:
            log, _ = process.communicate(timeout=args.timeout)
            if "MetaLean: declined:" in log:
                status = "declined"
            elif "MetaLean: rejected." in log:
                status = "rejected"
            elif process.returncode == 0 and "MetaLean: accepted" in log:
                status = "accepted"
            else:
                status = "error"
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGKILL)
            log, _ = process.communicate()
            status = "timeout"
        (output / (case + ".log")).write_text(log)
        result = dict(case=case, status=status, exit_code=process.returncode,
                      elapsed_seconds=round(time.monotonic() - start, 3))
        results.append(result)
        (output / "results.json").write_text(json.dumps(results, indent=2) + "\n")
        print(json.dumps(result), flush=True)
    return 0 if all(r["status"] == "accepted" for r in results) else 1


if __name__ == "__main__":
    raise SystemExit(main())
