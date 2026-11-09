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
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from checker_layout import project_flags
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
    "boxed-noconfusion-sig": (
        "From Equations Require Import Equations.\n"
        "From MetaRocq.Utils Require Import MRNoConfusion.",
        "Definition package := @MRNoConfusion.NoConfusionPackage_sig.\n"
        "Lemma first_equal {A} {P : A -> Prop} x (p : P x) y (q : P y)\n"
        "  (h : exist P x p = exist P y q) : x = y.\n"
        "Proof. noconf h. reflexivity. Qed."),
    "boxed-list-comparison": (
        "From Stdlib Require Import Structures.OrdersEx.\n"
        "From MetaRocq.Utils Require Import MRCompare.",
        "Module Ordered := ListOrderedType Nat_as_OT.\n"
        "Definition subject := Ordered.compare_spec.\n"
        "Definition order := Ordered.lt_strorder."),
    "boxed-level-set-equality": (
        "From MetaRocq.Common Require Import Universes.",
        "Definition subject := @LevelExprSet.eq_leibniz.\n"
        "Definition nonempty := @Universe.NES.eq_exprsets."),
    "boxed-equality-transport": (
        "From MetaRocq.Utils Require Import MRSquash.",
        "Definition subject := @BoxedEquality.boxed_eq_rect_eq_dec."),
    "max-variable-monotonicity": (
        "From Stdlib Require Import micromega.ZMicromega.\n"
        "From MetaRocq.Utils Require Import MRMaxCase.",
        "Definition subject := @ZMicromega.max_var_nformulae_mono_aux."),
    "positive-max-case": (
        "From Stdlib Require Import PArith.BinPos.\n"
        "From MetaRocq.Utils Require Import MRMaxCase.",
        "Definition local_case := positive_max_case_strong.\n"
        "Definition subject (n m : positive) (P : positive -> Prop)\n"
        "  (left : (m <= n)%positive -> P n) (right : (n <= m)%positive -> P m) :=\n"
        "  Pos.max_case_strong n m P left right."),
    "natural-induction": (
        "From Stdlib Require Import NArith.BinNat.\n"
        "From MetaRocq.Utils Require Import MRNatural.",
        "Unset Elimination Schemes.\n"
        "Inductive Reachable : N -> Prop :=\n"
        "| zero : Reachable N0\n"
        "| next : forall n, Reachable n -> Reachable (N.succ n).\n"
        "Definition local_induction := @natural_peano_ind.\n"
        "Definition standard_induction := @N.peano_ind.\n"
        "Definition all_naturals : forall n, Reachable n := N.peano_ind Reachable zero next."),
    "natural-bi-induction": (
        "From Stdlib Require Import NArith.BinNat.\n"
        "From MetaRocq.Utils Require Import MRNatural.",
        "Definition local_induction := @natural_bi_induction.\n"
        "Definition standard_induction := @N.bi_induction."),
    "natural-strong-induction": (
        "From Stdlib Require Import NArith.BinNat.\n"
        "From MetaRocq.Utils Require Import MRNatural.",
        "Definition local_induction := @natural_strong_right_induction.\n"
        "Definition standard_induction := @N.strong_right_induction."),
    "well-founded-induction": (
        "From MetaRocq.Utils Require Import MRWellFounded.",
        "Definition principle := @well_founded_ind_prop.\n"
        "Definition accessibility_induction := @acc_ind_prop."),
    "integer-induction": (
        "From Stdlib Require Import ZArith.\n"
        "From MetaRocq.Utils Require Import MRWellFounded.",
        "Definition local_induction := @integer_strong_right_induction.\n"
        "Definition standard_induction := @Z.strong_right_induction."),
    "positive-induction": (
        "From Stdlib Require Import PArith.BinPos.\n"
        "From MetaRocq.Utils Require Import MRPositive.",
        "Unset Elimination Schemes.\n"
        "Inductive Reachable : positive -> Prop :=\n"
        "| one : Reachable xH\n"
        "| next : forall p, Reachable p -> Reachable (Pos.succ p).\n"
        "Definition local_induction := @positive_peano_ind.\n"
        "Definition standard_induction := @Pos.peano_ind.\n"
        "Definition all_positive : forall p, Reachable p :=\n"
        "  Pos.peano_ind Reachable one next."),
    "pcuic-lift-sorting": ("From MetaRocq.PCUIC Require Import PCUICAst.",
                           "Definition subject := @PCUICEnvTyping.lift_sorting."),
    "prop-wf-application": (
        "From MetaRocq.Export Require Import ReflexiveTransportExamples.",
        "Definition typed := @ReflexiveTransportExamples.Propositional.induction_unknown.\n"
        "Definition small := @ReflexiveTransportExamples.Propositional.induction_set_interface.\n"
        "Definition logical := @ReflexiveTransportExamples.Propositional.induction_prop_interface."),
    "prop-transport": (
        "From MetaRocq.Export Require Import ReflexiveTransportExamples.",
        "Definition subject := @ReflexiveTransportExamples.Propositional.use_propositional_transports."),
    "pcuic-avl-join": ("From MetaRocq.Common Require Import Universes.",
                       "Definition subject := @LevelSet.Raw.join."),
    "pcuic-isarity": (PCUIC_IMPORT, "Definition subject := @PCUICTyping.isArity."),
    "boxed-recursive-comparison": (
        "From MetaRocq.PCUIC Require Import PCUICCumulativitySpec.",
        "Definition subject := @cumul_mfixpoint.\n"
        "Definition dependent := @cumul_mfixpoint_dep."),
    "boxed-relevance": (
        "From MetaRocq.PCUIC Require Import PCUICCumulativitySpec.",
        "Definition subject := @is_relevant.\n"
        "Definition irrelevant := @is_irrelevant."),
    "boxed-positivity-premises": (
        "From MetaRocq.PCUIC Require Import PCUICAst.",
        "Definition abstraction := @PCUICGlobalMaps.abstract_nested_constructor.\n"
        "Definition compared_abstraction := @PCUICGlobalMaps.comparison_abstract_nested_constructor.\n"
        "Definition arguments := @PCUICGlobalMaps.comparison_positive_argument.\n"
        "Definition constructors := @PCUICGlobalMaps.comparison_positive_constructor."),
    "boxed-inductive-conditions": (
        "From MetaRocq.PCUIC Require Import PCUICAst.",
        "Definition subject := @PCUICGlobalMaps.on_projections.\n"
        "Definition sorts := @PCUICGlobalMaps.check_ind_sorts.\n"
        "Definition body := @PCUICGlobalMaps.on_ind_body."),
    "boxed-environment-conditions": (
        "From MetaRocq.PCUIC Require Import PCUICAst.",
        "Definition subject := @PCUICGlobalMaps.on_global_env.\n"
        "Definition extension := @PCUICGlobalMaps.on_global_env_ext.\n"
        "Definition nonproof := @PCUICGlobalMaps.nested_comparison_nonproof."),
    "boxed-context-sorts": (
        "From MetaRocq.PCUIC Require Import PCUICAst.",
        "Definition subject := @PCUICGlobalMaps.sorts_local_ctx.\n"
        "Definition single_sort := @PCUICGlobalMaps.type_local_ctx."),
    "boxed-cumul-predicate": (
        "From MetaRocq.PCUIC Require Import PCUICCumulativitySpec.",
        "Definition subject := @cumul_predicate.\n"
        "Definition dependent := @cumul_predicate_dep."),
    "boxed-constant-declaration": (
        "From MetaRocq.PCUIC Require Import PCUICAst.",
        "Definition subject := @PCUICGlobalMaps.on_constant_decl."),
    "pcuic-typing": (PCUIC_IMPORT, "Definition subject := @PCUICTyping.typing."),
    "pcuic-conversion": (PCUIC_IMPORT, "Definition subject := @cumulSpec0."),
    "pcuic-wf": (PCUIC_IMPORT, "Definition subject := @PCUICTyping.wf."),
    "pcuic-definitions": (
        PCUIC_IMPORT + "\nFrom MetaRocq.PCUIC Require Import PCUICPositivityDefault.",
        "\n".join(
            "Definition subject_" + name + " := @"
            + ("PCUICPositivityDefault." if name == "pcuic_positivity_criterion" else "PCUICTyping.")
            + name + "."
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
        "From MetaRocq.SafeChecker Require Import PartialFixpoint.",
        "Definition package := @PartialFixpoint.NoConfusionPackage_orec.\n"
        "Definition homogeneous := @PartialFixpoint.NoConfusionHomPackage_orec."),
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
    "checker": ("From MetaRocq.SafeChecker Require Import TemplateNestedKernel.",
                "Definition subject := @run_template_nested_kernel_environment."),
    "soundness": ("From MetaRocq.SafeChecker Require Import TemplateNestedKernel.",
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
    parser.add_argument("--no-bisect", action="store_true",
                        help="skip repeated prefix checks after rejection")
    args = parser.parse_args()
    if args.timeout <= 0:
        parser.error("--timeout must be positive")
    root = Path(__file__).resolve().parents[2]
    output = (args.output or Path(tempfile.mkdtemp(prefix="rocq4all-selfcheck-"))).resolve()
    output.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    env["OCAMLPATH"] = os.pathsep.join(filter(None, [str(args.plugin_lib.resolve()),
                                str(root / "template-rocq"), env.get("OCAMLPATH")]))
    env.update(METALEAN_SORT_MODE="rocq", METALEAN_CHECKER="nested")
    if args.no_bisect:
        env.pop("METALEAN_BISECT", None)
    else:
        env["METALEAN_BISECT"] = "1"
    cmd = ["opam", "exec", "--switch=" + args.switch, "--", "rocq", "compile"]
    for directory, namespace in [("utils", "Utils"), ("common", "Common"),
            ("pcuic", "PCUIC"), ("template-rocq", "Template"),
            ("template-pcuic", "TemplatePCUIC"), ("safechecker", "SafeChecker"),
            ("export", "Export")]:
        cmd += project_flags(root, directory, namespace)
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
