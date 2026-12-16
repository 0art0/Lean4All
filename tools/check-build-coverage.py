#!/usr/bin/env python3
"""Check Rocq source registration and, optionally, successful build artifacts."""

import argparse
from collections import defaultdict
import hashlib
from pathlib import Path
import re
import shlex
import sys


# These are deliberately outside the theory manifests. Keep the list exact:
# new files must be registered or given an explicit build route here.
LOCAL = {
    "pipeline/Driver.v": "pipeline",
    "pipeline/Inputs.v": "pipeline",
    "pipeline/NatLitRef.v": "natlit-tests",
    "pipeline/NatLitExtract.v": "natlit-tests",
    "pipeline/DeclarationIndexExtract.v": "pipeline",
    "pipeline/SyntaxSharingExtract.v": "pipeline",
    "pipeline/RecentIntern.v": "pipeline",
    "pipeline/RecentInternExtract.v": "pipeline",
    "pipeline/LNReplayPolicy.v": "pipeline",
    "pipeline/LNReplayInstances.v": "pipeline",
    "pipeline/LNReplayExtract.v": "pipeline",
    "pipeline/NatLitNative.v": "natlit-tests",
    "safechecker/benchmarks/ConversionBenchmarks.v": "conversion-benchmarks",
}
EXTERNAL = {
    "safechecker/theories/almost-untyped-template-checker/UntypedNestedArgumentTests.v":
        "disabled: fails with \"Failed to progress\" (removed from safechecker/_RocqProject.in)",
    "safechecker/theories/template-cumulativity-checker/TemplateRecursiveExecutionTests.v":
        "disabled: fails with \"Failed to progress\" (removed from safechecker/_RocqProject.in)",
    "tools/lean-arena-pipeline/extraction/Extract.v":
        "tools/lean-arena-pipeline/extraction/extract.sh (external extraction setup)",
    "tools/lean-arena-pipeline/plugin/theories/Loader.v":
        "tools/lean-arena-pipeline/build_all.sh (external rocq4all-arena.plugin)",
    "tools/lean-arena-pipeline/tests/SortPoly.v":
        "tools/lean-arena-pipeline/test-sort-specialization.py (external plugin tests)",
    "tools/lean-arena-pipeline/tests/SortPolySProp.v":
        "tools/lean-arena-pipeline/test-sort-specialization.py (external plugin tests)",
    "tools/lean-arena-pipeline/tests/SortPolyConstraints.v":
        "tools/lean-arena-pipeline/test-sort-specialization.py (external plugin tests)",
    "setmodel/tests/Core/ModelAccessTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Mutual/ModelBlockNTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Mutual/ModelBlockGTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Mutual/ModelFamTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Mutual/ModelFamExtTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Mutual/ModelNestedShapeTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Mutual/ModelContPolyTests.v": "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Mutual/ModelContNooccTests.v": "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Mutual/ModelContCumulTests.v": "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Mutual/ModelContOracleTests.v": "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Mutual/ModelContCompTests.v": "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Mutual/ModelNestedShapeCTests.v": "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Nested/NestedMutualSyntaxTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Nested/NestedMutualDeclarationsTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Nested/NestedCapturePruningTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Nested/NestedGenericMaterialCapturesTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Nested/NestedGenericHeadCapturesTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Nested/ModelNestedProjectionMutual.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Nested/NestedRepeatedSpecializationTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Nested/ModelNestedBornChecksTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Nested/ModelNestedBornTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Nested/ModelNestedCandidateObservationsTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Nested/ModelNestedCompilationTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Nested/ModelNestedCompositionalRealizationTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Nested/ModelNestedConstructorAbstractionTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Nested/ModelNestedCvTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Nested/ModelNestedEnvClientTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Nested/ModelNestedEnvTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Nested/ModelNestedJointPositivityTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Nested/ModelNestedKKBornFoldTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Nested/ModelNestedLetterTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Nested/ModelNestedMutualBoxTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Nested/ModelNestedMutualListTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Nested/ModelNestedObservationTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Nested/ModelNestedOpeningTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Nested/ModelNestedPassTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Nested/ModelNestedRealizationTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Nested/ModelNestedSourceTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Nested/ModelNestedSubstitutedPrefixTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Nested/ModelNestedTelescopeReconstructionTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Nested/ModelNestedTelescopeTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Nested/ModelNestedUniverseGuardTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Nested/ModelNestedUpIndTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Nested/ModelNestedUxTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Nested/NestedCaptureTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Nested/NestedCompiledTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Nested/NestedMutualBoxTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Nested/NestedMvpCheckTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Nested/NestedMvpCompileTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Nested/NestedMvpElabTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Nested/NestedMvpMutualizeKTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Nested/NestedMvpMutualizeKVariantTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Nested/NestedMvpMutualizeTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Nested/NestedMvpReannotTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Nested/NestedObservationTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Nested/NestedRepeatedCheckingTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Nested/NestedSourceCaptureKernelTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Nested/SupportedNestedTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests-long/ConvSpec.v":
        "setmodel/Makefile long-test, long-test-par, long-test-cs (opt-in, hours)",
    "setmodel/tests-long/ConvSpecA.v":
        "setmodel/Makefile long-test, long-test-par, long-test-cs (opt-in, hours)",
    "setmodel/tests-long/ConvSpecB.v":
        "setmodel/Makefile long-test, long-test-par, long-test-cs (opt-in, hours)",
    "setmodel/tests-long/ConvSpecC1.v":
        "setmodel/Makefile long-test, long-test-par, long-test-cs (opt-in, hours)",
    "setmodel/tests-long/ConvSpecC2.v":
        "setmodel/Makefile long-test, long-test-par, long-test-cs (opt-in, hours)",
    "setmodel/tests-long/ConvSpecC3.v":
        "setmodel/Makefile long-test, long-test-par, long-test-cs (opt-in, hours)",
    "setmodel/tests-long/ConvSpecDefs.v":
        "setmodel/Makefile long-test, long-test-par, long-test-cs (opt-in, hours)",
    "setmodel/tests-long/TypingTopDefs.v":
        "setmodel/Makefile long-test-typing (opt-in)",
    "setmodel/tests-long/ConvSpecT.v":
        "setmodel/Makefile long-test, long-test-par, long-test-cs (opt-in, hours)",
    "setmodel/tests-long/TypingAcceptance.v":
        "setmodel/Makefile long-test, long-test-par, long-test-cs (opt-in, hours)",
    "setmodel/tests-long/TypingAcceptanceDefs.v":
        "setmodel/Makefile long-test, long-test-par, long-test-cs (opt-in, hours)",
    "setmodel/tests-long/TypingAcceptanceDefs3.v":
        "setmodel/Makefile long-test, long-test-par, long-test-cs (opt-in, hours)",
    "setmodel/tests-long/TypingAcceptanceOne.v":
        "setmodel/Makefile long-test, long-test-par, long-test-cs (opt-in, hours)",
    "setmodel/tests-long/TypingAcceptanceP0.v":
        "setmodel/Makefile long-test, long-test-par, long-test-cs (opt-in, hours)",
    "setmodel/tests-long/TypingAcceptanceP1.v":
        "setmodel/Makefile long-test, long-test-par, long-test-cs (opt-in, hours)",
    "setmodel/tests-long/TypingAcceptanceP2.v":
        "setmodel/Makefile long-test, long-test-par, long-test-cs (opt-in, hours)",
    "setmodel/tests-long/TypingAcceptanceP3.v":
        "setmodel/Makefile long-test, long-test-par, long-test-cs (opt-in, hours)",
    "setmodel/tests-long/TypingAcceptancePar.v":
        "setmodel/Makefile long-test, long-test-par, long-test-cs (opt-in, hours)",
    "setmodel/tests-extracted/CsList.v":
        "setmodel/tests-extracted/run.sh via make check-cs-extracted (opt-in)",
}
IGNORED_DIRS = {".git", "_build", "_opam", "extracted"}


def make_graph(root):
    """Read the top-level file's literal target/dependency and submake rules."""
    graph, projects = {}, {}
    target = None
    for line in (root / "Makefile").read_text().splitlines():
        rule = re.match(r"^([\w.-]+):\s*(.*)$", line)
        if rule:
            target = rule[1]
            graph.setdefault(target, set()).update(rule[2].split("#", 1)[0].split())
        elif line.startswith("\t") and target:
            child = re.search(r"\$\(MAKE\) -C ([\w/-]+)(?:\s|$)", line)
            if child:
                projects.setdefault(child[1], set()).add(target)
    return graph, projects


def reachable(graph, target):
    seen, pending = set(), [target]
    while pending:
        item = pending.pop()
        if item not in seen:
            seen.add(item)
            pending.extend(graph.get(item, ()))
    return seen


def inspect(root, built=False, local=False):
    sources = {p.relative_to(root).as_posix() for p in root.rglob("*.v")
               if not (set(p.relative_to(root).parts) & IGNORED_DIRS)}
    registrations = defaultdict(list)
    errors = []
    graph, projects = make_graph(root)
    core_targets = reachable(graph, "all")
    local_targets = reachable(graph, "all-local")
    for directory in sorted(p for p in root.iterdir() if p.is_dir()):
        manifests = list(directory.glob("_*RocqProject.in"))
        # Prefer source templates over the generated project files.
        manifests += [p for p in directory.glob("_*RocqProject")
                      if not p.with_name(p.name + ".in").exists()]
        for manifest in sorted(manifests):
            if not (projects.get(directory.name, set()) & core_targets):
                errors.append(f"project absent from make all: {manifest.relative_to(root)}")
            for token in shlex.split(manifest.read_text(), comments=True):
                if token.endswith(".v"):
                    source = (directory / token).relative_to(root).as_posix()
                    registrations[source].append(manifest.relative_to(root).as_posix())
    for source, manifests in sorted(registrations.items()):
        if len(manifests) != 1:
            errors.append(f"duplicate registration: {source}: {', '.join(manifests)}")
    for source in sorted(sources - registrations.keys() - LOCAL.keys() - EXTERNAL.keys()):
        errors.append(f"unregistered source: {source}")
    for source in sorted((registrations.keys() | LOCAL.keys() | EXTERNAL.keys()) - sources):
        errors.append(f"missing source: {source}")
    for source, target in LOCAL.items():
        if target not in local_targets:
            errors.append(f"{source}: {target} absent from make all-local")
    if built:
        expected = registrations.keys() | (LOCAL.keys() if local else set())
        for name in sorted(expected & sources):
            source = root / name
            auxiliary = source.with_name("." + source.stem + ".aux")
            lines = auxiliary.read_text().splitlines() if auxiliary.exists() else []
            header = lines[0].split() if lines else []
            digest = hashlib.md5(source.read_bytes()).hexdigest()
            if (not source.with_suffix(".vo").is_file() or len(header) < 2
                    or header[1] != digest
                    or not any('vo_compile_time "' in line for line in lines)):
                errors.append(f"no successful build for current source: {name}")
    return sources, registrations, errors


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--built", action="store_true",
                        help="also require .vo and successful source-matching .aux files")
    parser.add_argument("--local", action="store_true",
                        help="include pipeline and benchmark artifacts with --built")
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1]
    sources, registrations, errors = inspect(root, args.built, args.local)
    for error in errors:
        print(error, file=sys.stderr)
    if errors:
        return 1
    print(f"{len(sources)} Rocq sources accounted for: {len(registrations)} in make all, "
          f"{len(LOCAL)} additional in make all-local, {len(EXTERNAL)} external arena sources.")
    for source, route in EXTERNAL.items():
        print(f"  External: {source}: {route}")
    if args.built:
        count = len(registrations) + (len(LOCAL) if args.local else 0)
        print(f"All {count} selected sources have successful, source-matching build artifacts.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
