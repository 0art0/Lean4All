#!/usr/bin/env python3
"""Replay registered libraries or individual declarations through the extracted checker."""

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import hashlib
import json
import math
import os
from pathlib import Path
import resource
import shlex
import signal
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[2]


def library_inventory():
    """Resolve registered .v files using the longest matching logical load path."""
    loadpaths = {}
    sources = set()
    projects = list(ROOT.glob("*/*RocqProject.in"))
    projects += [path for path in ROOT.glob("*/*RocqProject")
                 if not path.with_name(path.name + ".in").exists()]
    for project in sorted(projects):
        tokens = shlex.split(project.read_text(), comments=True)
        i = 0
        while i < len(tokens):
            token = tokens[i]
            if token in ("-R", "-Q"):
                physical = (project.parent / tokens[i + 1]).resolve()
                logical = tokens[i + 2]
                if physical in loadpaths and loadpaths[physical][1] != logical:
                    raise ValueError(f"ambiguous load path: {physical}")
                loadpaths[physical] = (token, logical)
                i += 3
            else:
                if token.endswith(".v"):
                    sources.add((project.parent / token).resolve())
                i += 1
    loadpaths[ROOT / "pipeline"] = ("-R", "MetaRocq.Pipeline")
    sources.update((ROOT / "pipeline").glob("*.v"))
    benchmarks = ROOT / "safechecker" / "benchmarks"
    loadpaths[benchmarks] = ("-Q", "")
    sources.add(benchmarks / "ConversionBenchmarks.v")
    libraries = {}
    for source in sorted(sources):
        physical = next(directory for directory in source.parents
                        if directory in loadpaths)
        prefix = loadpaths[physical][1]
        relative_name = source.relative_to(physical).with_suffix("").parts
        logical = ".".join(filter(None, (prefix, *relative_name)))
        if logical in libraries and libraries[logical] != source:
            raise ValueError(f"ambiguous library: {logical}")
        libraries[logical] = source
    flags = [arg for physical, (flag, logical) in loadpaths.items()
             for arg in (flag, str(physical), logical)]
    return libraries, flags


def run(command, cwd, log, env, timeout):
    with log.open("wb") as output:
        with subprocess.Popen(command, cwd=cwd, stdout=output, stderr=subprocess.STDOUT,
                              env=env, start_new_session=True) as process:
            try:
                return process.wait(timeout=timeout)
            except subprocess.TimeoutExpired:
                try:
                    os.killpg(process.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                return None


def last_progress(path):
    if not path.exists():
        return None
    with path.open() as stream:
        last = None
        for line in stream:
            # A killed checker can leave a partially written final event.
            if line.endswith("\n"):
                last = json.loads(line)
    return last


def summarize_environment(path):
    definitions = bodyless = inductives = 0
    with path.open("rb") as stream:
        for line in stream:
            if line.startswith(b'{"rconst":'):
                if json.loads(line)["rconst"]["body"] is None:
                    bodyless += 1
                else:
                    definitions += 1
            elif line.startswith(b'{"rinductive":'):
                inductives += 1
    return dict(definitions=definitions, declarations_without_body=bodyless,
                inductives=inductives)


def quote(library, command, rocq, flags, env, stage, log, timeout):
    runner = stage / "Replay.v"
    runner.write_text(
        'Declare ML Module "metalean-arena.plugin".\n'
        f'Require {library}.\n'
        f'{command}.\n'
    )
    return run([rocq, "compile", *flags, str(runner)], stage, log, env, timeout)


def quote_failure(exit_code, log):
    if exit_code is None:
        return "quote-timeout"
    if "makes inconsistent assumptions over library" in log.read_text(errors="replace"):
        return "stale-dependency"
    return "quote-error"


def quotation_assumptions(log):
    """Report native declarations the exporter represents without a body."""
    prefixes = {"primitive": "Warning: Quoting primitive ",
                "symbol": "Warning: Quoting symbol "}
    assumed = {kind: set() for kind in prefixes}
    with log.open(errors="replace") as stream:
        for line in stream:
            for kind, prefix in prefixes.items():
                if line.startswith(prefix) and line.rstrip().endswith(" into an axiom."):
                    assumed[kind].add(line.rstrip().removeprefix(prefix)
                                      .removesuffix(" into an axiom."))
    return {kind: sorted(names) for kind, names in assumed.items() if names}


def replay(library, source, args, flags, env, root=None):
    directory = args.output / library
    result = dict(library=library, source=str(source.relative_to(ROOT)))
    selection = ""
    if args.definition:
        result["definition"] = args.definition
        selection = f' Only "{args.definition}"'
        if args.include_proof:
            result["includes_proof"] = True
            selection += " Including Proof"
    if root is not None:
        index, (name, qualities) = root
        directory = directory / "roots" / str(index)
        result.update(root=index, definition=name, sort_qualities=qualities)
        selection = f" Root {index}"
    directory.mkdir(parents=True, exist_ok=True)
    if not source.with_suffix(".vo").is_file():
        return dict(result, status="missing-library")
    auxiliary = source.with_name("." + source.stem + ".aux")
    lines = auxiliary.read_text().splitlines() if auxiliary.is_file() else []
    digest = hashlib.md5(source.read_bytes()).hexdigest()
    if (not lines or lines[0].split()[1:2] != [digest]
            or not any('vo_compile_time "' in line for line in lines)):
        return dict(result, status="stale-library")
    with tempfile.TemporaryDirectory(prefix="definition-replay-", dir=directory) as temporary:
        stage = Path(temporary)
        raw = stage / "definitions.ndjson"
        quote_log = directory / "quote.log"
        command = f'MetaLean Quote Definitions "{library}"{selection} To "{raw}"'
        result["quote_exit"] = quote(library, command, args.rocq, flags, env, stage,
                                     quote_log, args.timeout)
        if result["quote_exit"] != 0:
            return dict(result, status=quote_failure(result["quote_exit"], quote_log))
        prefix = "MetaLean: replay roots: "
        result["roots"] = next((int(line.removeprefix(prefix)) for line in
                                quote_log.read_text(errors="replace").splitlines()
                                if line.startswith(prefix)), None)
        if result["roots"] is None or not raw.is_file():
            return dict(result, status="quote-error")
        if result["roots"] == 0:
            return dict(result, status="no-roots")
        result.update(summarize_environment(raw))
        result["assumed_native_declarations"] = quotation_assumptions(quote_log)
        result["checks"] = []
        for mode in args.modes:
            progress = directory / f"{mode}.progress.jsonl"
            progress.unlink(missing_ok=True)
            checker_env = dict(env, ROCQ4ALL_PROGRESS_FILE=str(progress))
            checked = run([str(args.checker), "--rocq", "--incremental", f"--{mode}", str(raw)],
                          stage, directory / f"{mode}.log", checker_env, args.timeout)
            result["checks"].append(dict(mode=mode, exit=checked, last=last_progress(progress)))
            if checked == 0:
                result["status"] = "accepted"
                break
        else:
            exits = {entry["exit"] for entry in result["checks"]}
            if None in exits:
                result["status"] = "checker-incomplete"
            elif exits == {1}:
                result["status"] = "rejected"
            else:
                result["status"] = "checker-error"
        if args.keep_exports:
            raw.replace(directory / raw.name)
    return result


def replay_library(library, source, args, flags, env):
    result = replay(library, source, args, flags, env)
    if not args.per_root or result["status"] in {
        "accepted", "missing-library", "stale-library", "stale-dependency", "no-roots",
    }:
        return result

    directory = args.output / library
    with tempfile.TemporaryDirectory(prefix="definition-roots-", dir=directory) as temporary:
        stage = Path(temporary)
        manifest = stage / "roots.txt"
        command = f'MetaLean List Definitions "{library}" To "{manifest}"'
        result["list_exit"] = quote(library, command, args.rocq, flags, env, stage,
                                    directory / "list.log", args.timeout)
        if result["list_exit"] != 0 or not manifest.is_file():
            return result
        roots = [line.split("\t", 1) for line in manifest.read_text().splitlines()]

    counts = {}
    with (directory / "root-results.jsonl").open("w") as output:
        for root in enumerate(roots):
            entry = replay(library, source, args, flags, env, root=root)
            print(json.dumps(entry), file=output, flush=True)
            counts[entry["status"]] = counts.get(entry["status"], 0) + 1
    result["individual_roots"] = counts
    if counts and counts.get("accepted") == len(roots):
        result["status"] = "accepted"
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("libraries", nargs="*", help="logical library names or parent prefixes")
    parser.add_argument("--definition", help="check one qualified constant or inductive in an exact library")
    parser.add_argument("--include-proof", action="store_true",
                        help="check the selected opaque constant's proof body")
    parser.add_argument("--per-root", action="store_true",
                        help="retry each root separately when the library closure fails")
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--checker", type=Path, default=ROOT / "pipeline" / "checker.exe")
    parser.add_argument("--plugin-path", type=Path, required=True,
                        help="library directory containing the built arena plugin")
    parser.add_argument("--rocq", default="rocq")
    parser.add_argument("--modes", nargs="+", choices=("prop", "sprop"), default=["prop", "sprop"])
    parser.add_argument("--timeout", type=float, default=300)
    parser.add_argument("--jobs", type=int, default=1, help="number of simultaneous library replays")
    parser.add_argument("--keep-exports", action="store_true")
    args = parser.parse_args()
    args.output = args.output.resolve()
    args.checker = args.checker.resolve()
    args.plugin_path = args.plugin_path.resolve()
    if any(c in str(args.output) for c in '"\n\r'):
        parser.error("--output cannot contain a quote or newline")
    if not os.access(args.checker, os.X_OK):
        parser.error(f"checker is not executable: {args.checker}")
    if not (args.plugin_path / "metalean-arena" / "META").is_file():
        parser.error(f"arena plugin is missing from {args.plugin_path}")
    if not math.isfinite(args.timeout) or args.timeout <= 0:
        parser.error("--timeout must be positive")
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    libraries, flags = library_inventory()
    if args.definition and args.per_root:
        parser.error("--definition and --per-root are mutually exclusive")
    if args.include_proof and not args.definition:
        parser.error("--include-proof requires --definition")
    if args.definition and (len(args.libraries) != 1 or args.libraries[0] not in libraries
                            or any(c in args.definition for c in '\"\n\r')):
        parser.error("--definition needs one exact library and a qualified declaration name")
    for prefix in args.libraries:
        if not any(name == prefix or name.startswith(prefix + ".") for name in libraries):
            parser.error(f"unknown registered library: {prefix}")
    stack_limit = resource.getrlimit(resource.RLIMIT_STACK)[1]
    resource.setrlimit(resource.RLIMIT_STACK, (stack_limit, stack_limit))
    env = dict(os.environ, METALEAN_SORT_MODE="rocq")
    env["OCAMLPATH"] = os.pathsep.join(filter(None, (str(args.plugin_path),
                                                    str(ROOT / "template"),
                                                    env.get("OCAMLPATH"))))
    args.output.mkdir(parents=True, exist_ok=True)
    selected = [
        (name, source) for name, source in libraries.items()
        if not args.libraries or any(name == prefix or (
            not args.definition and name.startswith(prefix + ".")
        ) for prefix in args.libraries)
    ]

    def check(item):
        return replay_library(*item, args, flags, env)

    good = True
    with ((args.output / "results.jsonl").open("w") as output,
          ThreadPoolExecutor(max_workers=args.jobs) as workers):
        for completed in as_completed([workers.submit(check, item) for item in selected]):
            result = completed.result()
            print(json.dumps(result), file=output, flush=True)
            print(f"{result['library']} {result['status']}", flush=True)
            good &= result["status"] == "accepted"
    return 0 if good else 1


if __name__ == "__main__":
    raise SystemExit(main())
