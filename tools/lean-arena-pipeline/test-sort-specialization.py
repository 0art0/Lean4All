#!/usr/bin/env python3
"""Compile and check concrete sort-specialized programs using a built plugin."""
import argparse
import os
from pathlib import Path
import shutil
import signal
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plugin-lib", type=Path, required=True)
    parser.add_argument("--switch", default="rocq-dev")
    parser.add_argument("--timeout", type=float, default=60)
    args = parser.parse_args()
    if args.timeout <= 0:
        parser.error("--timeout must be positive")
    source = Path(__file__).resolve().parent / "tests"
    cases = [("SortPoly", "rocq"), ("SortPolySProp", "sprop"),
             ("SortPolyConstraints", "rocq")]
    with tempfile.TemporaryDirectory(prefix="sort-specialization-") as directory:
        env = os.environ.copy()
        env["OCAMLPATH"] = os.pathsep.join(filter(None,
            [str(args.plugin_lib.resolve()), env.get("OCAMLPATH")]))
        env.update(METALEAN_CHECKER="nested", METALEAN_TRACE="1", METALEAN_BISECT="1")
        for name, mode in cases:
            shutil.copy2(source / (name + ".v"), directory)
            env["METALEAN_SORT_MODE"] = mode
            process = subprocess.Popen(["opam", "exec", "--switch=" + args.switch,
                "--", "rocq", "compile", name + ".v"], cwd=directory, env=env,
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                start_new_session=True)
            try:
                log, _ = process.communicate(timeout=args.timeout)
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGKILL)
                log, _ = process.communicate()
                raise RuntimeError(name + " timed out\n" + log)
            if process.returncode or "MetaLean: accepted." not in log:
                raise RuntimeError(name + " was not accepted\n" + log)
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
