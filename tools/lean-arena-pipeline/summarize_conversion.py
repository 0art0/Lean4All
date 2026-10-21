#!/usr/bin/env python3
"""Summarize conversion-<suite>-<mode>.tsv files written by compare_conversion.sh.

usage: summarize_conversion.py SUITE MODE [--per-test]
"""
import os, re, sys

P = "/home/rocq4lean/lean-arena-pipeline"
SUMMARY = re.compile(
    r"(\d+) calls; view (\d+) true (\d+) false in ([\d.]+)s \(max ([\d.]+)s\); "
    r"partial (\d+) true (\d+) false (\d+) none (\d+) timeout (\d+) untranslatable "
    r"in ([\d.]+)s \(max ([\d.]+)s\), translation ([\d.]+)s; (\d+) disagreements")
FIELDS = ["calls", "view_true", "view_false", "view_time", "view_max",
          "partial_true", "partial_false", "partial_none", "partial_timeout",
          "partial_untranslatable", "partial_time", "partial_max",
          "translation", "disagreements"]


def expected(suite, name, kind):
    if suite == "tutorial":
        return "accept" if kind == "good" else "reject"
    yaml = os.path.join(P, "lean-kernel-arena/tests", suite, name + ".yaml")
    try:
        for line in open(yaml):
            if line.startswith("outcome:"):
                return line.split(":", 1)[1].strip()
    except OSError:
        pass
    return "?"


def main():
    suite, mode = sys.argv[1], sys.argv[2]
    rows = [l.rstrip("\n").split("\t")
            for l in open(os.path.join(os.environ.get("METALEAN_RESULTS_ROOT", P), f"conversion-{suite}-{mode}.tsv"))]
    total = dict.fromkeys(FIELDS, 0.0)
    outcomes = {}
    reached = 0
    per = []
    for r in rows:
        name, kind, code, wall = r[0], r[1], int(r[2]), float(r[3])
        verdict = r[4] if len(r) > 4 else ""
        want = expected(suite, name, kind)
        got = {0: "accept", 1: "reject", 2: "decline", 124: "timeout"}.get(code, f"exit {code}")
        stage = ("MetaLean" if "MetaLean" in verdict and "before" not in verdict
                 else "import" if verdict else "none")
        key = ("correct" if got == want or (want == "either" and got in ("accept", "reject")) else got if got in ("timeout", "decline") else "wrong", stage)
        outcomes[key] = outcomes.get(key, 0) + 1
        m = SUMMARY.search(r[5]) if len(r) > 5 else None
        if m:
            reached += 1
            vals = dict(zip(FIELDS, map(float, m.groups())))
            for k in FIELDS:
                total[k] = max(total[k], vals[k]) if k.endswith("_max") else total[k] + vals[k]
            per.append((name, want, got, wall, vals))
        else:
            per.append((name, want, got, wall, None))
    print(f"{suite} [{mode}]: {len(rows)} tests, {reached} reached the conversion summary")
    for (k, stage), n in sorted(outcomes.items()):
        print(f"  {k:8s} decided at {stage:8s}: {n}")
    print("  totals: " + ", ".join(
        f"{k}={total[k]:.6f}" if "time" in k or k.endswith("max") or k == "translation"
        else f"{k}={int(total[k])}" for k in FIELDS))
    if "--per-test" in sys.argv:
        for name, want, got, wall, vals in per:
            if vals:
                print(f"  {name:40s} {want:7s} {got:8s} wall {wall:8.3f}s calls {int(vals['calls']):5d} "
                      f"view {vals['view_time']:.6f}s partial {vals['partial_time']:.6f}s "
                      f"none {int(vals['partial_none'])} timeout {int(vals['partial_timeout'])} "
                      f"disagree {int(vals['disagreements'])}")
            else:
                print(f"  {name:40s} {want:7s} {got:8s} wall {wall:8.3f}s (no summary)")


main()
