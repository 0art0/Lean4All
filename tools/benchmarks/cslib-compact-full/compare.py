import argparse
from collections import defaultdict
import hashlib
from itertools import zip_longest
import json
from pathlib import Path
import re

parser = argparse.ArgumentParser(description="Compare two completed Template-first runs.")
parser.add_argument("baseline", type=Path)
parser.add_argument("run", type=Path)
args = parser.parse_args()
baseline, root = args.baseline, args.run
quotients = {'["Quot"]@0', '["Quot","mk"]@0', '["Quot","lift"]@0', '["Quot","ind"]@0'}

input_hashes = [(directory / "input.sha256").read_text().split()[0] for directory in (baseline, root)]
if input_hashes[0] != input_hashes[1]:
    raise SystemExit("The two runs used different NDJSON exports.")

def artifact(directory, suffix):
    return directory / f"cslib_full.{suffix}"

def phase_rows(directory):
    pattern = r"^template-first (\S+) elapsed_seconds=([\d.]+) source=(\d+) translated=(\d+) checked=(\d+)"
    return [(kind, float(seconds), int(source), int(translated), int(checked))
            for kind, seconds, source, translated, checked
            in re.findall(pattern, artifact(directory, "log").read_text(), re.M)]

def totals(directory):
    phases = {kind: seconds for kind, seconds, *_ in phase_rows(directory)}
    log = artifact(directory, "time").read_text()
    wall = 0.0
    for part in re.search(r"Elapsed \(wall clock\) time \(h:mm:ss or m:ss\):\s+([0-9:.]+)", log)[1].split(":"):
        wall = wall * 60 + float(part)
    user = float(re.search(r"User time \(seconds\):\s+([\d.]+)", log)[1])
    system = float(re.search(r"System time \(seconds\):\s+([\d.]+)", log)[1])
    rss = int(re.search(r"Maximum resident set size \(kbytes\):\s+(\d+)", log)[1])
    return {"parse_s": phases["parsed"], "translate_s": phases["translated"] - phases["parsed"],
            "replay_s": phases["check-finished"] - phases["translated"], "wall_s": wall,
            "user_s": user, "system_s": system, "peak_rss_gib": rss / 1024**2}

def decode_ocaml_string(raw):
    escapes = {b"n": b"\n", b"r": b"\r", b"t": b"\t", b"b": b"\b"}
    return re.sub(rb"\\([0-9]{3}|.)",
        lambda m: bytes([int(m[1])]) if len(m[1]) == 3 else escapes.get(m[1], m[1]), raw[1:-1]).decode()

def constants(directory):
    names = set()
    with artifact(directory, "constants.tsv").open("rb") as stream:
        for record in stream:
            _, name, *_ = record.split(b"\t")
            names.add(decode_ocaml_string(name))
    return names

def events(directory):
    names = constants(directory)
    with artifact(directory, "progress.jsonl").open() as stream:
        for line in stream:
            row = json.loads(line)
            if row["event"] == "checked":
                name = row["qualified_declaration"]
                kind = ("constant" if name in names else
                        "quotient primitive" if row["declaration"] in quotients else "inductive block")
                yield name, row["declaration_seconds"], kind

before, after = map(totals, (baseline, root))
for directory in (baseline, root):
    verdict = artifact(directory, "verdict").read_text().strip()
    code = int(artifact(directory, "exit").read_text())
    print(f"{directory.name}: {verdict} (exit {code})")
    if verdict != "ACCEPT" or code != 0:
        raise SystemExit(f"{directory}: expected ACCEPT and exit 0")
    for line in artifact(directory, "log").read_text().splitlines():
        if line.startswith(("fast_checker ", "checked-index ")):
            print(f"  {line}")

print("\nMetric                       Baseline          Compact       Change")
for name, old in before.items():
    new = after[name]
    print(f"{name:<24} {old:13,.3f} {new:16,.3f} {(new / old - 1):+12.2%}")

samples = defaultdict(list)
offsets = defaultdict(list)
changes = []
digest = hashlib.sha256()
for i, (pair_before, pair_after) in enumerate(zip_longest(events(baseline), events(root)), 1):
    if pair_before is None or pair_after is None:
        raise ValueError(f"Different counts at declaration {i}")
    name, a, kind = pair_before
    other, b, other_kind = pair_after
    if (name, kind) != (other, other_kind):
        raise ValueError(f"Mismatch at declaration {i}: {(name, kind)} versus {(other, other_kind)}")
    digest.update(json.dumps(name, ensure_ascii=True).encode() + b"\n")
    samples[kind].append((a, b))
    offsets[(i - 1) // 50000].append((a, b))
    changes.append((b - a, b, a, i, name, kind))
print(f"\nIdentical ordered replay of {len(changes):,} declarations")
print(f"Ordered name SHA-256 {digest.hexdigest()}")

def describe(label, rows):
    a, b = [sorted(side) for side in zip(*rows)]
    print(f"  {label} ({len(rows):,}): {sum(a):,.3f}s -> {sum(b):,.3f}s, "
          f">1s {sum(t > 1 for t in a):,} -> {sum(t > 1 for t in b):,}")
    if len(rows) >= 100:
        for p in (50, 95, 99, 99.9):
            old, new = (side[round((len(side) - 1) * p / 100)] * 1000 for side in (a, b))
            print(f"    p{p}: {old:,.3f} -> {new:,.3f} ms")

print("\nReplay by declaration kind")
for k, rows in sorted(samples.items()):
    describe(k, rows)
print("\nReplay by declaration ordinal")
for k, rows in sorted(offsets.items()):
    describe(f"{k * 50000 + 1:,}–{k * 50000 + len(rows):,}", rows)

slowest = sorted(changes, key=lambda row: row[1], reverse=True)
spent = sum(row[1] for row in slowest)
if spent:
    print("\nShare of measured replay time")
    for n in (10, 50, 100, 1000):
        s = sum(row[1] for row in slowest[:n])
        print(f"  Slowest {n:,}: {s:,.3f}s, {s/spent:.1%}")
for label, rows in (
    ("Slowest checks", slowest),
    ("Largest replay regressions", sorted(changes, reverse=True)),
    ("Largest replay improvements", sorted(changes)),
):
    print(f"\n{label}")
    for delta, b, a, i, name, kind in rows[:20]:
        print(f"  {i:7,d} {a:9.3f}s -> {b:9.3f}s ({delta:+9.3f}s) {name}")

print("\nReplay families aggregated over universe masks")
families = defaultdict(list)
for row in slowest:
    _, _, _, _, name, kind = row
    if kind == "constant":
        family = re.sub(r"@\d+$", "", name)
        families[family].append(row)
ranked_families = sorted(families.items(), key=lambda pair: sum(row[1] for row in pair[1]), reverse=True)
for name, rows in ranked_families[:20]:
    old, new = (sum(row[column] for row in rows) for column in (2, 1))
    print(f"  {len(rows):3d} checks {old:9.3f}s -> {new:9.3f}s {name}")

print("\nNative worker timers and outer replay")
for directory, totals_row in ((baseline, before), (root, after)):
    fast = fallback = 0.0
    count = 0
    with artifact(directory, "constants.tsv").open("rb") as stream:
        for record in stream:
            _, _, _, fast_s, fallback_s, _ = record.split(b"\t")
            fast += float(fast_s)
            fallback += float(fallback_s)
            count += 1
    remainder = totals_row["replay_s"] - fast - fallback
    print(f"  {directory.name}: {count:,} timed constants, fast {fast:,.3f}s, "
          f"fallback {fallback:,.3f}s, remainder {remainder:,.3f}s")
    print("    Remainder includes inductives, quotient primitives, setup outside the worker, and progress logging.")

def translation_intervals(directory):
    start = end = 0
    for kind, elapsed, source, *_ in phase_rows(directory):
        if kind == "parsed":
            start = elapsed
        elif kind in {"translating", "translated"}:
            yield (end + 1, source), elapsed - start
            start, end = elapsed, source

print("\nSlowest translation intervals by source ordinal, including final preparation")
baseline_intervals, compact_intervals = map(lambda directory: dict(translation_intervals(directory)), (baseline, root))
for (first, last), elapsed in sorted(compact_intervals.items(), key=lambda row: row[1], reverse=True)[:15]:
    old = baseline_intervals.get((first, last))
    comparison = f"{old:9.3f}s -> " if old is not None else ""
    print(f"  {first:7,d}–{last:7,d}: {comparison}{elapsed:9.3f}s")

print("\nTranslation checkpoints")
for (first, last), elapsed in compact_intervals.items():
    old = baseline_intervals.get((first, last))
    comparison = f"{old:9.3f}s -> " if old is not None else ""
    print(f"  {first:7,d}–{last:7,d}: {comparison}{elapsed:9.3f}s")

rss_phases = defaultdict(list)
for row in (root / "rss.tsv").read_text().splitlines()[1:]:
    elapsed, checkpoint, rss, *_ = row.split("\t")
    if rss:
        rss_phases[checkpoint].append((float(elapsed), int(rss) / 1024**2))
print("\nRSS samples by most recent phase checkpoint (20s interval)")
for checkpoint, rows in rss_phases.items():
    elapsed, sampled_peak = max(rows, key=lambda row: row[1])
    print(f"  {checkpoint}: {rows[0][1]:.3f} GiB first, {rows[-1][1]:.3f} GiB last, "
          f"{sampled_peak:.3f} GiB sampled RSS peak at {elapsed:.1f}s")
