import argparse
from bisect import bisect_left, bisect_right
from collections import Counter
from functools import cache
import heapq
import json
from pathlib import Path
import re
import struct
import subprocess
import sys

parser = argparse.ArgumentParser(description="Symbolize a sampled Template-first run.")
parser.add_argument("run", type=Path)
parser.add_argument("--replay-cases", action="store_true", help="Profile the 20 slowest checks.")
parser.add_argument("--exact-symbols", action="store_true", help="Keep OCaml symbol suffixes.")
args = parser.parse_args()
root = args.run.resolve()
checkpoints = []
for line in (root / "cslib_full.log").read_text().splitlines():
    if match := re.match(r"template-first (\S+) elapsed_seconds=([\d.]+) source=(\d+)", line):
        checkpoints.append((match[1], float(match[2]), int(match[3])))
phases = {kind: seconds for kind, seconds, _ in checkpoints}

translation_windows = [
    (source, seconds) for kind, seconds, source in checkpoints
    if kind in {"translating", "translated"}
]
window_ends = [seconds for _, seconds in translation_windows]

maps = []
for line in (root / "samples.maps").read_text().splitlines():
    start_end, mode, offset, _dev, _inode, *name = line.split(maxsplit=5)
    if "x" not in mode:
        continue
    start, end = map(lambda value: int(value, 16), start_end.split("-"))
    maps.append((start, end, int(offset, 16), name[0] if name else "anonymous"))

def symbols(path):
    # The runner keeps a copy of the exact sampled checker with the artifacts.
    cmd = ["nm", "-nS", "--defined-only"]
    if Path(path).name == "fast_checker":
        path = str(root / "fast_checker")
    else:
        cmd.append("-D")
    if not Path(path).is_file():
        return [], []
    result = subprocess.run(cmd + [path], capture_output=True, text=True, check=True)
    by_address = {}
    for line in result.stdout.splitlines():
        fields = line.split()
        if len(fields) != 4 or fields[2].lower() not in ("t", "w", "i"):
            continue
        address, size = (int(value, 16) for value in fields[:2])
        if size:
            by_address[address] = (size, fields[3].partition("@")[0])
    pairs = sorted(by_address.items())
    return [address for address, _ in pairs], [entry for _, entry in pairs]

tables = {path: symbols(path) for _, _, _, path in maps}

@cache
def resolve(pc):
    for start, end, offset, path in maps:
        if start <= pc < end:
            address = pc - start + offset
            addresses, entries = tables[path]
            index = bisect_right(addresses, address) - 1
            if index >= 0:
                size, name = entries[index]
                if address < addresses[index] + size:
                    if name.startswith("caml") and not args.exact_symbols:
                        return re.sub(r"_\d+$", "", name)
                    return name
            return Path(path).name + " (unresolved)"
    return "(unmapped)"

def category(name):
    if name.startswith("caml") and "__" in name:
        return name[4:].split("__", 1)[0]
    if (re.search(r"(^|_)(mark|sweep|minor|major|oldify|compact|page_table|statmemprof)(_|$)", name)
        or name in {"do_some_marking", "caml_darken", "caml_fl_allocate", "caml_fl_merge_block",
                    "caml_fl_merge_block_caml", "caml_alloc_shr", "caml_alloc_small_dispatch"}):
        return "OCaml GC and heap"
    return "C runtime and native libraries"

# The first replay event pins the OCaml clock to absolute timestamps.
progress = root / "cslib_full.progress.jsonl"
clock_origin = None
if progress.exists():
    with progress.open() as stream:
        if line := stream.readline():
            row = json.loads(line)
            clock_origin = row["timestamp_unix_seconds"] - row["elapsed_seconds"]

data = (root / "samples.bin").read_bytes()
limit = len(data) - len(data) % 16
if limit == 0:
    sys.exit("Waiting for CPU samples.")
if clock_origin is None:
    clock_origin = struct.unpack_from("=Q", data)[0] / 1e9 - 0.010
buckets = {}
translation_buckets = {}

for ns, pc in struct.iter_unpack("=QQ", memoryview(data)[:limit]):
    elapsed = ns / 1e9 - clock_origin
    if elapsed < phases.get("parsed", float("inf")):
        phase = "parse"
    elif elapsed < phases.get("translated", float("inf")):
        phase = "translate"
        index = bisect_right(window_ends, elapsed)
        translation_buckets.setdefault(index, Counter())[pc] += 1
    elif elapsed < phases.get("check-finished", float("inf")):
        phase = "replay"
    else:
        phase = "after replay"
    buckets.setdefault(phase, Counter())[pc] += 1

def phase_profile():
    for phase, pcs in buckets.items():
        samples = Counter()
        for pc, count in pcs.items():
            samples[resolve(pc)] += count
        total = sum(samples.values())
        modules = Counter()
        for name, count in samples.items():
            modules[category(name)] += count
        print(f"{phase}: {total:,} samples at approximately 10 ms CPU intervals")
        for title, counts, count in (("Groups", modules, 12), ("Leaf symbols", samples, 28)):
            print(f"  {title}")
            for name, n in counts.most_common(count):
                print(f"    {100 * n / total:5.1f}%  {n:7,d}  {name}")

    if translation_buckets:
        print("\nTranslation by source window")
        for index, pcs in sorted(translation_buckets.items()):
            start = translation_windows[index - 1][0] + 1 if index else 1
            end = f"{translation_windows[index][0]:,}" if index < len(translation_windows) else "in progress"
            samples = Counter()
            for pc, count in pcs.items():
                samples[resolve(pc)] += count
            total = sum(samples.values())
            print(f"  {start:,}–{end}: {total:,} samples")
            for name, count in samples.most_common(8):
                print(f"    {count / total:6.1%}  {name}")


def replay_cases():
    with progress.open() as stream:
        cases = heapq.nlargest(20, (
            (row["declaration_seconds"], row["timestamp_unix_seconds"], row["checked_prefix"],
             row["qualified_declaration"])
            for line in stream if (row := json.loads(line))["event"] == "checked"
        ), key=lambda row: row[0])

    samples = sorted(struct.iter_unpack("=QQ", memoryview(data)[:limit]))
    times = [ns for ns, _ in samples]
    for elapsed, end, ordinal, name in cases:
        first = bisect_left(times, (end - elapsed) * 1e9)
        last = bisect_left(times, end * 1e9)
        counts = Counter(resolve(pc) for _, pc in samples[first:last])
        total = sum(counts.values())
        print(f"{ordinal:,}  {elapsed:.3f}s  {total:,} samples  {name}")
        for symbol, count in counts.most_common(8):
            print(f"    {count/total:6.1%}  {count:5,d}  {symbol}")


if args.replay_cases:
    replay_cases()
else:
    phase_profile()
