#!/usr/bin/env python3
"""Rank the latest successful Rocq builds using their existing .aux timings."""

import argparse
import hashlib
import json
from pathlib import Path
import re


ENTRY = re.compile(r'(\d+) (\d+) (\S+) "(.*)"')
METADATA = {"VernacProof", "context_used", "vo_compile_time"}


def read_timings(aux, root):
    source = aux.with_name(aux.name[1:-4] + ".v")
    if not source.is_file():
        return None
    contents = source.read_bytes()
    lines = aux.read_text().splitlines()
    if not lines or len(lines[0].split()) < 2:
        return None
    # Failed/partial builds and timings for an older source are misleading.
    if lines[0].split()[1] != hashlib.md5(contents).hexdigest():
        return None
    if not source.with_suffix(".vo").is_file():
        return None
    try:
        filename = str(source.relative_to(root))
    except ValueError:
        filename = str(source)
    proofs = []
    pending = None
    elapsed = None
    for line in lines[1:]:
        match = ENTRY.fullmatch(line)
        if not match:
            continue
        start, _, key, value = match.groups()
        if key == "proof_build_time":
            pending = {"file": filename, "build_seconds": float(value)}
        elif key == "proof_check_time" and pending and "name" in pending:
            pending.update(
                line=contents.count(b"\n", 0, int(start)) + 1,
                check_seconds=float(value),
                total_seconds=round(pending["build_seconds"] + float(value), 3),
            )
            proofs.append(pending)
            pending = None
        elif key == "vo_compile_time":
            elapsed = float(value)
        elif pending is not None and key not in METADATA:
            pending["name"] = key
    if elapsed is None:
        return None
    return {"file": filename, "compile_seconds": elapsed}, proofs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paths", nargs="*", type=Path,
                        help="directories to scan (default: this repository)")
    parser.add_argument("--limit", type=int, default=20, help="rows per table; 0 means all")
    parser.add_argument("--json", action="store_true", help="emit machine-readable results")
    parser.add_argument("--files", action="store_true", help="also show whole-file times")
    args = parser.parse_args()
    if args.limit < 0:
        parser.error("--limit must be nonnegative")
    root = Path(__file__).resolve().parents[1]
    auxiliary_files = sorted({p.resolve() for directory in (args.paths or [root])
                              for p in directory.rglob(".*.aux")})
    files, proofs, skipped = [], [], 0
    for aux in auxiliary_files:
        result = read_timings(aux, root)
        if result is None:
            skipped += 1
            continue
        file_time, proof_times = result
        files.append(file_time)
        proofs.extend(proof_times)
    files.sort(key=lambda row: row["compile_seconds"], reverse=True)
    proofs.sort(key=lambda row: row["total_seconds"], reverse=True)
    count = args.limit or None
    if args.json:
        print(json.dumps({"files": files[:count], "proofs": proofs[:count],
                          "skipped_stale_or_incomplete": skipped}, indent=2))
        return
    print("Seconds    Build    Check  Proof (location of Qed/Defined)")
    for row in proofs[:count]:
        print(f'{row["total_seconds"]:7.3f}  {row["build_seconds"]:7.3f}'
              f'  {row["check_seconds"]:7.3f}  {row["name"]}'
              f'  {row["file"]}:{row["line"]}')
    if args.files:
        print("\nSeconds  File (includes imports and definition elaboration)")
        for row in files[:count]:
            print(f'{row["compile_seconds"]:7.3f}  {row["file"]}')
    print(f"\nSkipped {skipped} stale, incomplete, or orphaned timing files.")


if __name__ == "__main__":
    main()
