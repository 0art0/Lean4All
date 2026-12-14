#!/usr/bin/env bash
# Run the Rocq4All extracted checker on one Lean Kernel Arena input.
# Exit codes follow the arena: 0 accept, 1 reject, 2 decline.
set -uo pipefail
P="${ROCQ4ALL_PIPELINE:-/home/rocq4lean/lean-arena-pipeline}"
input="${1:-${IN:-}}"
[[ -n "$input" && -f "$input" ]] || { echo "Input file not found: $input" >&2; exit 3; }

# ROCQ4ALL_IMPORT=direct reads the NDJSON straight into Template syntax with
# Rocq4All's tools/lean-template-import, bypassing Lean Import and the Rocq kernel.
if [[ "${ROCQ4ALL_IMPORT:-host}" == direct ]]; then
  [[ -n "${ROCQ4ALL_MEMORY_KB:-}" ]] && ulimit -v "$ROCQ4ALL_MEMORY_KB"
  exec bash "${ROCQ4ALL_SOURCE:-/home/rocq4lean/MetaLean}/tools/lean-template-import/run.sh" "$input"
fi

tmp_root="${ROCQ4ALL_TMP_ROOT:-${TMPDIR:-/tmp}}"; mkdir -p "$tmp_root"
tmpdir="$(mktemp -d "$tmp_root/rocq4all.XXXXXX")"
echo "Temporary checker directory: $tmpdir" >&2
[[ "${ROCQ4ALL_KEEP_TMP:-1}" == 0 ]] && trap 'rm -rf "$tmpdir"' EXIT

# NDJSON exports go through rocq-lean-arena's converter to the legacy format,
# which tolerates sparse ids; legacy exports are used as they are.
legacy="$input"
if [[ "$(sed -n '/[^[:space:]]/{p;q;}' "$input")" == \{* ]]; then
  legacy="$tmpdir/input.lean-export"
  python3 "$P/rocq-lean-arena/checkers/rocq-lean-import/scripts/ndjson_to_lean_export.py" \
    "$input" "$legacy" >"$tmpdir/adapter.stdout" 2>"$tmpdir/adapter.stderr"
  status=$?
  if [[ $status -eq 10 ]]; then cat "$tmpdir/adapter.stderr" >&2; exit 1; fi
  if [[ $status -ne 0 ]]; then
    cat "$tmpdir/adapter.stderr" >&2; echo "Declining: NDJSON adapter failed." >&2; exit 2
  fi
fi

escaped="${legacy//\\/\\\\}"; escaped="${escaped//\"/\\\"}"
{
  echo 'From LeanImport Require Import Lean.'
  echo 'From Rocq4AllArena Require Import Loader.'
  echo "Set Lean Error Mode \"${ROCQ4ALL_LEAN_ERROR_MODE:-Fail}\"."
  # The importer declares Lean's own recursors; Rocq's generated schemes
  # include eliminations into Prop, which Rocq4All (like Lean) has not.
  [[ "${ROCQ4ALL_ELIMINATION_SCHEMES:-0}" == 1 ]] || echo 'Unset Elimination Schemes.'
  echo "Lean Import \"$escaped\"."
  echo 'Rocq4All Check Library.'
} > "$tmpdir/Check.v"

[[ -n "${ROCQ4ALL_MEMORY_KB:-}" ]] && ulimit -v "$ROCQ4ALL_MEMORY_KB"
# deep Lean terms overflow the default 8 MB stack in the importer
ulimit -s unlimited 2>/dev/null || true
"$P/rocq_arena.sh" compile -q "$tmpdir/Check.v" >"$tmpdir/rocq.stdout" 2>"$tmpdir/rocq.stderr"
status=$?
cat "$tmpdir/rocq.stdout"; cat "$tmpdir/rocq.stderr" >&2
log="$tmpdir/rocq.stdout $tmpdir/rocq.stderr"
if grep -q "Rocq4All: accepted" $log && [[ $status -eq 0 ]]; then echo "verdict: accepted by Rocq4All" >&2; exit 0; fi
if grep -q "Rocq4All: declined" $log; then echo "verdict: declined by Rocq4All's quoter" >&2; exit 2; fi
if grep -q "Rocq4All: rejected" $log; then echo "verdict: rejected by Rocq4All" >&2; exit 1; fi
echo "verdict: rejected before Rocq4All ran (Lean import / Rocq kernel)" >&2
exit 1
