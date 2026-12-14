#!/usr/bin/env bash
# Check that the pipeline's pieces are built: the patched extraction
# plugin, the extracted checker with its Rocq plugin, and rocq-lean-import.
set -euo pipefail
P="${ROCQ4ALL_PIPELINE:-/home/rocq4lean/lean-arena-pipeline}"
for f in "$P/plugin/_build/install/default/lib/rocq4all-arena/META" \
         "$P/plugin/theories/Loader.vo" \
         "$P/rocq-lean-import/src/Lean.vo" \
         "$P/rocq-lean-arena/checkers/rocq-lean-import/scripts/ndjson_to_lean_export.py"; do
  [[ -e "$f" ]] || { echo "missing $f; run $P/build_all.sh" >&2; exit 1; }
done
echo "rocq4all checker is available."
