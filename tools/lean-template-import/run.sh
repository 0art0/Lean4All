#!/usr/bin/env bash
# Check a Lean export (or a rocq4all file) with pipeline/checker.exe:
#   run.sh [checker options] INPUT [OUTPUT]
# Exit codes: 0 accept, 1 reject, 2 declined or parse error, 3 usage.
# METALEAN_BISECT=1 adds --bisect.  ROCQ4ALL_CHECKER selects another binary.
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
exe=${ROCQ4ALL_CHECKER:-$here/../../pipeline/checker.exe}
args=()
[[ -z "${METALEAN_BISECT:-}" ]] || args+=(--bisect)
[[ -x "$exe" ]] || { echo "Build the checker with tools/lean-template-import/build.sh" >&2; exit 2; }
# The translation of a Lean export recurses deeply.
ulimit -s unlimited 2>/dev/null || true
exec "$exe" ${args[@]+"${args[@]}"} "$@"
