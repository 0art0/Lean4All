#!/usr/bin/env bash
set -euo pipefail
pipeline=${METALEAN_PIPELINE:-/home/rocq4lean/lean-arena-pipeline}
exe=${ROCQ4ALL_DIRECT_IMPORTER:-$pipeline/direct-template-build/_build/default/importer/main.exe}
args=()
[[ -z "${METALEAN_BISECT:-}" ]] || args+=(--bisect)
[[ -x "$exe" ]] || { echo "Build the direct importer with tools/lean-template-import/build.sh" >&2; exit 2; }
ulimit -s unlimited 2>/dev/null || true
exec "$exe" "${args[@]}" "$@"
