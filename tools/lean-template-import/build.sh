#!/usr/bin/env bash
# Build pipeline/checker.exe, which reads Lean exports and rocq4all files
# alike.  The theories must be built first (`make` at the top level, at
# least the export and safechecker libraries); the extraction runs here.
# ROCQ4ALL_SWITCH selects an opam switch (default: the current one).
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
root=$(cd -- "$here/../.." && pwd)
if [[ -n "${ROCQ4ALL_SWITCH:-}" ]]; then
  eval "$(opam env --switch="$ROCQ4ALL_SWITCH" --set-switch)"
fi
make -C "$root/pipeline" checker.exe
printf 'Executable: %s\n' "$root/pipeline/checker.exe"
