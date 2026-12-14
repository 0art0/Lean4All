#!/usr/bin/env bash
# Link these sources into the working directory, which keeps the clones,
# toolchains, build outputs and results the scripts expect next to them.
set -euo pipefail
S=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
P=${ROCQ4ALL_PIPELINE:-/home/rocq4lean/lean-arena-pipeline}
git -C "$S" ls-files -z . | while IFS= read -r -d '' f; do
  mkdir -p "$P/$(dirname "$f")"
  ln -sfn "$S/$f" "$P/$f"
done
echo "linked $S into $P"
