#!/bin/bash
# Build the configured MetaLean source closure under the shared lock.
set -euo pipefail
P=/home/rocq4lean/lean-arena-pipeline
export OPAMSWITCH=rocq-dev OPAM_SWITCH_PREFIX=/opt/opam/rocq-dev PATH=/opt/opam/rocq-dev/bin:$PATH
exec 9>/home/rocq4lean/.claude/jobs/metalean-rocq-build.lock
flock -w 7200 9 || { echo "LOCK TIMEOUT"; exit 98; }
ulimit -v 16777216
ML="${METALEAN_SOURCE:-/home/rocq4lean/MetaLean}"
ROCQ4ALL_TEMPLATE_DIR="$ML/template"
[[ -d "$ROCQ4ALL_TEMPLATE_DIR" ]] || ROCQ4ALL_TEMPLATE_DIR="$ML/template-rocq"
export OCAMLPATH="$ROCQ4ALL_TEMPLATE_DIR"
timeout -k 10 14400 make -C "$ML/pcuic" -f Makefile.rocq -j4 || { echo "=== PCUIC FAILED"; exit 1; }
checker_targets=$(python3 "$(dirname "$0")/../checker_layout.py" --root "$ML" --targets \
  TemplateIndCheck PCUICUncheckedGuard TemplateConversionTwoContexts \
  TemplateNestedKernel TemplateDirectUnguardedGuard) || exit 1
mapfile -t checker_target_args <<< "$checker_targets"
timeout -k 10 14400 make -C "$ML/safechecker" -f Makefile.safechecker -j4 "${checker_target_args[@]}"
echo "Checker source closure built: $ML"
