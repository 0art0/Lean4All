#!/bin/bash
# Build the configured MetaLean source closure under the shared lock.
set -euo pipefail
P=/home/rocq4lean/lean-arena-pipeline
export OPAMSWITCH=rocq-dev OPAM_SWITCH_PREFIX=/opt/opam/rocq-dev PATH=/opt/opam/rocq-dev/bin:$PATH
exec 9>/home/rocq4lean/.claude/jobs/metalean-rocq-build.lock
flock -w 7200 9 || { echo "LOCK TIMEOUT"; exit 98; }
ulimit -v 16777216
ML="${METALEAN_SOURCE:-/home/rocq4lean/MetaLean}"
export OCAMLPATH="$ML/template-rocq"
timeout -k 10 14400 make -C "$ML/pcuic" -f Makefile.rocq -j4 || { echo "=== PCUIC FAILED"; exit 1; }
timeout -k 10 14400 make -C "$ML/safechecker" -f Makefile.safechecker -j4 \
  theories/TemplateIndCheck.vo theories/GuardChecker/PCUICUncheckedGuard.vo theories/TemplateConversionTwoContexts.vo \
  theories/TemplateNestedKernelEnvironment.vo theories/GuardChecker/TemplateDirectUnguardedGuard.vo
echo "Checker source closure built: $ML"
