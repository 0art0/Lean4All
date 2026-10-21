#!/bin/bash
# Extract the configured source tree under the shared build lock.
set -euo pipefail
cd "$(dirname "$0")"; . ./rocq_env.sh
exec 9>/home/rocq4lean/.claude/jobs/metalean-rocq-build.lock
flock -w 3600 9 || { echo "LOCK TIMEOUT"; exit 98; }
ulimit -v 16777216
rm -rf out; mkdir -p out
if timeout -k 10 1800 rocq compile -q "${ROCQ_PATHS[@]}" Extract.v > extract.log 2>&1; then
  tail -30 extract.log
else
  status=$?
  tail -50 extract.log
  exit "$status"
fi
# Route precisely the elaborator's computational conversion call through the hook.
python3 - <<'PATCH'
from pathlib import Path
p = Path("out/TemplateAnnotationSearch.ml")
s = p.read_text()
needle = "isconv_term_view cf "
if s.count(needle) != 1:
    raise SystemExit("Expected exactly one elaborator conversion call")
p.write_text(s.replace(needle, "Conversion_hook.isconv_term_view cf "))
PATCH
printf '%s\n' "$ML" > out/SOURCE_TREE
if git -C "$ML" rev-parse HEAD > out/SOURCE_REVISION 2>/dev/null; then :
else cat "$ML/SNAPSHOT_REVISION" > out/SOURCE_REVISION; fi
printf 'Extracted direct kernel and bounded checkers from %s (%s)\n' "$ML" "$(cat out/SOURCE_REVISION)"
