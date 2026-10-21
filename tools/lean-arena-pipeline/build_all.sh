#!/bin/bash
# Build every piece of the MetaLean / Lean Kernel Arena pipeline, in order.
#
#   1. METALEAN_SOURCE  configured source tree, rebuilt incrementally
#   2. extraction-plugin/  Rocq's extraction plugin with the polyprop patch
#   3. findlib/         findlib override that makes rocq load that plugin
#   4. extraction/      OCaml extraction of the checker (extraction/out)
#   5. rocq-lean-import/   the Lean importer, built against the same switch
#   6. plugin/          the extracted checker + quoter as a Rocq plugin
#   7. lean-kernel-arena/checkers/metalean*   the arena checker definition
#
# Usage: build_all.sh [--snapshot REV]
#   --snapshot REV  replace metalean/ by `git archive REV` of the MetaLean
#                   repository (a full rebuild, several hours); without it the
#                   source selected by METALEAN_SOURCE (default: MetaLean checkout)
#                   is rebuilt incrementally.
set -euo pipefail
P=/home/rocq4lean/lean-arena-pipeline
ML_REPO=/home/rocq4lean/MetaLean
LOCK=/home/rocq4lean/.claude/jobs/metalean-rocq-build.lock
export OPAMSWITCH=rocq-dev OPAM_SWITCH_PREFIX=/opt/opam/rocq-dev PATH=/opt/opam/rocq-dev/bin:$PATH

step() { echo; echo "=== $*"; }

if [[ "${1:-}" == "--snapshot" ]]; then
  rev="${2:?revision}"
  step "1. snapshot MetaLean at $rev"
  rm -rf "$P/metalean"; mkdir -p "$P/metalean"
  git -C "$ML_REPO" archive "$rev" | tar -x -C "$P/metalean"
  export METALEAN_SOURCE="$P/metalean"
  echo "$rev" > "$P/metalean/SNAPSHOT_REVISION"
  (cd "$P/metalean" && ./configure.sh local)
  # A fresh snapshot has no compiled dependencies; build_snapshot.sh only
  # makes pcuic and safechecker, which load utils, common, template-rocq
  # and template-pcuic from the snapshot.
  (exec 9>"$LOCK"; flock -w 7200 9; make -C "$P/metalean" -j4 template-pcuic)
fi

ML_SOURCE="${METALEAN_SOURCE:-$ML_REPO}"
export METALEAN_SOURCE="$ML_SOURCE"
step "1. build the checker's closure in $ML_SOURCE"
for d in pcuic safechecker; do (cd "$ML_SOURCE/$d" && make _RocqProject >/dev/null); done
(cd "$ML_SOURCE/pcuic" && rocq makefile -f _RocqProject -o Makefile.rocq >/dev/null)
(cd "$ML_SOURCE/safechecker" && rocq makefile -f _RocqProject -o Makefile.safechecker >/dev/null)
"$P/build_snapshot.sh"

step "2. patched extraction plugin"
(cd "$P/extraction-plugin" && dune build --profile release)

step "3. findlib override"
mkdir -p "$P/findlib/rocq-runtime"
{ echo "directory = \"$OPAM_SWITCH_PREFIX/lib/rocq-runtime\""
  sed "s|directory = \"extraction\"|directory = \"$P/extraction-plugin/_build/default/plugins/extraction\"|" \
    "$OPAM_SWITCH_PREFIX/lib/rocq-runtime/META"; } > "$P/findlib/rocq-runtime/META"

step "4. extraction"
"$P/extraction/extract.sh"
"$P/checker/compile_extracted.sh"

step "5. rocq-lean-import"
flock "$LOCK" make -C "$P/rocq-lean-import" -j4

step "6. Rocq plugin"
(cd "$P/plugin" && dune build --profile release)
flock "$LOCK" "$P/rocq_arena.sh" compile "$P/plugin/theories/Loader.v"

step "7. arena checker"
cp -L "$P/arena-checker/metalean.yaml" "$P/lean-kernel-arena/checkers/"
rm -rf "$P/lean-kernel-arena/checkers/metalean"
cp -RL "$P/arena-checker/metalean" "$P/lean-kernel-arena/checkers/"
# lka.py runs the copy build-checker makes, not checkers/metalean itself
(cd "$P/lean-kernel-arena" && "$P/venv/bin/python" lka.py build-checker metalean)
echo; echo "pipeline built."
