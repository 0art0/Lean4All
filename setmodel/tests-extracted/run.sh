#!/bin/bash
# Opt-in extracted check of cs_accept (run 154); see README.md.
# usage (from setmodel/): bash tests-extracted/run.sh [BUILD_DIR]
# Needs tests-long/ConvSpecDefs.vo and the theories built.  Build products go to BUILD_DIR
# only (default ${TMPDIR:-/tmp}/check-cs-extracted); about 0.5 GB disk, 18 GB RAM, ~25 min.
set -e
SM=$(cd "$(dirname "$0")/.." && pwd)
B=${1:-${TMPDIR:-/tmp}/check-cs-extracted}
rm -rf "$B"; mkdir -p "$B/ext"
cd "$SM"
A=($(grep -v '^#' metarocq-config) -R theories MetaRocq.SetModel -R tests MetaRocq.SetModel -Q tests-long "" -Q "$B" "")
cp tests-extracted/CsList.v "$B/"
T0=$(date +%s)
rocq c "${A[@]}" "$B/CsList.v" -o "$B/CsList.vo" > "$B/list.out"
python3 tests-extracted/gen.py "$B/list.out" "$B/CsExt.v" "$B/ext"
rocq c "${A[@]}" "$B/CsExt.v" -o "$B/CsExt.vo" > "$B/assumptions.out"
cat "$B/assumptions.out"
if grep -qE "^ *(Z|C|F)\." "$B/assumptions.out"; then echo "unexpected functor parameter in assumptions"; exit 1; fi
cp ../pipeline/byte_string.ml tests-extracted/main.ml "$B/ext/"
T1=$(date +%s)
cd "$B/ext"
ulimit -s unlimited
P=rocq-runtime.kernel,unix,zarith
ocamlfind ocamlopt -w -a -package $P -c $(ocamlfind ocamldep -sort *.mli *.ml)
ocamlfind ocamlopt -w -a -package $P -linkpkg $(ocamlfind ocamldep -sort *.ml | sed 's/\.ml/.cmx/g') -o ../cs.exe
T2=$(date +%s)
echo "extraction $((T1-T0)) s, ocamlopt $((T2-T1)) s"
../cs.exe
