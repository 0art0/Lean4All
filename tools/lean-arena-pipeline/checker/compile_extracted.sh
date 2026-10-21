#!/bin/bash
# Compile the extracted checker in dependency order with ocamlfind.
set -u
P=/home/rocq4lean/lean-arena-pipeline
export PATH=/opt/opam/rocq-dev/bin:$PATH OPAMSWITCH=rocq-dev OPAM_SWITCH_PREFIX=/opt/opam/rocq-dev
src=$P/extraction/out; build=$P/checker/_build/extracted
rm -rf $build; mkdir -p $build; cp $src/*.ml $src/*.mli $P/plugin/checker/conversion_hook.ml $build/; cd $build
order=$(ocamlfind ocamldep -sort *.mli *.ml)
for f in $order; do
  ocamlfind ocamlopt -w -a -c -package zarith,unix,rocq-runtime.kernel $f > /dev/null 2> err.txt || { echo "FAILED $f"; head -30 err.txt; exit 1; }
done
echo "compiled $(ls *.cmx | wc -l) modules"
