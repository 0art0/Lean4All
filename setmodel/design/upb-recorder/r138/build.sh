#!/bin/zsh
set -e
R=/tmp/claude-1004/-home-rocq4lean/920c3ea4-028b-4634-897e-fde0276c3331/scratchpad/r138/rec
cd /home/rocq4lean/wt-setmodel-m6/setmodel
eval $(opam env --switch=rocq-dev --set-switch)
export OCAMLPATH=/home/rocq4lean/wt-setmodel-m6/template:$OCAMLPATH
FL=$(grep -E "^-(R|Q)" _RocqProject | tr "\n" " ")
date; timeout 3000 rocq c -w -deprecated $=FL -o $R/Rec138.vo $R/Rec138.v
cp ../pipeline/byte_string.ml $R/main138.ml $R/ext/
cd $R/ext; ulimit -s unlimited
P=rocq-runtime.kernel,unix,zarith
date; ocamlfind ocamlopt -w -a -package $P -c $(ocamlfind ocamldep -sort *.mli *.ml)
ocamlfind ocamlopt -w -a -package $P -linkpkg $(ocamlfind ocamldep -sort *.ml | sed 's/\.ml/.cmx/g') -o $R/rec.exe
date; echo BUILD_OK
