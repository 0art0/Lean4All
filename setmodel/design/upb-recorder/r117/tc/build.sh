#!/bin/zsh
S=/tmp/claude-1004/-home-rocq4lean/920c3ea4-028b-4634-897e-fde0276c3331/scratchpad/r117
eval $(opam env --switch=rocq-dev --set-switch)
export OCAMLPATH=/home/rocq4lean/wt-setmodel-m6/template:$OCAMLPATH
ulimit -s unlimited
P=rocq-runtime.kernel,unix,zarith
cd $S/rec/ext
CMX=$(ocamlfind ocamldep -sort *.ml | sed 's/\.ml/.cmx/g' | tr ' ' '\n' | grep -v '^main3.cmx$' | tr '\n' ' ')
cd $S/tc
ocamlfind ocamlopt -w -a -package $P -I $S/rec/ext -c tc.ml && (cd $S/rec/ext && ocamlfind ocamlopt -w -a -package $P -linkpkg ${=CMX} $S/tc/tc.cmx -o $S/tc/tc.exe)
echo BUILD EXIT $?
