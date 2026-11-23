#!/bin/zsh
cd $1/ext
eval $(opam env --switch=rocq-dev --set-switch)
export OCAMLPATH=/home/rocq4lean/wt-setmodel-m6/template:$OCAMLPATH
ulimit -s unlimited
P=rocq-runtime.kernel,unix,zarith
ocamlfind ocamlopt -w -a -package $P -c $(ocamlfind ocamldep -sort *.mli *.ml) && \
ocamlfind ocamlopt -w -a -package $P -linkpkg $(ocamlfind ocamldep -sort *.ml | sed 's/\.ml/.cmx/g') -o ../rec4.exe
echo BUILD EXIT $?
