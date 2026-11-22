#!/bin/zsh
# run 109 upb recorder: extract the per-arg n9 check on the real block, parameterised by the
# upb oracle, and compile an OCaml driver that logs every (s, s') query.
# usage: build.sh OUTDIR   (then: OUTDIR/rec.exe CERTFILE, CERTFILE = lines "mk [..] | mk [..]")
# cost (run 109): rocq extraction ~1 min, ocamlopt ~19 min (PCUICNativeTypingData.ml is 99 MB,
# ~8 GB RSS), run: prep 65 s + ~1 s per oracle.
set -e
O=${1:?outdir}; mkdir -p $O/ext
H=$(cd $(dirname $0) && pwd)
cd $H/../..
eval $(opam env --switch=rocq-dev --set-switch)
export OCAMLPATH=$PWD/../template:$OCAMLPATH
sed "s#UPB_REC_OUT#$O/ext#" $H/Rec.v > $O/Rec.v
rocq c $(grep -v '^#' metarocq-config) -R theories MetaRocq.SetModel $O/Rec.v -o $O/Rec.vo
cp ../pipeline/byte_string.ml $H/main.ml $O/ext/
sed -i 's/\bX2\./Rec./g' $O/ext/main.ml
cd $O/ext; ulimit -s unlimited
P=rocq-runtime.kernel,unix,zarith
ocamlfind ocamlopt -w -a -package $P -c $(ocamlfind ocamldep -sort *.mli *.ml)
ocamlfind ocamlopt -w -a -package $P -linkpkg $(ocamlfind ocamldep -sort *.ml | sed 's/\.ml/.cmx/g') -o ../rec.exe
