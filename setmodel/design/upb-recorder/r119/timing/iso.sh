#!/bin/bash
# usage: iso.sh TAG file1 file2 ...   (run from setmodel/; isolated compile, output to scratch, 2 runs each)
eval $(opam env --switch=rocq-dev --set-switch); export OCAMLPATH=/home/rocq4lean/wt-setmodel-m6/template:$OCAMLPATH
S=/tmp/claude-1004/-home-rocq4lean/920c3ea4-028b-4634-897e-fde0276c3331/scratchpad/r119/timing
TAG=$1; shift
for f in "$@"; do for r in 1 2; do
  /usr/bin/time -f "$TAG $f run$r %U user %e real %M KB" rocq c $(grep -v '^#' metarocq-config) -R theories MetaRocq.SetModel theories/$f.v -o $S/out/$f.vo > $S/log_$f.txt 2>&1; grep "^$TAG" $S/log_$f.txt >> $S/$TAG.txt
done; done
rm -rf $S/out/*
echo DONE >> $S/$TAG.txt
