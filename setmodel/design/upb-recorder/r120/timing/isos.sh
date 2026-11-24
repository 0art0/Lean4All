#!/bin/bash
# isos.sh TAG path1 path2 ... : isolation timing of safechecker files (paths relative to safechecker/, without .v)
S=/tmp/claude-1004/-home-rocq4lean/920c3ea4-028b-4634-897e-fde0276c3331/scratchpad/r120
cd /home/rocq4lean/wt-setmodel-m6/safechecker
eval $(opam env --switch=rocq-dev --set-switch); export OCAMLPATH=/home/rocq4lean/wt-setmodel-m6/template:$OCAMLPATH
TAG=$1; shift
FL=$(grep -E "^-(R|Q|I)" _RocqProject | tr "\n" " ")
for f in "$@"; do
  b=$(basename $f)
  for r in 1 2; do
    /usr/bin/time -f "$TAG $b run$r %U user %e real %M KB" -a -o $S/timing/$TAG.txt rocq c -w -deprecated $FL $f.v -o $S/timing/outs/$b.vo > $S/timing/outs/$b.$TAG.$r.log 2>&1 || echo "$TAG $b run$r FAILED" >> $S/timing/$TAG.txt
  done
done
echo DONE >> $S/timing/$TAG.txt
