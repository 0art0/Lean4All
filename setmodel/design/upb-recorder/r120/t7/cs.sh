#!/bin/bash
# cs.sh File... : compile scratch copy $S/t7/nc/File.v (safechecker nested-checker files) against the farm
S=/tmp/claude-1004/-home-rocq4lean/920c3ea4-028b-4634-897e-fde0276c3331/scratchpad/r120
cd /home/rocq4lean/wt-setmodel-m6/safechecker
eval $(opam env --switch=rocq-dev --set-switch); export OCAMLPATH=/home/rocq4lean/wt-setmodel-m6/template:$OCAMLPATH
FL=$(grep -E "^-(R|Q|I)" _RocqProject | sed "s#-R theories/nested-checker MetaRocq.SafeChecker#-R $S/t7/nc MetaRocq.SafeChecker#" | tr "\n" " ")
for f in "$@"; do
/usr/bin/time -f "$f %U user %e real %M KB" rocq c -w -deprecated $FL $S/t7/nc/$f.v > $S/t7/log_$f.txt 2>&1; grep -B3 -A25 "^Error\|user .* real" $S/t7/log_$f.txt | grep -v "^Warning:\|^--$" | tail -40
done
