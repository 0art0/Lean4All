#!/bin/bash
S=/tmp/claude-1004/-home-rocq4lean/920c3ea4-028b-4634-897e-fde0276c3331/scratchpad/r121
cd /home/rocq4lean/wt-setmodel-m6/setmodel
eval $(opam env --switch=rocq-dev --set-switch); export OCAMLPATH=/home/rocq4lean/wt-setmodel-m6/template:$OCAMLPATH
for f in "$@"; do
/usr/bin/time -f "$f %U user %e real %M KB" timeout 900 rocq c $(grep -v '^#' metarocq-config) -R theories MetaRocq.SetModel $S/t1/$f.v -o $S/t1/$f.vo > $S/t1/log_$f.txt 2>&1
rm -f $S/t1/$f.vo $S/t1/$f.glob
grep -v "has been renamed\|^Warning:" $S/t1/log_$f.txt | tail -${TAILN:-40}
done
