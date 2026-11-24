#!/bin/bash
# tq.sh FILE : interleaved before (scratch copy o/FILE.v = original) / after (repo) timings, two runs each
S=/tmp/claude-1004/-home-rocq4lean/920c3ea4-028b-4634-897e-fde0276c3331/scratchpad/r121
cd /home/rocq4lean/wt-setmodel-m6/setmodel
eval $(opam env --switch=rocq-dev --set-switch); export OCAMLPATH=/home/rocq4lean/wt-setmodel-m6/template:$OCAMLPATH
for i in 1 2; do
  /usr/bin/time -f "$1 beforeQ run$i %e s %M KB" timeout 900 rocq c $(grep -v '^#' metarocq-config) -R theories MetaRocq.SetModel $S/timing/o/$1.v -o $S/timing/o/$1.vo 2>&1 | tail -1 | tee -a $S/timing/times.txt
  /usr/bin/time -f "$1 afterQ run$i %e s %M KB" timeout 900 rocq c $(grep -v '^#' metarocq-config) -R theories MetaRocq.SetModel theories/$1.v -o $S/timing/$1.vo 2>&1 | tail -1 | tee -a $S/timing/times.txt
done
rm -f $S/timing/o/$1.vo $S/timing/o/$1.glob $S/timing/$1.vo $S/timing/$1.glob $S/timing/o/.$1.aux $S/timing/.$1.aux
