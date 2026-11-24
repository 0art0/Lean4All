#!/bin/bash
cd /home/rocq4lean/wt-setmodel-m6/setmodel
eval $(opam env --switch=rocq-dev --set-switch); export OCAMLPATH=/home/rocq4lean/wt-setmodel-m6/template:$OCAMLPATH
t0=$(date +%s)
make _RocqProject Makefile.rocq > /dev/null 2>&1
timeout 5400 make -k -f Makefile.rocq -j12 TIMED=1 > $1 2>&1
echo "EXIT $? wall $(( $(date +%s) - t0 )) s" >> $1
