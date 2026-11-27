#!/bin/bash
# usage: rc.sh <timeout-s> <out.vo> <file.v>
cd /home/rocq4lean/wt-setmodel-m6/setmodel
eval $(opam env --switch=rocq-dev --set-switch); export OCAMLPATH=/home/rocq4lean/wt-setmodel-m6/template:$OCAMLPATH
FL=$(grep -E "^-(R|Q)" _RocqProject | tr "\n" " ")
timeout $1 rocq c -time -w -deprecated $FL -o $2 $3
