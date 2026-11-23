#!/bin/bash
cd /home/rocq4lean/wt-setmodel-m6/setmodel
eval $(opam env --switch=rocq-dev --set-switch); export OCAMLPATH=/home/rocq4lean/wt-setmodel-m6/template:$OCAMLPATH
S=/tmp/claude-1004/-home-rocq4lean/920c3ea4-028b-4634-897e-fde0276c3331/scratchpad
V=/tmp/claude-1004/-home-rocq4lean/920c3ea4-028b-4634-897e-fde0276c3331/scratchpad/r116/verify
FL=$(grep -E "^-(R|Q)" _RocqProject | tr "\n" " ")
timeout 500 rocq c -w -deprecated $FL -Q $S/k1/pa PAS -o $V/PA10.vo $S/k1/pa/PA10.v > $V/PA10.out 2>&1
echo "pa exit=$?"; cmp $V/PA10.out $S/r30/verify/PA10.out && echo PA_IDENTICAL
uptime
