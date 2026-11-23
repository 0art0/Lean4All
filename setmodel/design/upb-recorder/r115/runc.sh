#!/bin/zsh
# runc.sh NAME : compile cert NAME.v
S=/tmp/claude-1004/-home-rocq4lean/920c3ea4-028b-4634-897e-fde0276c3331/scratchpad
cd /home/rocq4lean/wt-setmodel-m6/setmodel
eval $(opam env --switch=rocq-dev --set-switch)
export OCAMLPATH=/home/rocq4lean/wt-setmodel-m6/template:$OCAMLPATH
timeout 5400 rocq c $(grep -v '^#' metarocq-config) -R theories MetaRocq.SetModel $S/r115/cert/$1.v -o $S/r115/cert/$1.vo > $S/r115/cert/$1.out 2>&1
echo EXIT $? >> $S/r115/cert/$1.out
rm -f $S/r115/cert/$1.vo $S/r115/cert/$1.glob $S/r115/cert/$1.vos $S/r115/cert/$1.vok
