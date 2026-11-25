#!/bin/zsh
# as run_build4.sh but stops when the Rocq step fails
S=/tmp/claude-1004/-home-rocq4lean/920c3ea4-028b-4634-897e-fde0276c3331/scratchpad
cd /home/rocq4lean/wt-setmodel-m6/setmodel
eval $(opam env --switch=rocq-dev --set-switch)
export OCAMLPATH=/home/rocq4lean/wt-setmodel-m6/template:$OCAMLPATH
/usr/bin/time -v timeout 2400 rocq c $(grep -v '^#' metarocq-config) -R theories MetaRocq.SetModel $S/r122/rec/Rec3.v -o $S/r122/rec/Rec3.vo
r=$?; echo ROCQ EXIT $r; [ $r = 0 ] || exit 1
cp $S/r122/rec/main3.ml /home/rocq4lean/wt-setmodel-m6/pipeline/byte_string.ml $S/r122/rec/ext/
zsh $S/r122/rec/build4.sh $S/r122/rec
