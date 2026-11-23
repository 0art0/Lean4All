#!/bin/zsh
S=/tmp/claude-1004/-home-rocq4lean/920c3ea4-028b-4634-897e-fde0276c3331/scratchpad
cd /home/rocq4lean/wt-setmodel-m6/setmodel
eval $(opam env --switch=rocq-dev --set-switch)
export OCAMLPATH=/home/rocq4lean/wt-setmodel-m6/template:$OCAMLPATH
/usr/bin/time -v timeout 2400 rocq c $(grep -v '^#' metarocq-config) -R theories MetaRocq.SetModel $S/r116/rec/Rec3.v -o $S/r116/rec/Rec3.vo
echo ROCQ EXIT $?
cp $S/r116/rec/main3.ml /home/rocq4lean/wt-setmodel-m6/pipeline/byte_string.ml $S/r116/rec/ext/
zsh $S/r116/rec/build4.sh $S/r116/rec
