#!/bin/zsh
# typecheck the recorder sources (no extraction) + extra file $1
S=/tmp/claude-1004/-home-rocq4lean/920c3ea4-028b-4634-897e-fde0276c3331/scratchpad/r122
cd $S/rec
cat head3z.v body3.v diag3.v diag4.v diag5.v diag5b.v diag6.v diag7.v diag8.v diag9.v diag10.v diag11.v diag12.v diag13.v diag14.v diag15.v diag16.v diag17.v diag18.v diag19.v diag21.v diag22.v diag23.v diag24.v "$@" > Tc.v
cd /home/rocq4lean/wt-setmodel-m6/setmodel
eval $(opam env --switch=rocq-dev --set-switch); export OCAMLPATH=/home/rocq4lean/wt-setmodel-m6/template:$OCAMLPATH
timeout 600 rocq c $(grep -v '^#' metarocq-config) -R theories MetaRocq.SetModel $S/rec/Tc.v -o $S/rec/Tc.vo 2>&1 | grep -v "^\s*$" | head -${TCN:-60}
rm -f $S/rec/Tc.vo $S/rec/Tc.glob $S/rec/.Tc.aux
