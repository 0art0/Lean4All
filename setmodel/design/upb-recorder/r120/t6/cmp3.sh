#!/bin/bash
eval $(opam env --switch=rocq-dev --set-switch); export OCAMLPATH=/home/rocq4lean/wt-setmodel-m6/template:$OCAMLPATH
cd /home/rocq4lean/wt-setmodel-m6/setmodel
S=/tmp/claude-1004/-home-rocq4lean/920c3ea4-028b-4634-897e-fde0276c3331/scratchpad/r120; O=$S/t6/old
FO="$(grep -v '^#' metarocq-config | grep -v SetModel) -R $O MetaRocq.SetModel"
FN="$(grep -v '^#' metarocq-config) -R theories MetaRocq.SetModel"
f=NestedMvpBornCtor
for r in 1 2 3 4 5 6; do
  /usr/bin/time -f "hnew %U" rocq c $FN $S/t6/Rnew_$f.v -o $S/t6/Rnew_$f.vo 2>&1 | tail -1
  /usr/bin/time -f "hold %U" rocq c $FO $S/t6/Rold_$f.v -o $S/t6/Rold_$f.vo 2>&1 | tail -1
done
