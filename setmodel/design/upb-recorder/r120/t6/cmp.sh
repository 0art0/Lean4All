#!/bin/bash
eval $(opam env --switch=rocq-dev --set-switch); export OCAMLPATH=/home/rocq4lean/wt-setmodel-m6/template:$OCAMLPATH
cd /home/rocq4lean/wt-setmodel-m6/setmodel
S=/tmp/claude-1004/-home-rocq4lean/920c3ea4-028b-4634-897e-fde0276c3331/scratchpad/r120; O=$S/t6/old; mkdir -p $S/t6/o1 $S/t6/o2
FO="$(grep -v '^#' metarocq-config | grep -v SetModel) -R $O MetaRocq.SetModel"
FN="$(grep -v '^#' metarocq-config) -R theories MetaRocq.SetModel"
for f in NestedMvpBornCtor NestedMvpBornAll NestedMvpBornBody; do for r in 1 2 3 4 5; do
  /usr/bin/time -f "old $f %U" rocq c $FO $O/$f.v -o $S/t6/o1/$f.vo 2>&1 | tail -1
  /usr/bin/time -f "new $f %U" rocq c $FN theories/$f.v -o $S/t6/o2/$f.vo 2>&1 | tail -1
done; done
