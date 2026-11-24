#!/bin/bash
eval $(opam env --switch=rocq-dev --set-switch); export OCAMLPATH=/home/rocq4lean/wt-setmodel-m6/template:$OCAMLPATH
cd /home/rocq4lean/wt-setmodel-m6/setmodel
S=/tmp/claude-1004/-home-rocq4lean/920c3ea4-028b-4634-897e-fde0276c3331/scratchpad/r120; O=$S/t6/old
L="NestedMvpCtorTyping NestedMvpBodyCheck NestedMvpBornTyping NestedMvpBornArity NestedMvpBornKey NestedMvpBornCons NestedMvpBornCtor NestedMvpBornOld NestedMvpBornIdx NestedMvpBornAll NestedMvpBornBody"
for f in $L; do rm -f $O/$f.vo; git -C .. show 94a4a3056:setmodel/theories/$f.v > $O/$f.v; done
FL="$(grep -v '^#' metarocq-config | grep -v SetModel) -R $O MetaRocq.SetModel"
todo="$L"
for pass in 1 2 3; do next=""; for f in $todo; do
  if /usr/bin/time -f "$f %U user" rocq c $FL $O/$f.v -o $O/$f.vo > $O/$f.log 2>&1; then tail -1 $O/$f.log; else next="$next $f"; fi; done
  todo="$next"; [ -z "$todo" ] && break; done
echo "LEFT:$todo"
