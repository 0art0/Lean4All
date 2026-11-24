#!/bin/bash
# c.sh File : compile scratch copy $S/t7/sm/File.v against the farm (edited data file in nc/)
S=/tmp/claude-1004/-home-rocq4lean/920c3ea4-028b-4634-897e-fde0276c3331/scratchpad/r120
cd /home/rocq4lean/wt-setmodel-m6/setmodel
eval $(opam env --switch=rocq-dev --set-switch); export OCAMLPATH=/home/rocq4lean/wt-setmodel-m6/template:$OCAMLPATH
FL=$(grep -v '^#' metarocq-config | sed "s#-R ../safechecker/theories/nested-checker MetaRocq.SafeChecker#-R $S/t7/nc MetaRocq.SafeChecker#")
for f in "$@"; do
/usr/bin/time -f "$f %U user %e real %M KB" rocq c $FL -R $S/t7/sm MetaRocq.SetModel $S/t7/sm/$f.v > /tmp/claude-1004/-home-rocq4lean/920c3ea4-028b-4634-897e-fde0276c3331/scratchpad/r120/t7/log_$f.txt 2>&1; grep -B3 -A${TAILN:-25} "^Error\|user .* real" /tmp/claude-1004/-home-rocq4lean/920c3ea4-028b-4634-897e-fde0276c3331/scratchpad/r120/t7/log_$f.txt | grep -v "has been renamed\|^Warning:\|^--$" | tail -${TAILN:-40}
done
