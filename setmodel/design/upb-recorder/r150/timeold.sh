S=/tmp/claude-1004/-home-rocq4lean/920c3ea4-028b-4634-897e-fde0276c3331/scratchpad/r150
cd /home/rocq4lean/wt-setmodel-m6/setmodel
eval $(opam env --switch=rocq-dev --set-switch); export OCAMLPATH=/home/rocq4lean/wt-setmodel-m6/template:$OCAMLPATH
for f in "$@"; do /usr/bin/time -f "$f %e" timeout 1800 rocq c $(cat $S/flags) $S/old/$f.v -o $S/old/$f.vo > /dev/null 2>> $S/old/times.txt; done
echo DONE >> $S/old/times.txt
