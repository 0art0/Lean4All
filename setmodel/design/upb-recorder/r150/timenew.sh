S=/tmp/claude-1004/-home-rocq4lean/920c3ea4-028b-4634-897e-fde0276c3331/scratchpad/r150
cd /home/rocq4lean/wt-setmodel-m6/setmodel
eval $(opam env --switch=rocq-dev --set-switch); export OCAMLPATH=/home/rocq4lean/wt-setmodel-m6/template:$OCAMLPATH
out=$1; shift
for f in "$@"; do /usr/bin/time -f "$f %e" timeout 1800 rocq c $(cat $S/flags) theories/$f.v -o $S/vo/$f.vo > /dev/null 2>> $out.raw; done
grep -E "^[A-Za-z0-9]+ [0-9.]+$" $out.raw > $out; echo DONE >> $out
