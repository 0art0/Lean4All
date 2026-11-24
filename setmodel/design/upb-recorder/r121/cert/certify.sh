#!/bin/bash
# certify.sh TAG : certify new_TAG.txt in Rocq, append the true pairs to cert.txt and the false ones to false.txt
S=/tmp/claude-1004/-home-rocq4lean/920c3ea4-028b-4634-897e-fde0276c3331/scratchpad
C=$S/r121/cert
[ -s $C/new_$1.txt ] || { echo "nothing to certify"; exit 0; }
{ cat $S/r121/rec/head3.v
  sed -n '/^Definition phi/,/clos 300 cs/p' $S/r111/p8/P8.v
  echo "Definition prs : list (sort * sort) := ["
  sed 's/^\(.*\) | \(.*\)$/  (\1, \2);/' $C/new_$1.txt | sed '$ s/;$//'
  echo "]."
  echo "Time Definition cres := Eval vm_compute in let cs := UnivConstraintSet.elements phi in map (fun p => mvp_tab_certw phi [(p, wof cs p)]) prs."
  echo "Print cres."
} > $C/c_$1.v
cd /home/rocq4lean/wt-setmodel-m6/setmodel
eval $(opam env --switch=rocq-dev --set-switch)
export OCAMLPATH=/home/rocq4lean/wt-setmodel-m6/template:$OCAMLPATH
timeout 5400 rocq c $(grep -v '^#' metarocq-config) -R theories MetaRocq.SetModel $C/c_$1.v -o $C/c_$1.vo > $C/c_$1.out 2>&1
echo EXIT $? >> $C/c_$1.out
rm -f $C/c_$1.vo $C/c_$1.glob $C/c_$1.vos $C/c_$1.vok
python3 /home/rocq4lean/wt-setmodel-m6/setmodel/design/upb-recorder/r117/parse.py $C/c_$1.out $C/new_$1.txt > $C/r_$1.txt || { echo PARSE FAILED; tail -5 $C/c_$1.out; exit 1; }
grep '^T ' $C/r_$1.txt | sed 's/^T //' >> $C/cert.txt
grep '^F ' $C/r_$1.txt | sed 's/^F //' >> $C/false.txt
echo "true $(grep -c '^T ' $C/r_$1.txt) false $(grep -c '^F ' $C/r_$1.txt)"; wc -l $C/cert.txt $C/false.txt
