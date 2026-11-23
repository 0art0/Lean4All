#!/bin/zsh
# mk.sh PAIRS NAME : build Cert NAME.v certifying each pair separately (universe-only)
S=/tmp/claude-1004/-home-rocq4lean/920c3ea4-028b-4634-897e-fde0276c3331/scratchpad
C=$S/r117/cert
{ cat $S/r117/rec/head3.v
  sed -n '/^Definition phi/,/clos 300 cs/p' $S/r111/p8/P8.v
  echo "Definition prs : list (sort * sort) := ["
  sed 's/^\(.*\) | \(.*\)$/  (\1, \2);/' $1 | sed '$ s/;$//'
  echo "]."
  echo "Time Definition cres := Eval vm_compute in let cs := UnivConstraintSet.elements phi in map (fun p => mvp_tab_certw phi [(p, wof cs p)]) prs."
  echo "Print cres."
} > $C/$2.v
