#!/bin/zsh
# mkp.sh CERT OUT : real-env probe P15 (closure, allb_k at Le, ctors lead/red, cons_k, full GUE) under the certified table
S=/tmp/claude-1004/-home-rocq4lean/920c3ea4-028b-4634-897e-fde0276c3331/scratchpad
{ cat $S/r114/rec/head3.v
  echo "Definition NEW : list (sort * sort) := ["
  sed 's/^\(.*\) | \(.*\)$/  (\1, \2);/' $1 | sed '$ s/;$//'
  echo "]."
  echo "Definition uo (s s' : sort) : bool := (s == s') || existsb (fun p => (p.1 == s) && (p.2 == s')) NEW."
  cat $S/r114/rec/body3.v
  echo "Time Eval vm_compute in match @prep orc_f tt with Some P => Some (ntab P, chku P 0 uo, chku P 1 uo, chku P 2 uo, chku P 3 uo, chku P 4 uo, chku P 10 uo) | None => None end."
} > $2
