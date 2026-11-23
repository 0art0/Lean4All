#!/bin/zsh
# mkp.sh CERT OUT : real-env probe P14 (copies_valid, capb at Le per entry, raw n12 args) under the certified table
S=/tmp/claude-1004/-home-rocq4lean/920c3ea4-028b-4634-897e-fde0276c3331/scratchpad
{ cat $S/r116/rec/head3.v
  echo "Definition NEW : list (sort * sort) := ["
  sed 's/^\(.*\) | \(.*\)$/  (\1, \2);/' $1 | sed '$ s/;$//'
  echo "]."
  echo "Definition uo (s s' : sort) : bool := (s == s') || existsb (fun p => (p.1 == s) && (p.2 == s')) NEW."
  cat $S/r116/rec/body3.v
  echo "Time Eval vm_compute in match @prep orc_f tt with Some P => Some (ntab P, chku P 6 uo, chku P 7 uo, chku P 11 uo, chku P 8 uo, chku P 9 uo) | None => None end."
} > $2
