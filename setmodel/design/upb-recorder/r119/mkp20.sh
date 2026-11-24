#!/bin/bash
# mkp20.sh CERT OUT : real-env probe P20 (run 119) under the certified table (true pairs CERT, one "s | s'" per line)
S=/tmp/claude-1004/-home-rocq4lean/920c3ea4-028b-4634-897e-fde0276c3331/scratchpad
R=$S/r119/rec
{ cat $R/head3.v
  echo "Definition NEW : list (sort * sort) := ["
  sed 's/^\(.*\) | \(.*\)$/  (\1, \2);/' $1 | sed '$ s/;$//'
  echo "]."
  echo "Definition uo (s s' : sort) : bool := (s == s') || existsb (fun p => (p.1 == s) && (p.2 == s')) NEW."
  cat $R/body3.v $R/diag3.v $R/diag4.v $R/diag5.v $R/diag5b.v $R/diag6.v $R/diag7.v $R/diag8.v $R/diag9.v $R/diag10.v $R/diag11.v $R/diag12.v $R/diag13.v $R/diag14.v $R/diag15.v $R/diag16.v $R/diag17.v $R/diag18.v $R/diag19.v
  echo "Time Eval vm_compute in match @prep orc_f tt with Some P => Some (ntab P, (chku P 0 uo, chku P 3 uo, chku P 4 uo, chku P 6 uo, chku P 8 uo, chku P 9 uo, chku P 11 uo), (ld8u P uo, al8u P uo), (capfl9u P uo, ct9u P uo, ctx9u P uo), (kys9u P uo, kys9bu P uo, keyshgu P uo), gul9u P uo) | None => None end."
} > $2
