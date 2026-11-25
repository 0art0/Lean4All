#!/bin/bash
# mkp26.sh CERT OUT [check] : real-env probe P26 (run 122) of the committed acceptance in mode kb = true
# (hybrid option B) under the certified table (true pairs CERT, one "s | s'" per line).
# With a third argument only the definitions are checked (no evaluation).
S=/tmp/claude-1004/-home-rocq4lean/920c3ea4-028b-4634-897e-fde0276c3331/scratchpad
R=$S/r122/rec
{ cat $R/head3.v
  echo "Definition NEW : list (sort * sort) := ["
  sed 's/^\(.*\) | \(.*\)$/  (\1, \2);/' $1 | sed '$ s/;$//'
  echo "]."
  echo "Definition uo (s s' : sort) : bool := (s == s') || existsb (fun p => (p.1 == s) && (p.2 == s')) NEW."
  cat $R/body3.v $R/diag3.v $R/diag4.v $R/diag5.v $R/diag5b.v $R/diag6.v $R/diag7.v $R/diag8.v $R/diag9.v $R/diag10.v $R/diag11.v $R/diag12.v $R/diag13.v $R/diag14.v $R/diag15.v $R/diag16.v $R/diag17.v $R/diag18.v $R/diag19.v $R/diag21.v $R/diag22.v $R/diag23.v $R/imp25.v $R/diag26.v $R/p26_tail.v
  if [ -n "$3" ]; then echo "Check (fun P => (ntab P, P26 P))."; else
  echo "Time Eval vm_compute in match @prep orc_f true tt with Some P => Some (ntab P, P26 P) | None => None end."; fi
} > $2
