#!/bin/bash
# mkp19.sh CERT OUT : real-env probe P19 (run 118) under the certified table
S=/tmp/claude-1004/-home-rocq4lean/920c3ea4-028b-4634-897e-fde0276c3331/scratchpad
R=$S/r118/rec
{ cat $R/head3.v
  echo "Definition NEW : list (sort * sort) := ["
  sed 's/^\(.*\) | \(.*\)$/  (\1, \2);/' $1 | sed '$ s/;$//'
  echo "]."
  echo "Definition uo (s s' : sort) : bool := (s == s') || existsb (fun p => (p.1 == s) && (p.2 == s')) NEW."
  cat $R/body3.v $R/diag3.v $R/diag4.v $R/diag5.v $R/diag5b.v $R/diag6.v $R/diag7.v $R/diag8.v $R/diag9.v $R/diag10.v $R/diag11.v $R/diag12.v $R/diag13.v $R/diag14.v $R/diag15.v $R/diag16.v $R/diag17.v
  echo "Time Eval vm_compute in match @prep orc_f tt with Some P => Some (ntab P, chku P 6 uo, chku P 7 uo, capfxu P uo, chku P 11 uo, chku P 8 uo, chku P 9 uo, (chku P 0 uo, chku P 1 uo, chku P 2 uo, chku P 3 uo, chku P 4 uo), (capflu P uo, ld8u P uo, al8u P uo), (kys8u P uo, keyshu P uo, kys17u P uo, kys17bu P uo, keyshxu P uo)) | None => None end."
} > $2
