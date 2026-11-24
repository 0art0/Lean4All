#!/bin/bash
# mkp23.sh CERT OUT : option (A) probe P23 (run 119) under the certified table CERT.
# = P20 preamble (mkp20.sh, without its final command) + keyA (P21) + Section A22 (P22) + one Time Eval.
S=/tmp/claude-1004/-home-rocq4lean/920c3ea4-028b-4634-897e-fde0276c3331/scratchpad
R=$S/r119/rec
bash $R/mkp20.sh $1 $2.tmp
{ sed '$ d' $2.tmp
  sed -n '2059,2074p' $S/r119/q/P21.v
  sed -n '2059,2108p' $S/r119/q/P22.v
  echo "Time Eval vm_compute in match @prep orc_f tt with Some P => let l := keyA P uo in"
  echo "  Some (ntab P, #|filter (fun x => x.1.1.1.2) l|, #|filter (fun x => x.1.1.2) l|,"
  echo "        map (fun x => (x.1.1.1.1, x.1.1.2, x.1.2, x.2)) (filter (fun x => negb x.1.1.2) l),"
  echo "        map fst (keySu false P uo), keySu true P uo) | None => None end."
} > $2
rm -f $2.tmp
