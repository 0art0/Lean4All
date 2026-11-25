#!/bin/bash
# mkacc.sh CERT OUT [check]
S=/tmp/claude-1004/-home-rocq4lean/920c3ea4-028b-4634-897e-fde0276c3331/scratchpad/r122
{ cat $S/rec/head3.v
  echo "Definition NEW : list (sort * sort) := ["
  sed 's/^\(.*\) | \(.*\)$/  (\1, \2);/' $1 | sed '$ s/;$//'
  echo "]."
  echo "Definition uo (s s' : sort) : bool := (s == s') || existsb (fun p => (p.1 == s) && (p.2 == s')) NEW."
  cat $S/acc/tail_acc.v
  if [ -n "$3" ]; then echo "Check (acc15_of_15b (@acc_prep orc_f true tt) : typing_acc15b = true -> typing_acc15 = true)."; else
  cat <<'EOT'
Lemma typing_acc15b_true : typing_acc15b = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Theorem typing_acc15_true : typing_acc15 = true.
Proof. exact (acc15_of_15b _ typing_acc15b_true). Qed.
EOT
  fi
} > $2
