#!/bin/zsh
# mkq.sh NEWPAIRS SLOWKEYS(comma list) NAME
S=/tmp/claude-1004/-home-rocq4lean/920c3ea4-028b-4634-897e-fde0276c3331/scratchpad
Q=$S/r112/q
{ cat $S/r112/rec/head.v $S/r112/rec/body.v $Q/mid1.v
  echo "Definition NEW : list (sort * sort) := ["
  sed 's/^\(.*\) | \(.*\)$/  (\1, \2);/' $1 | sed '$ s/;$//'
  echo "]."
  cat <<EOT
Definition Utab : list (sort * sort) := ok115 ++ C49 ++ C111 ++ NEW.
Definition uo (s s' : sort) : bool := (s == s') || mem2 Utab s s'.
Definition js : list nat := [0; 1; 2; 3; 4; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 18].
Definition slow : list nat := [$2].
Definition keyf (P : global_declarations * kername * mutual_inductive_body * mvp_ftab * mvp_ftab2 * mvp_bshared * LevelSet.t) : list nat :=
  let '(d', tg, md2, ft, ft2, b, Le) := P in
  flat_map (fun p => if existsb (Nat.eqb p.1) slow then [] else map (fun c => p.1 * 10 + c) (@keyk (orcu uo) ft ft2 d' kn tg md2 b p.2)) (idx (mvp_bkeys (bsh_T b))).
Definition cffP (P : global_declarations * kername * mutual_inductive_body * mvp_ftab * mvp_ftab2 * mvp_bshared * LevelSet.t) :=
  let '(d', tg, md2, ft, ft2, b, Le) := P in @cff (orcu uo) ft ft2 d' kn tg md2 Le b.
Time Definition q1 := Eval vm_compute in
  match @prep orc_f tt with
  | Some P => Some (ntab P, map (fun j => (j, chku P j uo)) js, cffP P, keyf P)
  | None => None end.
Print q1.
EOT
} > $Q/$3.v
