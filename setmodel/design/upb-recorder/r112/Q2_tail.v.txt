Definition NEW : list (sort * sort) := [
].
Definition Utab : list (sort * sort) := ok115 ++ C49 ++ C111 ++ NEW.
Definition uo (s s' : sort) : bool := (s == s') || mem2 Utab s s'.
Definition js : list nat := [0; 1; 2; 3; 4; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 18].
Definition slow : list nat := [1;3;13].
Definition keyf (P : global_declarations * kername * mutual_inductive_body * mvp_ftab * mvp_ftab2 * mvp_bshared * LevelSet.t) : list nat :=
  let '(d', tg, md2, ft, ft2, b, Le) := P in
  flat_map (fun p => if existsb (Nat.eqb p.1) slow then [] else map (fun c => p.1 * 10 + c) (@keyk (orcu uo) ft ft2 d' kn tg md2 b p.2)) (idx (mvp_bkeys (bsh_T b))).
Definition cffP (P : global_declarations * kername * mutual_inductive_body * mvp_ftab * mvp_ftab2 * mvp_bshared * LevelSet.t) :=
  let '(d', tg, md2, ft, ft2, b, Le) := P in @cff (orcu uo) ft ft2 d' kn tg md2 Le b.
Definition P0 := @prep orc_f tt.
Time Eval vm_compute in match P0 with
  | Some P => Some (ntab P, map (fun j => (j, chku P j uo)) [0; 2; 3; 4; 6; 10; 11; 13; 16; 18])
  | None => None end.
Time Eval vm_compute in match P0 with
  | Some P => Some (map (fun j => (j, chku P j uo)) [1; 9], cffP P)
  | None => None end.
