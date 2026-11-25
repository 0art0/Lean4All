(* r126: the bundled born-field check (NestedMvpBornTyckAll) per key a..e, level set = table levels *)
From MetaRocq.SetModel Require Import NestedMvpBornTyckAll NestedMvpEnvLevels.
Section D41.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Context (Σ : global_declarations) (tg : kername) (md : mutual_inductive_body).
Definition ty41 (b : mvp_bshared) (a e : nat) : list string :=
  let T := bsh_T b in
  let mt := bsh_mt b in let o := #|b.(bsh_sh).(msh_origs)| in
  let L := mvp_tab_levels_e Σ md md T in
  let Dt := mvp_tdecls Σ tg mt in
  let lk := lookup_global Dt in let cv := mvp_copy_dv10 Dt in
  flat_map (fun e0 : nat * mvp_key => let i := e0.1 in let k := e0.2 in
    if Nat.leb a i && Nat.leb i e then
      ["TY41 key=" ^ string_of_nat i ^ " ok=" ^ (if mvp_born_tyck_kb true Σ tg md b mt o L lk cv k then "1" else "0")]
    else []) (idx (mvp_bkeys T)).
End D41.
Definition ty41u (P : PT) (a e : nat) (u : sort -> sort -> bool) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @ty41 (orcu u) ft ft2 d' tg md2 b a e.
