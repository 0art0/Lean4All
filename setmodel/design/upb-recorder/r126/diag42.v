(* r126: is the raw mt argument check (needed by Section Copy) true on the table, vs n15 *)
From MetaRocq.SetModel Require Import NestedMvpArgSOpenD15.
Section D42.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Context (Σ : global_declarations) (tg : kername) (md md' : mutual_inductive_body).
Definition ac42 (b : mvp_bshared) : list string :=
  let T := bsh_T b in let mt := bsh_mt b in
  let L := mvp_tab_levels_e Σ md' md T in
  flat_map (fun e0 : nat * mvp_key => let i := e0.1 in let k := e0.2 in
    match mvp_container Σ k with
    | None => ["AC42 key=" ^ string_of_nat i ^ " nocontainer"]
    | Some cmd => let kc := mvp_bcaps T k in
      let f (x : bool) : string := if x then "1" else "0" in
      ["AC42 key=" ^ string_of_nat i ^ " ncaps=" ^ string_of_nat #|kc| ^
       " mtN=" ^ f (mvp_args_capb_mt None Σ tg md mt kc k cmd) ^
       " mtL=" ^ f (mvp_args_capb_mt (Some L) Σ tg md mt kc k cmd) ^
       " n15N=" ^ f (mvp_args_capb_n15 None Σ kn tg md mt kc k cmd) ^
       " n15L=" ^ f (mvp_args_capb_n15 (Some L) Σ kn tg md mt kc k cmd)]
    end) (idx (mvp_bkeys T)).
End D42.
Definition ac42u (P : PT) (u : sort -> sort -> bool) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @ac42 (orcu u) d' tg md2 md' b.
