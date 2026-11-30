(* r125: D124-2 (mvp_key_caps vs the table caps) and the L2b per-field check mvp_fix_n2b *)
From MetaRocq.SetModel Require Import NestedMvpFixT NestedMvpFixN2.
Section D34.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Context (Σ : global_declarations) (kn tg : kername) (md : mutual_inductive_body).
Definition kc34 (b : mvp_bshared) : list string :=
  let T := bsh_T b in
  let bad := filter (fun e : nat * (mvp_key * list nested_binder) => negb (map nested_binder_decl (mvp_key_caps Σ kn tg md e.2.1) == map nested_binder_decl e.2.2)) (idx T) in
  ("KC34 entries=" ^ string_of_nat #|T| ^ " mismatches=" ^ string_of_nat #|bad|) ::
  map (fun e : nat * (mvp_key * list nested_binder) => "KC34 bad key=" ^ string_of_nat e.1
     ^ " nkc=" ^ string_of_nat #|mvp_key_caps Σ kn tg md e.2.1| ^ " ntab=" ^ string_of_nat #|e.2.2|) bad.
Definition fx34 (b : mvp_bshared) : list string :=
  let T := bsh_T b in
  let rows := flat_map (fun e : nat * mvp_key => let k := e.2 in
    match mvp_container Σ k with
    | Some cmd => let kc := mvp_bcaps T k in let C := k.1.1 in
       flat_map (fun bc => flat_map (fun c =>
          let Tc := List.rev c.(cstr_args) in
          let bat := mvp_bixk_at_n2 true Σ tg md T C cmd k kc Tc in
          let g := Nat.min (mvp_slead tg mvp_ssw k 0 Tc) (mvp_born_first_g bat 0 Tc) in
          flat_map (fun i : nat * context_decl =>
            let d := i.2 in let q := i.1 in
            if negb (arm31 C cmd q d == 2) then [] else
            if isSome (bat q d.(decl_type)) then [] else
            let X := subst (List.rev k.2) q (subst_instance k.1.2 d.(decl_type)) in
            let s := subst_instance k.1.2 d.(decl_sort) in
            let r := mvp_red_sw_b2 Σ tg true X in
            let σ := mvp_src_sw_b2 Σ tg true X s in
            let ok := mvp_fix_n2b true Σ tg g q X s in
            let ca := (r == mvp_beta_or_b tg mvp_ssw X) && (σ == mvp_fix_sort_beta tg X s) in
            ["FX34 key=" ^ string_of_nat e.1 ^ " q=" ^ string_of_nat q ^ " g=" ^ string_of_nat g ^ " ok=" ^ b28 ok ^ " A=" ^ b28 ca
              ^ " cert=" ^ b28 (mvp_red_certb Σ tg X) ^ " hit=" ^ b28 (isSome (mvp_hit_b2 Σ tg X))
              ^ " bX=X=" ^ b28 (mvp_beta_or_b tg mvp_ssw X == X) ^ " bs=s=" ^ b28 (mvp_fix_sort_beta tg X s == s)
              ^ " rX=X=" ^ b28 (r == X) ^ " σ=s=" ^ b28 (σ == s)
              ^ " rel=" ^ b28 (relevance_of_sort σ == relevance_of_sort s)
              ^ " cl=" ^ b28 (closedn 0 X ==> closedn 0 r)]) (idx Tc)) bc.(ind_ctors)) cmd.(ind_bodies)
    | None => [] end) (idx (mvp_bkeys T)) in
  rows.
End D34.
Definition kc34u (P : PT) (u : sort -> sort -> bool) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in let orc := orcu u in kc34 d' kn tg md2 b.
Definition fx34u (P : PT) (u : sort -> sort -> bool) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @fx34 (orcu u) ft ft2 d' tg md2 b.
