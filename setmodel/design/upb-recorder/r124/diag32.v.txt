(* r124: the fixed fields whose n2 sort differs from the generic-oracle sort *)
Section D32.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Context (Σ : global_declarations) (kn tg : kername) (md : mutual_inductive_body).
Definition fx32 (b : mvp_bshared) : list string :=
  let T := bsh_T b in
  let rows := flat_map (fun e : nat * mvp_key => let k := e.2 in
    match mvp_container Σ k with
    | Some cmd => let kc := mvp_bcaps T k in let C := k.1.1 in
       flat_map (fun bc => flat_map (fun c =>
          let L := List.rev (mvp_inst_sorts k.1.2 c.(cstr_args)) in
          let Tc := List.rev c.(cstr_args) in
          flat_map (fun i : nat * context_decl =>
            let d := i.2 in let q := i.1 in
            let t := subst (List.rev k.2) q (subst_instance k.1.2 (match nth_error Tc q with Some dd => dd.(decl_type) | None => tRel 0 end)) in
            if negb (arm31 C cmd q d == 2) then [] else
            let sa := mvp_src_sw_b2 Σ tg true t d.(decl_sort) in
            let sg := match mvp_beta_src_b tg mvp_ssw t with Some b => b | None => d.(decl_sort) end in
            if sa == sg then [] else
            let born := match nth_error Tc q with Some dd => isSome (mvp_bixk_at_n2 true Σ tg md T C cmd k kc Tc q dd.(decl_type)) | None => false end in
            let hit := isSome (mvp_hit_b2 Σ tg t) in
            let upo := mvp_up_occ tg (mvp_ored_b2 Σ tg t) in
            let bsome := isSome (mvp_beta_src_b tg mvp_ssw t) in
            ["FX32 key=" ^ string_of_nat e.1 ^ " q=" ^ string_of_nat q ^ " born=" ^ b28 born ^ " hit=" ^ b28 hit ^ " upocc=" ^ b28 upo
              ^ " beta_src_some=" ^ b28 bsome
              ^ " red_eq=" ^ b28 (mvp_red_sw_b2 Σ tg true t == mvp_beta_or_b tg mvp_ssw t)
              ^ " sa=decl=" ^ b28 (sa == d.(decl_sort)) ^ " sg=decl=" ^ b28 (sg == d.(decl_sort))
              ^ " g<=a=" ^ b28 (mvp_upb sg sa) ^ " a<=g=" ^ b28 (mvp_upb sa sg)
              ^ " a<=decl=" ^ b28 (mvp_upb sa d.(decl_sort)) ^ " g<=decl=" ^ b28 (mvp_upb sg d.(decl_sort))]) (idx L)) bc.(ind_ctors)) cmd.(ind_bodies)
    | None => [] end) (idx (mvp_bkeys T)) in
  rows.
End D32.
Definition fx32u (P : PT) (u : sort -> sort -> bool) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @fx32 (orcu u) ft ft2 d' tg md2 b.
