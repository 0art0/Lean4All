(* r125: the born lead check at the n2 lead (mvp_born_leadb_n2) and mvp_fix_n2b at g = min slead first_n2 *)
From MetaRocq.SetModel Require Import NestedMvpBornLeadN2.
Section D35.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Context (Σ : global_declarations) (tg : kername) (md : mutual_inductive_body).
Definition ld35 (b : mvp_bshared) : list string :=
  let T := bsh_T b in
  let lic := mvp_lic_p (mvp_copy_cvy10 Σ) Σ in let lsc := mvp_lsc_p (mvp_copy_cvy10 Σ) Σ in
  let rows := flat_map (fun e : nat * mvp_key => let k := e.2 in
    match mvp_container Σ k with
    | Some cmd => let kc := mvp_bcaps T k in let C := k.1.1 in
       flat_map (fun bc => flat_map (fun c =>
          let Tc := List.rev c.(cstr_args) in
          let bat := mvp_bixk_at_n2 true Σ tg md T C cmd k kc Tc in
          let fxt := mvp_red_sw_b2 Σ tg true in let fxs := mvp_src_sw_b2 Σ tg true in
          let gn := mvp_born_first_n2 k bat fxt fxs 0 Tc in
          let gb := mvp_born_first_g bat 0 Tc in
          let gs := mvp_slead tg mvp_ssw k 0 Tc in
          let g := Nat.min gs gn in
          let ln2 := mvp_born_leadb_n2 lic lsc tg C cmd k Tc bat fxt fxs bc c in
          let lgx := mvp_born_leadb_gx lic lsc tg C cmd k Tc bat bc c in
          let fx := forallb (fun i : nat * context_decl => let d := i.2 in let q := i.1 in
            if negb (arm31 C cmd q d == 2) then true else
            if isSome (bat q d.(decl_type)) then true else
            mvp_fix_n2b true Σ tg g q (subst (List.rev k.2) q (subst_instance k.1.2 d.(decl_type))) (subst_instance k.1.2 d.(decl_sort))) (idx Tc) in
          ["LD35 key=" ^ string_of_nat e.1 ^ " c=" ^ c.(cstr_name) ^ " gs=" ^ string_of_nat gs ^ " gb=" ^ string_of_nat gb ^ " gn=" ^ string_of_nat gn
             ^ " ln2=" ^ b28 ln2 ^ " lgx=" ^ b28 lgx ^ " fx=" ^ b28 fx]) bc.(ind_ctors)) cmd.(ind_bodies)
    | None => [] end) (idx (mvp_bkeys T)) in
  rows.
End D35.
Definition ld35u (P : PT) (u : sort -> sort -> bool) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @ld35 (orcu u) ft ft2 d' tg md2 b.
