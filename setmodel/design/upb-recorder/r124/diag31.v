(* r124: L2a/L2b measurements: syntactic vs oracle cap test per key; n2 sorts vs old/generic sorts per field *)
From MetaRocq.SetModel Require Import NestedMvpCapT.
Section D31.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Context (Σ : global_declarations) (kn tg : kername) (md : mutual_inductive_body).
Definition arm31 C cmd q (d : context_decl) : nat :=
  match mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q d.(decl_type) with
  | mk_rec _ _ => 0 | mk_pi _ _ _ _ _ _ => 1 | mk_fixed => 2 end.
(* per field: (arm, n2 == syn, n2 == generic-oracle, n2 =oracle syn, born) *)
Definition srt31 (b : mvp_bshared) : list string :=
  let T := bsh_T b in
  let rows := flat_map (fun e : nat * mvp_key => let k := e.2 in
    match mvp_container Σ k with
    | Some cmd => let kc := mvp_bcaps T k in let C := k.1.1 in
       let ok1 := mvp_cap_sorts_okb kc k.1.2 cmd in let ok2 := mvp_cap_sorts_okb_u kc k.1.2 cmd in
       [(e.1, (ok1, ok2), flat_map (fun bc => flat_map (fun c =>
          let L := List.rev (mvp_inst_sorts k.1.2 c.(cstr_args)) in
          let Tc := List.rev c.(cstr_args) in
          let a := mvp_copy_sorts_sh_n2 true Σ tg C cmd k kc 0 L in
          let o := mvp_copy_sorts_sh tg C cmd k kc 0 L in
          let g := mvp_copy_sorts_sh_t mvp_cap_sort_okb_u tg C cmd k kc 0 L in
          map (fun i : nat * context_decl =>
            let sa := option_map decl_sort (nth_error a i.1) in
            let so := option_map decl_sort (nth_error o i.1) in
            let sg := option_map decl_sort (nth_error g i.1) in
            let born := match nth_error Tc i.1 with Some dd => isSome (mvp_bixk_at_n2 true Σ tg md T C cmd k kc Tc i.1 dd.(decl_type)) | None => false end in
            (arm31 C cmd i.1 i.2, sa == so, sa == sg,
             match sa, sg with Some x, Some y => mvp_seqb x y | _, _ => false end, born)) (idx L)) bc.(ind_ctors)) cmd.(ind_bodies))]
    | None => [] end) (idx (mvp_bkeys T)) in
  let F := flat_map (fun r => r.2) rows in
  let cnt (p : nat * bool * bool * bool * bool -> bool) := string_of_nat #|filter p F| in
  [ "SRT keys=" ^ string_of_nat #|rows| ^ " okb_diff=" ^ string_of_nat #|filter (fun r : nat * (bool * bool) * _ => negb (Bool.eqb r.1.2.1 r.1.2.2)) rows|
      ^ " okb_syn_true=" ^ string_of_nat #|filter (fun r : nat * (bool * bool) * _ => r.1.2.1) rows|
      ^ " okb_u_true=" ^ string_of_nat #|filter (fun r : nat * (bool * bool) * _ => r.1.2.2) rows|;
    "SRT fields=" ^ string_of_nat #|F| ^ " rec=" ^ cnt (fun x => x.1.1.1.1 == 0) ^ " pi=" ^ cnt (fun x => x.1.1.1.1 == 1)
      ^ " fixed=" ^ cnt (fun x => x.1.1.1.1 == 2) ^ " born=" ^ cnt (fun x => x.2);
    "SRT n2<>syn=" ^ cnt (fun x => negb x.1.1.1.2) ^ " n2<>gen_u=" ^ cnt (fun x => negb x.1.1.2)
      ^ " n2<>gen_u_oracle=" ^ cnt (fun x => negb x.1.2)
      ^ " fixed_n2<>gen_u=" ^ cnt (fun x => (x.1.1.1.1 == 2) && negb x.1.1.2)
      ^ " fixed_nonborn_n2<>gen_u=" ^ cnt (fun x => (x.1.1.1.1 == 2) && negb x.2 && negb x.1.1.2)
      ^ " fixed_nonborn_n2<>gen_u_oracle=" ^ cnt (fun x => (x.1.1.1.1 == 2) && negb x.2 && negb x.1.2)
      ^ " nonfixed_n2<>gen_u=" ^ cnt (fun x => negb (x.1.1.1.1 == 2) && negb x.1.1.2) ].
End D31.
Definition srt31u (P : PT) (u : sort -> sort -> bool) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @srt31 (orcu u) ft ft2 d' tg md2 b.
