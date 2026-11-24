(* r120 diag23: the acceptance conjunct by conjunct at the raise oracle d9 (run 120, [mvp_cv_d10]: sort equality
   through the oracle, lift composition), and the table listing by key (ents11) used to match the tables of the two key modes. *)
Section D26.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Context (Σ : global_declarations) (kn tg : kername) (md : mutual_inductive_body).
Definition dv10 := mvp_cv_d10 (lookup_global Σ) mvp_poly_inst Σ.
Definition c11 := mvp_cv_or (mvp_copy_cvy Σ) dv10.
Definition lic11 := mvp_lic_p c11 Σ.
Definition lsc11 := mvp_lsc_p c11 Σ.
Definition al11 (md0 : mutual_inductive_body) (b : mvp_bshared) : list nat :=
  let T := bsh_T b in let Le := mvp_tab_levels_e Σ md0 md T in
  let lk := lookup_global Σ in let oki := mvp_poly_inst in
  let ik := b.(bsh_sh).(msh_ik) in let keys := b.(bsh_sh).(msh_keys) in let no := #|b.(bsh_sh).(msh_origs)| in
  fk (mvp_born_allb_n3u_k true Σ tg md ik keys b.(bsh_mt) no lk oki c11 (Some Le) T) (idx (mvp_bkeys T)).
Definition cfl11 (ue : option LevelSet.t) T k cmd mt caps : nat :=
  if negb (closedu_instance 0 k.1.2) then 1 else
  if negb (mvp_args_capb_n15 ue Σ kn tg md mt caps k cmd) then 2 else
  if negb (mvp_rec_ctors_okb_n3 true Σ tg md T k caps cmd) then 3 else
  if negb (mvp_ctors_allb cmd (mvp_rec_sorts_okb k.1.1 cmd 0)) then 4 else
  if negb (mvp_lead_xb Σ lic11 k.1.1 cmd) then 5 else
  if negb (mvp_copy_indices_xb Σ dv10 ue k cmd) then 6 else
  if mvp_container_capb_atl_lx true Σ tg md (acb15 Σ kn tg md) dv10 lic11 lsc11 T ue k cmd mt caps then 0 else 7.
Definition cffl11 (md0 : mutual_inductive_body) (b : mvp_bshared) : list (nat * (nat * nat)) :=
  let T := bsh_T b in let Le := mvp_tab_levels_e Σ md0 md T in
  flat_map (fun e : nat * (mvp_key * list nested_binder) => match mvp_container Σ e.2.1 with
    | Some cmd => let a := cfl11 None T e.2.1 cmd b.(bsh_mt) e.2.2 in let c := cfl11 (Some Le) T e.2.1 cmd b.(bsh_mt) e.2.2 in
        if (a =? 0) || (c =? 0) then [] else [(e.1, (a, c))]
    | None => [] end) (idx T).
Definition capfl11 (md0 : mutual_inductive_body) (b : mvp_bshared) : list nat :=
  let L := mvp_tab_levels_e Σ md0 md (bsh_T b) in
  fk (fun e : mvp_key * list nested_binder => match mvp_container Σ e.1 with
    | Some cmd => mvp_container_capb_lx_l true Σ tg md (acb15 Σ kn tg md) dv10 lic11 lsc11 L b.(bsh_T) e.1 cmd b.(bsh_mt) e.2
    | None => true end) (idx b.(bsh_T)).
Definition ct11 (b : mvp_bshared) : list nat :=
  let T := bsh_T b in
  fk (fun k : mvp_key => match mvp_container Σ k with
    | Some cmd => let kc := mvp_bcaps T k in
       forallb (fun bc => forallb (fun c => mvp_born_leadb_n3x true lic11 lsc11 Σ tg md T k.1.1 cmd k kc (List.rev c.(cstr_args)) bc c) bc.(ind_ctors)) cmd.(ind_bodies)
    | None => true end) (idx (mvp_bkeys T)).
Definition keyk11 (mtc : mutual_inductive_body) (b : mvp_bshared) (k : mvp_key) : list nat :=
  match mvp_container Σ k with
  | Some cmd => let caps := mvp_bcaps b.(bsh_T) k in let ue := kue Σ tg md b k cmd in
    (if mvp_icontainer_nu cmd then [] else [1]) ++ (if cmd.(ind_npars) =? #|k.2| then [] else [2]) ++
    (if mvp_order_gb lsc11 ue Σ tg k.1.1 k cmd then [] else [3]) ++ (if mvp_s2_key_okb Σ tg mvp_ssw k cmd then [] else [4]) ++
    (if mvp_beta_key_okb_wylx_g lic11 lsc11 ue Σ tg md (mvp_beta_alt_mt ue Σ tg md mtc caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd then [] else [5])
  | None => [] end.
Definition kys11 (b : mvp_bshared) : list (nat * list nat) :=
  filter (fun e => negb (is_nil e.2)) (map (fun e : nat * mvp_key => (e.1, keyk11 b.(bsh_sh).(msh_mt) b e.2)) (idx (mvp_bkeys b.(bsh_T)))).
Definition kys11b (b : mvp_bshared) : list (nat * list nat) :=
  filter (fun e => negb (is_nil e.2)) (map (fun e : nat * mvp_key => (e.1, keyk11 b.(bsh_mt) b e.2)) (idx (mvp_bkeys b.(bsh_T)))).
(* the table by key: index, number of captures, capture sorts, sorts of the copy bodies in bsh_mt, key *)
Definition ents11 (b : mvp_bshared) : list string :=
  let T := bsh_T b in
  map (fun e : nat * (mvp_key * list nested_binder) => let k := e.2.1 in let kc := e.2.2 in
    "ENTRY " ^ string_of_nat e.1 ^ " old=" ^ b01 (existsb (fun k0 => k == k0) b.(bsh_sh).(msh_keys))
    ^ " ncaps=" ^ string_of_nat #|kc|
    ^ " capsorts=[" ^ String.concat "," (map (fun nb => string_of_sort nb.(nb_sort)) kc) ^ "]"
    ^ match mvp_container Σ k with
      | Some cmd => " okb_syn=" ^ b01 (mvp_cap_sorts_okb kc k.1.2 cmd) ^ " okb_u=" ^ b01 (mvp_cap_sorts_okb_u kc k.1.2 cmd)
         ^ " bodysort@k=" ^ String.concat "," (map (fun bc => string_of_sort bc.(ind_sort)@[k.1.2]) cmd.(ind_bodies))
         ^ " copysort=" ^ String.concat "," (map (fun bc => string_of_sort (mvp_cap_sort_u kc k.1.2 cmd bc.(ind_sort)@[k.1.2])) cmd.(ind_bodies))
      | None => " nocontainer" end
    ^ " KEY " ^ kstr k) (idx T).
End D26.
Definition al11u (P : PT) (u : sort -> sort -> bool) : list nat :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @al11 (orcu u) ft ft2 d' tg md2 md' b.
Definition cffl11u (P : PT) (u : sort -> sort -> bool) :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @cffl11 (orcu u) ft ft2 d' kn tg md2 md' b.
Definition capfl11u (P : PT) (u : sort -> sort -> bool) : list nat :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @capfl11 (orcu u) ft ft2 d' kn tg md2 md' b.
Definition ct11u (P : PT) (u : sort -> sort -> bool) : list nat :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @ct11 (orcu u) ft ft2 d' tg md2 b.
Definition kys11u (P : PT) (u : sort -> sort -> bool) : list (nat * list nat) :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @kys11 (orcu u) ft ft2 d' tg md2 b.
Definition kys11bu (P : PT) (u : sort -> sort -> bool) : list (nat * list nat) :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @kys11b (orcu u) ft ft2 d' tg md2 b.
Definition ents11u (P : PT) (u : sort -> sort -> bool) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @ents11 (orcu u) d' b.
