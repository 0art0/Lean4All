(* run 112 recorder body: n11 args + every conjunct of mvp_born_okb_gu (acb := n11), parameterised by upb. *)
Definition fk {A} (f : A -> bool) (l : list (nat * A)) := flat_map (fun p => if f p.2 then [] else [p.1]) l.
Definition bl (b : bool) : list nat := if b then [] else [0].
Section Ck.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Context (Σ : global_declarations) (kn tg : kername) (md : mutual_inductive_body).
Definition acb11 ue mt caps k cmd : bool := mvp_args_capb_n11 ue Σ kn tg md mt caps k cmd.
Definition acbt (ue : option LevelSet.t) (mt : mutual_inductive_body) (caps : list nested_binder) (k : mvp_key) (cmd : mutual_inductive_body) : bool := true.
Definition ctk keys T k : bool * bool := match mvp_container Σ k with
  | Some cmd => let kc := mvp_bcaps T k in
    (forallb (fun b => forallb (fun c => let Tc := List.rev c.(cstr_args) in
        mvp_born_leadb_n3 true Σ tg md T k.1.1 cmd k kc Tc b c) b.(ind_ctors)) cmd.(ind_bodies),
     forallb (fun b => forallb (fun c => let Tc := List.rev c.(cstr_args) in
        existsb (fun k0 => k == k0) keys || alli (mvp_born_redcb_n3 true Σ tg md T k.1.1 cmd k kc Tc) 0 Tc) b.(ind_ctors)) cmd.(ind_bodies))
  | None => (true, true) end.
Definition keyk (b : mvp_bshared) k : list nat := match mvp_container Σ k with
  | Some cmd => let caps := mvp_bcaps b.(bsh_T) k in
      let ue := if mvp_container_capb_atl_n3 true Σ tg md b.(bsh_T) None k cmd b.(bsh_mt) caps then None else Some (mvp_levels md cmd) in
      if mvp_icontainer_nu cmd then if cmd.(ind_npars) =? #|k.2| then
      if mvp_copy_orderb Σ k.1.1 cmd then
      if mvp_s2_key_okb Σ tg mvp_ssw k cmd then
        if mvp_beta_key_okb_wyl ue Σ tg md true (mvp_beta_alt ue Σ tg md kn caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd then [] else [5]
      else [4] else [3] else [2] else [1]
    | None => [] end.
Definition consk (L : LevelSet.t) keys k : bool := if existsb (fun k0 => k == k0) keys then true else
    match mvp_container Σ k with
    | Some cmd => if mvp_poly_inst cmd.(ind_universes) k.1.2 then forallb (mvp_univ_okb L) k.1.2 else false
    | None => true end.
Fixpoint wu11 Le mt caps ui (i : nat) prev (args : list term) (ps : context) : list nat :=
  match args, ps with
  | a :: args, p :: ps =>
    let p' := mvp_inst_decl ui prev p in
    let rd := mvp_rcd_arg Σ tg mt ui p' a in
    (if mvp_arg_capb_n11 (Some Le) Σ kn tg md mt caps ui rd p' then [] else [i])
    ++ wu11 Le mt caps ui (S i) (a :: prev) args ps
  | _, _ => [] end.
Definition argsf Le (b : mvp_bshared) : list nat :=
  flat_map (fun e : nat * (mvp_key * list nested_binder) => let e1 := e.2 in
     match mvp_container Σ e1.1 with
     | Some cmd => map (fun i => e.1 * 100 + i) (wu11 Le b.(bsh_mt) e1.2 e1.1.1.2 0 [] e1.1.2 (List.rev cmd.(ind_params)))
     | None => [] end) (idx b.(bsh_T)).
Definition capf acb L (b : mvp_bshared) : list nat :=
  fk (fun e : mvp_key * list nested_binder => match mvp_container Σ e.1 with
    | Some cmd => mvp_container_capb_g_l true Σ tg md acb L b.(bsh_T) e.1 cmd b.(bsh_mt) e.2
    | None => true end) (idx b.(bsh_T)).
Definition chk (b : mvp_bshared) (Le : LevelSet.t) (j : nat) : list nat :=
  let T := bsh_T b in let L := mvp_tab_levels Σ md T in
  let lk := lookup_global Σ in let cv := mvp_copy_cvy Σ in let oki := mvp_poly_inst in
  let ik := b.(bsh_sh).(msh_ik) in let keys := b.(bsh_sh).(msh_keys) in let no := #|b.(bsh_sh).(msh_origs)| in
  let ks := idx (mvp_bkeys T) in
  match j with
  | 0 => bl (mvp_bixk_closedb_n2 true Σ tg md T)
  | 1 => fk (mvp_born_allb_n3u_k true Σ tg md ik keys b.(bsh_mt) no lk oki cv (Some L) T) ks
  | 2 => fk (fun k => (ctk keys T k).1) ks
  | 3 => fk (fun k => (ctk keys T k).2) ks
  | 4 => fk (consk L keys) ks
  | 5 => flat_map (fun p => map (fun c => p.1 * 10 + c) (keyk b p.2)) ks
  | 6 => bl (mvp_copies_validb_bsh Σ kn tg md b)
  | 7 => capf acb11 L b
  | 8 => capf acbt L b
  | 9 => capf acb11 Le b
  | 10 => bl (mvp_copies_recb_sh tg md no b.(bsh_cps) && mvp_caps_closedb_k Σ kn tg md ik)
  | 11 => bl (mvp_origs_validb_bsh kn tg md b)
  | 12 => bl (mvp_born_okb_gu true Σ kn tg md acb11 lk oki cv b)
  | 13 => argsf Le b
  | 14 => argsf L b
  | 15 => bl (mvp_born_allb_n3u true Σ tg md lk oki cv (Some L) b)
  | 16 => bl (mvp_born_ctorsb_n3 true Σ tg md keys T)
  | 17 => bl (mvp_born_keyb_n3 true Σ kn tg md b)
  | 18 => bl (mvp_born_consb_t Σ md keys T)
  | _ => [] end.
End Ck.
Definition prep {orc : mvp_orc} (_ : unit) :=
  let mk := mvp_mutualize_kk cs rest in
  let d' := mk.1 in
  let md' := mvp_kk_ren mk.2 kn md in
  let tg := mvp_target_name d' kn in
  match mvp_born_pre_env d' kn md' with
  | Some md2 =>
    let ks := mvp_env_consts d' in
    let ft := mvp_ngen_copy_ft_wln_ks true mvp_wl_default ks d' kn tg md2 in
    let ft2 := mvp_ngen_copy_ft2nfr_ks (ft := ft) 8 true mvp_wl_default ks d' kn tg md2 in
    let b := mvp_bshare_bixk_n3 (ft := ft) (ft2 := ft2) true d' kn tg md2 in
    let L := mvp_tab_levels d' md2 (bsh_T b) in
    Some (d', tg, md2, ft, ft2, b, LevelSet.union L (envlv d'))
  | None => None end.
Definition prepu (u : sort -> sort -> bool) := @prep (orcu u) tt.
Definition chku (P : global_declarations * kername * mutual_inductive_body * mvp_ftab * mvp_ftab2 * mvp_bshared * LevelSet.t)
  (j : nat) (u : sort -> sort -> bool) : list nat :=
  let '(d', tg, md2, ft, ft2, b, Le) := P in @chk (orcu u) ft ft2 d' kn tg md2 b Le j.
Definition ntab (P : global_declarations * kername * mutual_inductive_body * mvp_ftab * mvp_ftab2 * mvp_bshared * LevelSet.t) : nat :=
  #|bsh_T P.1.2|.
Definition srt (s : sort) : nat * list (Level.t * nat) :=
  match s with sProp => (0, []) | sSProp => (1, []) | sType u => (2, LevelExprSet.elements u) end.
Definition seqb (s s' : sort) : bool := s == s'.
Definition tabs := (ok115, C49, C111).
