(* r121 diag27 (T3 step b): the born-aware checks of NestedMvpBornFields.v on the real table.
   ct12: the born lead check without its first conjunct (mvp_born_leadb_x2); ct12x: the full mvp_born_leadb_x (comparison);
   kys12 / kys12b: the key check mvp_beta_key_okb_gb at the born view (alternatives at msh_mt / bsh_mt);
   bf12b: per key, the numbers of beta-field tests refused with the former list and with the born-aware list. *)
From MetaRocq.SetModel Require Import NestedMvpCtorTyping NestedMvpLateG NestedMvpBornLeadX NestedMvpBornFields.
Section D27.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Context (Σ : global_declarations) (kn tg : kername) (md : mutual_inductive_body).
Definition fb12 (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (kc : list nested_binder) (Tc : context) (q : nat) (tc : term)
  : option nested_field_view :=
  match mvp_born_at Σ tg md T C cmd k kc Tc q tc with
  | Some (_, ind', k', idx) =>
    Some (nfv_container ind' k'.1.2 k'.2 (mvp_params_at (mvp_npars md) (#|kc| + q)) idx (mvp_base_in Σ (mvp_bkeys T) k' + ind'.(inductive_ind)))
  | None => None
  end.
Definition ct12 (b : mvp_bshared) : list nat :=
  let T := bsh_T b in
  fk (fun k : mvp_key => match mvp_container Σ k with
    | Some cmd => let kc := mvp_bcaps T k in
       forallb (fun bc => forallb (fun c => mvp_born_leadb_x2 (lic11 Σ) (lsc11 Σ) Σ tg md T k.1.1 cmd k kc (List.rev c.(cstr_args)) bc c) bc.(ind_ctors)) cmd.(ind_bodies)
    | None => true end) (idx (mvp_bkeys T)).
Definition ct12x (b : mvp_bshared) : list nat :=
  let T := bsh_T b in
  fk (fun k : mvp_key => match mvp_container Σ k with
    | Some cmd => let kc := mvp_bcaps T k in
       forallb (fun bc => forallb (fun c => mvp_born_leadb_x (lic11 Σ) (lsc11 Σ) Σ tg md T k.1.1 cmd k kc (List.rev c.(cstr_args)) bc c) bc.(ind_ctors)) cmd.(ind_bodies)
    | None => true end) (idx (mvp_bkeys T)).
Definition keyk12 (mtc : mutual_inductive_body) (b : mvp_bshared) (k : mvp_key) : bool :=
  match mvp_container Σ k with
  | Some cmd => let caps := mvp_bcaps b.(bsh_T) k in let ue := kue Σ tg md b k cmd in
    mvp_beta_key_okb_gb ue Σ tg md (lic11 Σ) (lsc11 Σ) (fb12 b.(bsh_T) k.1.1 cmd k caps)
      (mvp_beta_alt_mt ue Σ tg md mtc caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd
  | None => true end.
Definition kys12 (b : mvp_bshared) : list nat := fk (keyk12 b.(bsh_sh).(msh_mt) b) (idx (mvp_bkeys b.(bsh_T))).
Definition kys12b (b : mvp_bshared) : list nat := fk (keyk12 b.(bsh_mt) b) (idx (mvp_bkeys b.(bsh_T))).
(* per key: (fields refused with the former list, fields refused with the born-aware list, fields where the two tests differ) *)
Definition bfk12 (mtc : mutual_inductive_body) (b : mvp_bshared) (k : mvp_key) : nat * (nat * nat) :=
  match mvp_container Σ k with
  | Some cmd => let caps := mvp_bcaps b.(bsh_T) k in let ue := kue Σ tg md b k cmd in
    let alt := mvp_beta_alt_mt ue Σ tg md mtc caps k cmd in
    let l := flat_map (fun bc => flat_map (fun c => let A := List.rev c.(cstr_args) in
      map (fun e : nat * context_decl => let X1 := firstn e.1 A in
        (mvp_beta_fieldb_w ue Σ tg md alt (Some (mvp_beta_fdl tg k 0 X1 [])) #|caps| (mvp_cap_doms caps) k e.1 e.2,
         mvp_beta_fieldb_w ue Σ tg md alt (Some (mvp_beta_fdl_b tg k (fb12 b.(bsh_T) k.1.1 cmd k caps A) 0 X1 [])) #|caps| (mvp_cap_doms caps) k e.1 e.2))
        (idx A)) bc.(ind_ctors)) cmd.(ind_bodies) in
    (#|filter (fun p : bool * bool => negb p.1) l|, (#|filter (fun p : bool * bool => negb p.2) l|, #|filter (fun p : bool * bool => negb (eqb p.1 p.2)) l|))
  | None => (0, (0, 0)) end.
Definition bf12b (b : mvp_bshared) : list (nat * (nat * (nat * nat))) :=
  filter (fun e => negb ((e.2.1 =? 0) && (e.2.2.1 =? 0) && (e.2.2.2 =? 0)))
    (map (fun e : nat * mvp_key => (e.1, bfk12 b.(bsh_mt) b e.2)) (idx (mvp_bkeys b.(bsh_T)))).
End D27.
Definition ct12u (P : PT) (u : sort -> sort -> bool) : list nat :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @ct12 (orcu u) ft d' tg md2 b.
Definition ct12xu (P : PT) (u : sort -> sort -> bool) : list nat :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @ct12x (orcu u) ft d' tg md2 b.
Definition kys12u (P : PT) (u : sort -> sort -> bool) : list nat :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @kys12 (orcu u) ft ft2 d' tg md2 b.
Definition kys12bu (P : PT) (u : sort -> sort -> bool) : list nat :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @kys12b (orcu u) ft ft2 d' tg md2 b.
Definition bf12bu (P : PT) (u : sort -> sort -> bool) :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @bf12b (orcu u) ft ft2 d' tg md2 b.
