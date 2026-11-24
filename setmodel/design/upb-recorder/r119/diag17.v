(* r118 diag17: key check with the beta-lead test at the lead oracle d2-or-d8 (mvp_beta_key_okb_wylx),
   reading the compiled block from the table (msh_mt) or the born block (bsh_mt) *)
From MetaRocq.SetModel Require Import NestedMvpCtorTyping.
Section D17.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Context (Σ : global_declarations) (kn tg : kername) (md : mutual_inductive_body).
Definition l17 := mvp_copy_cvy8 Σ.
Definition keyk17 (mtc : mutual_inductive_body) (b : mvp_bshared) (k : mvp_key) : list nat :=
  match mvp_container Σ k with
  | Some cmd => let caps := mvp_bcaps b.(bsh_T) k in let ue := kue Σ tg md b k cmd in
    (if mvp_icontainer_nu cmd then [] else [1]) ++ (if cmd.(ind_npars) =? #|k.2| then [] else [2]) ++
    (if mvp_copy_orderb Σ k.1.1 cmd then [] else [3]) ++ (if mvp_s2_key_okb Σ tg mvp_ssw k cmd then [] else [4]) ++
    (if mvp_beta_key_okb_wylx l17 ue Σ tg md (mvp_beta_alt_mt ue Σ tg md mtc caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd then [] else [5])
  | None => [] end.
Definition kys17 (b : mvp_bshared) : list (nat * list nat) :=
  filter (fun e => negb (is_nil e.2)) (map (fun e : nat * mvp_key => (e.1, keyk17 b.(bsh_sh).(msh_mt) b e.2)) (idx (mvp_bkeys b.(bsh_T)))).
Definition kys17b (b : mvp_bshared) : list (nat * list nat) :=
  filter (fun e => negb (is_nil e.2)) (map (fun e : nat * mvp_key => (e.1, keyk17 b.(bsh_mt) b e.2)) (idx (mvp_bkeys b.(bsh_T)))).
Definition keyshx (b : mvp_bshared) : bool := mvp_born_keyb_shx true Σ tg md l17 b.
(* the old copies whose arity differs between the compiled block and the born block *)
Definition vdiff (b : mvp_bshared) : list nat :=
  fk (fun p : nested_body_view * nested_body_view =>
      let a := mvp_varity p.1 in let c := mvp_varity p.2 in
      eqb a.2 c.2 && eqb (map nb_type a.1.1) (map nb_type c.1.1) && eqb (map nb_type a.1.2) (map nb_type c.1.2))
    (idx (combine (mvp_copies Σ kn tg md) b.(bsh_cps))).
End D17.
Definition kys17u (P : PT) (u : sort -> sort -> bool) : list (nat * list nat) :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @kys17 (orcu u) ft ft2 d' tg md2 b.
Definition kys17bu (P : PT) (u : sort -> sort -> bool) : list (nat * list nat) :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @kys17b (orcu u) ft ft2 d' tg md2 b.
Definition keyshxu (P : PT) (u : sort -> sort -> bool) : bool :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @keyshx (orcu u) ft ft2 d' tg md2 b.
Definition vdiffu (P : PT) : list nat :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @vdiff ft d' kn tg md2 b.
