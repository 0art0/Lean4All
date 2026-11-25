From MetaRocq.SetModel Require Import NestedMvpXOracle NestedMvpBetaX NestedMvpXOracleS NestedMvpBornFields NestedMvpBornLeadGx2 NestedMvpBornL12 NestedMvpBornL15.
Section D26p.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Context (Σ : global_declarations) (kn tg : kername) (md : mutual_inductive_body).
Definition lic14 := mvp_lic_p (mvp_copy_cvy10 Σ) Σ.
Definition lsc14 := mvp_lsc_p (mvp_copy_cvy10 Σ) Σ.
Definition g13 (md0 : mutual_inductive_body) (b : mvp_bshared) : bool :=
  mvp_born_okb_gul13 true Σ kn tg md (acb15 Σ kn tg md) (fun T => mvp_tab_levels_e Σ md0 md T) b.
Definition g14b (md0 : mutual_inductive_body) (b : mvp_bshared) : bool :=
  mvp_born_okb_gul14b true Σ kn tg md (acb15 Σ kn tg md) (fun T => mvp_tab_levels_e Σ md0 md T) b.
Definition g14s (md0 : mutual_inductive_body) (b : mvp_bshared) : bool :=
  mvp_born_okb_gul14s true Σ kn tg md (acb15 Σ kn tg md) (fun T => mvp_tab_levels_e Σ md0 md T) b.
Definition g14 (md0 : mutual_inductive_body) (b : mvp_bshared) : bool :=
  mvp_born_okb_gul14 true Σ kn tg md (acb15 Σ kn tg md) (fun T => mvp_tab_levels_e Σ md0 md T) b.
Definition g15b (md0 : mutual_inductive_body) (b : mvp_bshared) : bool :=
  mvp_born_okb_gul15b true Σ kn tg md (acb15 Σ kn tg md) (fun T => mvp_tab_levels_e Σ md0 md T) b.
Definition g15s (md0 : mutual_inductive_body) (b : mvp_bshared) : bool :=
  mvp_born_okb_gul15s true Σ kn tg md (acb15 Σ kn tg md) (fun T => mvp_tab_levels_e Σ md0 md T) b.
Definition g15 (md0 : mutual_inductive_body) (b : mvp_bshared) : bool :=
  mvp_born_okb_gul15 true Σ kn tg md (acb15 Σ kn tg md) (fun T => mvp_tab_levels_e Σ md0 md T) b.
(* the acceptances are the lazy disjunctions of their arms, by definition *)
Lemma g14_eq md0 b : g14 md0 b = if g13 md0 b then true else if g14b md0 b then true else g14s md0 b.
Proof. reflexivity. Qed.
Lemma g15_eq md0 b : g15 md0 b = if g14 md0 b then true else if g15b md0 b then true else g15s md0 b.
Proof. reflexivity. Qed.
(* keys whose lead check [mvp_born_leadb_n3x2] fails; the whole conjunct [mvp_born_ctorsb_n3x2] *)
Definition ct14 (b : mvp_bshared) : list nat :=
  let T := bsh_T b in
  fk (fun k : mvp_key => match mvp_container Σ k with
    | Some cmd => let kc := mvp_bcaps T k in
       forallb (fun bc => forallb (fun c => mvp_born_leadb_n3x2 true lic14 lsc14 Σ tg md T k.1.1 cmd k kc (List.rev c.(cstr_args)) bc c) bc.(ind_ctors)) cmd.(ind_bodies)
    | None => true end) (idx (mvp_bkeys T)).
Definition ctb14 (b : mvp_bshared) : bool :=
  mvp_born_ctorsb_n3x2 true lic14 lsc14 Σ tg md b.(bsh_sh).(msh_keys) b.(bsh_T).
(* entries whose born-aware entry check fails, the open-argument oracle being a parameter *)
Definition capfl14 (xof : option LevelSet.t -> list term -> term -> term -> bool) (md0 : mutual_inductive_body) (b : mvp_bshared) : list nat :=
  let L := mvp_tab_levels_e Σ md0 md (bsh_T b) in
  fk (fun e : mvp_key * list nested_binder => match mvp_container Σ e.1 with
    | Some cmd => mvp_container_capb_lb_l true Σ tg md (acb15 Σ kn tg md) (mvp_copy_dv10 Σ) lic14 lsc14 xof L b.(bsh_T) e.1 cmd b.(bsh_mt) e.2
    | None => true end) (idx b.(bsh_T)).
(* failing sub-checks of the born-aware key check, per key (5 = the beta part) *)
Definition keyk14 (xof : option LevelSet.t -> list term -> term -> term -> bool) (mtc : mutual_inductive_body) (b : mvp_bshared) (k : mvp_key) : list nat :=
  match mvp_container Σ k with
  | Some cmd => let caps := mvp_bcaps b.(bsh_T) k in let ue := kue Σ tg md b k cmd in
    (if mvp_icontainer_nu cmd then [] else [1]) ++ (if cmd.(ind_npars) =? #|k.2| then [] else [2]) ++
    (if mvp_order_gb lsc14 ue Σ tg k.1.1 k cmd then [] else [3]) ++ (if mvp_s2_key_okb Σ tg mvp_ssw k cmd then [] else [4]) ++
    (if mvp_beta_key_okb_n3b true Σ tg md lic14 lsc14 xof b.(bsh_T) ue k cmd mtc caps then [] else [5])
  | None => [] end.
Definition kys14 (xof : option LevelSet.t -> list term -> term -> term -> bool) (atb : bool) (b : mvp_bshared) : list (nat * list nat) :=
  let mtc := if atb then b.(bsh_mt) else b.(bsh_sh).(msh_mt) in
  filter (fun e => negb (is_nil e.2)) (map (fun e : nat * mvp_key => (e.1, keyk14 xof mtc b e.2)) (idx (mvp_bkeys b.(bsh_T)))).
End D26p.
(* (keys failing the lead check, lead conjunct, entries failing the entry check at the gate's oracle, at the new oracle);
   (key check at bsh_mt at the gate's oracle, at bsh_mt at the new oracle, at msh_mt at the new oracle);
   (gul13, gul14b, gul14s, gul15b, gul15s); (gul14, gul15) as the lazy disjunctions of their arms (g14_eq, g15_eq) *)
Definition P26 (P : PT) :=
  let '(d', tg, md2, ft, ft2, b, md') := P in
  let o := orcu uo in
  let a13 := @g13 o ft ft2 d' kn tg md2 md' b in
  let a14b := @g14b o ft ft2 d' kn tg md2 md' b in
  let a14s := @g14s o ft ft2 d' kn tg md2 md' b in
  let a15b := @g15b o ft ft2 d' kn tg md2 md' b in
  let a15s := @g15s o ft ft2 d' kn tg md2 md' b in
  let a14 := if a13 then true else if a14b then true else a14s in
  let a15 := if a14 then true else if a15b then true else a15s in
  ((@ct14 o ft ft2 d' tg md2 b, @ctb14 o ft ft2 d' tg md2 b,
    @capfl14 o ft ft2 d' kn tg md2 (mvp_xoko d') md' b, @capfl14 o ft ft2 d' kn tg md2 (mvp_xoko_x d') md' b),
   (@kys14 o ft ft2 d' tg md2 (mvp_xoko d') true b, @kys14 o ft ft2 d' tg md2 (mvp_xoko_x d') true b,
    @kys14 o ft ft2 d' tg md2 (mvp_xoko_x d') false b),
   (a13, a14b, a14s, a15b, a15s), (a14, a15)).
