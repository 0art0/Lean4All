(* r123: measurements for the born step theorem at the final acceptance (T2) and timings per conjunct (T5) *)
From MetaRocq.SetModel Require Import NestedSupportedTarget NestedMvpBornUp NestedMvpBornSortEq NestedMvpBornL15.
Section D29.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Context (Σ : global_declarations) (kn tg : kername) (md : mutual_inductive_body).
Definition nl29 (l : list nat) : string := "[" ^ String.concat "," (map string_of_nat l) ^ "]".
(* the old-chain hypotheses of mvp_born_target_environment, one row each *)
Definition old29 (i : nat) : list string :=
  match i with
  | 0 => ["OLD source_okb=" ^ b28 (mvp_source_okb md) ^ " block_okb=" ^ b28 (mvp_block_okb md)
            ^ " params_assum=" ^ b28 (forallb is_assumption md.(ind_params))]
  | 1 => ["OLD indexed_capb=" ^ b28 (mvp_indexed_capb Σ kn tg md)]
  | 2 => ["OLD fields_okb=" ^ b28 (mvp_fields_okb Σ kn tg md)]
  | 3 => ["OLD order_capb=" ^ b28 (mvp_order_capb Σ kn tg md)]
  | 4 => ["OLD copy_sorts_okb=" ^ b28 (mvp_copy_sorts_okb Σ kn tg md)]
  | 5 => ["OLD caps_okb=" ^ b28 (mvp_caps_okb Σ kn tg md)]
  | 6 => ["OLD deps_gokb_true=" ^ b28 (mvp_deps_gokb true Σ kn tg md) ^ " deps_gokb_false=" ^ b28 (mvp_deps_gokb false Σ kn tg md)]
  | _ => [] end.
(* nested_mvp_itargetb on the emitted born block, originals and copies apart *)
Definition itg29 (b : mvp_bshared) : list string :=
  let u := Instance.of_level_instance (abstract_instance md.(ind_universes)) in
  let origs := b.(bsh_sh).(msh_origs) in let cps := b.(bsh_cps) in
  let no := #|origs| in
  let f := nested_mvp_orig_bodyb tg u no (mvp_params md) in
  let det (v : nested_body_view) : list string :=
    (if Sort.is_propositional v.(nbv_sort) then ["propositional"] else []) ++
    flat_map (fun c : ident * nested_constructor_view =>
      let F := nested_constructor_fields tg u no c.2 in
      (if forallb is_assumption F then [] else [c.1 ^ ":letin"]) ++
      (if rec_args_ok tg [] F then [] else [c.1 ^ ":rec_args"])) v.(nbv_constructors) in
  ("ITG itargetb=" ^ b28 (nested_mvp_itargetb tg md.(ind_universes) (mvp_params md) origs cps)
     ^ " origs=" ^ string_of_nat no ^ " copies=" ^ string_of_nat #|cps|
     ^ " origs_bad=" ^ nl29 (fk f (idx origs)) ^ " copies_bad=" ^ nl29 (fk f (idx cps)))
  :: firstn 40 (flat_map (fun e : nat * nested_body_view => if f e.2 then [] else
       ["ITG body=" ^ string_of_nat e.1 ^ " " ^ String.concat " " (firstn 12 (det e.2))]) (idx (origs ++ cps))).
(* L3b: born fields of the copies whose two-sided sort test fails (lift arm of the n3u check) *)
Definition l3b29 (b : mvp_bshared) : list string :=
  let T := bsh_T b in
  let rows := map (fun e : nat * mvp_key => let k := e.2 in
    match mvp_container Σ k with
    | Some cmd => let kc := mvp_bcaps T k in
       let l := flat_map (fun bc => flat_map (fun c => let Tc := List.rev c.(cstr_args) in
          flat_map (fun qd : nat * context_decl =>
             match mvp_bixk_at_n2 true Σ tg md T k.1.1 cmd k kc Tc qd.1 qd.2.(decl_type) with
             | Some r => [(mvp_born_sortb_n3e true Σ tg T k.1.1 cmd k kc qd.1 qd.2 (Some r),
                           mvp_born_upb_n3 true Σ tg T k.1.1 cmd k kc qd.1 qd.2 (Some r))]
             | None => [] end) (idx Tc)) bc.(ind_ctors)) cmd.(ind_bodies) in
       (e.1, (#|l|, (#|filter (fun x : bool * bool => negb x.1) l|, #|filter (fun x : bool * bool => negb x.1 && negb x.2) l|)))
    | None => (e.1, (0, (0, 0))) end) (idx (mvp_bkeys T)) in
  ("L3B keys=" ^ string_of_nat #|rows| ^ " born_fields=" ^ string_of_nat (list_sum (map (fun r => r.2.1) rows))
     ^ " lift_arm=" ^ string_of_nat (list_sum (map (fun r => r.2.2.1) rows))
     ^ " neither=" ^ string_of_nat (list_sum (map (fun r => r.2.2.2) rows)))
  :: flat_map (fun r : nat * (nat * (nat * nat)) => if r.2.2.1 == 0 then [] else
       ["L3B key=" ^ string_of_nat r.1 ^ " born=" ^ string_of_nat r.2.1 ^ " lift=" ^ string_of_nat r.2.2.1 ^ " neither=" ^ string_of_nat r.2.2.2]) rows.
(* annotated sort of a field that is a reference into the block vs the declared sort of the referenced body *)
Fixpoint hd29 (t : term) : option nat :=
  match t with
  | tInd ind _ _ => if ind.(inductive_mind) == tg then Some ind.(inductive_ind) else None
  | _ => None end.
Fixpoint hdp29 (t : term) : option nat :=
  match t with
  | tProd _ _ _ _ B => hdp29 B
  | tInd ind _ _ => if ind.(inductive_mind) == tg then Some ind.(inductive_ind) else None
  | _ => None end.
Definition smm29 (b : mvp_bshared) : list string :=
  let mt := b.(bsh_mt) in let no := #|b.(bsh_sh).(msh_origs)| in
  let refs := flat_map (fun ib : nat * one_inductive_body => flat_map (fun c => flat_map (fun d : context_decl =>
      match hd29 d.(decl_type) with
      | Some j => match nth_error mt.(ind_bodies) j with
                  | Some bj => [((ib.1, j), (d.(decl_sort) == bj.(ind_sort), mvp_seqb d.(decl_sort) bj.(ind_sort)), c.(cstr_name))]
                  | None => [] end
      | None => [] end) c.(cstr_args)) ib.2.(ind_ctors)) (idx mt.(ind_bodies)) in
  let prods := flat_map (fun ib : nat * one_inductive_body => flat_map (fun c => flat_map (fun d : context_decl =>
      match d.(decl_type) with tProd _ _ _ _ _ => match hdp29 d.(decl_type) with Some j => [(ib.1, j)] | None => [] end | _ => [] end)
      c.(cstr_args)) ib.2.(ind_ctors)) (idx mt.(ind_bodies)) in
  let cls (so to : bool) := filter (fun r : (nat * nat) * (bool * bool) * ident => Bool.eqb (r.1.1.1 <? no) so && Bool.eqb (r.1.1.2 <? no) to) refs in
  let line nm (l : list ((nat * nat) * (bool * bool) * ident)) :=
    "SMM " ^ nm ^ " total=" ^ string_of_nat #|l| ^ " neq=" ^ string_of_nat #|filter (fun r => negb r.1.2.1) l|
      ^ " neq_oracle=" ^ string_of_nat #|filter (fun r => negb r.1.2.2) l| in
  [ "SMM bodies=" ^ string_of_nat #|mt.(ind_bodies)| ^ " origs=" ^ string_of_nat no ^ " product_fields_into_block=" ^ string_of_nat #|prods|
      ^ " (to copies " ^ string_of_nat #|filter (fun p : nat * nat => no <=? p.2) prods| ^ ")";
    line "orig->orig" (cls true true); line "orig->copy" (cls true false);
    line "copy->orig" (cls false true); line "copy->copy" (cls false false) ] ++
  firstn 30 (map (fun r : (nat * nat) * (bool * bool) * ident =>
     "SMM neq body=" ^ string_of_nat r.1.1.1 ^ " ctor=" ^ r.2 ^ " ref=" ^ string_of_nat r.1.1.2 ^ " oracle_eq=" ^ b28 r.1.2.2)
     (filter (fun r => negb r.1.2.1) refs)).
(* the conjuncts of the final acceptance, one by one (timings) *)
Definition fin29 (md0 : mutual_inductive_body) (b : mvp_bshared) (i : nat) : list string :=
  let T := bsh_T b in let Lf := fun T => mvp_tab_levels_e Σ md0 md T in
  let lic := mvp_lic_p (mvp_copy_cvy10 Σ) Σ in let lsc := mvp_lsc_p (mvp_copy_cvy10 Σ) Σ in
  match i with
  | 0 => ["FIN levels card=" ^ string_of_nat (LevelSet.cardinal (Lf T))]
  | 1 => ["FIN closedb_n2=" ^ b28 (mvp_bixk_closedb_n2 true Σ tg md T)]
  | 2 => ["FIN allb_n3u=" ^ b28 (mvp_born_allb_n3u true Σ tg md (lookup_global Σ) mvp_poly_inst (mvp_copy_cvy10 Σ) (Some (Lf T)) b)]
  | 3 => ["FIN ctorsb_n3x2=" ^ b28 (mvp_born_ctorsb_n3x2 true lic lsc Σ tg md b.(bsh_sh).(msh_keys) T)]
  | 4 => ["FIN consb_t=" ^ b28 (mvp_born_consb_t Σ md b.(bsh_sh).(msh_keys) T)]
  | 5 => ["FIN keyb_bgb=" ^ b28 (mvp_born_keyb_bgb true Σ tg md lic lsc (mvp_xoko_x Σ) b)]
  | 6 => ["FIN copies_validb=" ^ b28 (mvp_copies_validb_bsh Σ kn tg md b)]
  | 7 => ["FIN copy_capb_lb_l=" ^ b28 (mvp_copy_capb_lb_l true Σ kn tg md (acb15 Σ kn tg md) (mvp_copy_dv10 Σ) lic lsc (mvp_xoko_x Σ) (Lf T) b)]
  | 8 => ["FIN origs_validb=" ^ b28 (mvp_origs_validb_bsh kn tg md b)]
  | 9 => ["FIN gul15b=" ^ b28 (mvp_born_okb_gul15b true Σ kn tg md (acb15 Σ kn tg md) Lf b)]
  | _ => [] end.
End D29.
Definition old29u (P : PT) (i : nat) (u : sort -> sort -> bool) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @old29 (orcu u) d' kn tg md2 i.
Definition itg29u (P : PT) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in itg29 tg md2 b.
Definition l3b29u (P : PT) (u : sort -> sort -> bool) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @l3b29 (orcu u) ft ft2 d' tg md2 b.
Definition smm29u (P : PT) (u : sort -> sort -> bool) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @smm29 (orcu u) tg b.
Definition fin29u (P : PT) (i : nat) (u : sort -> sort -> bool) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @fin29 (orcu u) ft ft2 d' kn tg md2 md' b i.
