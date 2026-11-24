(* r119 diag19: the acceptance mvp_born_okb_gul9 conjunct by conjunct (projection-aware lead check lic9,
   inferring late-field check lsc9, g-form order and beta key), and string diagnostics:
   lf9 late fields of ctors lead, or9 order, bk9 beta key, ld9 lead of the cap, ix9 born index instance (T5),
   vs9 sorts of the old copies in the compiled block and in the born table (T3). *)
From MetaRocq.SetModel Require Import NestedMvpInferP NestedMvpLateG NestedMvpBornLeadGx NestedMvpBornLp.
Section D19.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Context (Σ : global_declarations) (kn tg : kername) (md : mutual_inductive_body).
Definition c9 := mvp_copy_cvy8 Σ.
Definition lic9 := mvp_lic_p c9 Σ.
Definition lsc9 := mvp_lsc_p c9 Σ.
Definition infp9 Γ t := mvp_infer_cvp (lookup_global Σ) mvp_poly_inst c9 Γ t.
(* the cap *)
Definition cfl9 (ue : option LevelSet.t) T k cmd mt caps : nat :=
  if negb (closedu_instance 0 k.1.2) then 1 else
  if negb (mvp_args_capb_n15 ue Σ kn tg md mt caps k cmd) then 2 else
  if negb (mvp_rec_ctors_okb_n3 true Σ tg md T k caps cmd) then 3 else
  if negb (mvp_ctors_allb cmd (mvp_rec_sorts_okb k.1.1 cmd 0)) then 4 else
  if negb (mvp_lead_xb Σ lic9 k.1.1 cmd) then 5 else
  if negb (mvp_copy_indices_xb Σ (mvp_copy_dv8 Σ) ue k cmd) then 6 else
  if mvp_container_capb_atl_lx true Σ tg md (acb15 Σ kn tg md) (mvp_copy_dv8 Σ) lic9 lsc9 T ue k cmd mt caps then 0 else 7.
Definition cffl9 (md0 : mutual_inductive_body) (b : mvp_bshared) : list (nat * (nat * nat)) :=
  let T := bsh_T b in let Le := mvp_tab_levels_e Σ md0 md T in
  flat_map (fun e : nat * (mvp_key * list nested_binder) => match mvp_container Σ e.2.1 with
    | Some cmd => let a := cfl9 None T e.2.1 cmd b.(bsh_mt) e.2.2 in let c := cfl9 (Some Le) T e.2.1 cmd b.(bsh_mt) e.2.2 in
        if (a =? 0) || (c =? 0) then [] else [(e.1, (a, c))]
    | None => [] end) (idx T).
Definition capfl9 (md0 : mutual_inductive_body) (b : mvp_bshared) : list nat :=
  let L := mvp_tab_levels_e Σ md0 md (bsh_T b) in
  fk (fun e : mvp_key * list nested_binder => match mvp_container Σ e.1 with
    | Some cmd => mvp_container_capb_lx_l true Σ tg md (acb15 Σ kn tg md) (mvp_copy_dv8 Σ) lic9 lsc9 L b.(bsh_T) e.1 cmd b.(bsh_mt) e.2
    | None => true end) (idx b.(bsh_T)).
(* ctors lead *)
Definition ct9 (b : mvp_bshared) : list nat :=
  let T := bsh_T b in
  fk (fun k : mvp_key => match mvp_container Σ k with
    | Some cmd => let kc := mvp_bcaps T k in
       forallb (fun bc => forallb (fun c => mvp_born_leadb_n3x true lic9 lsc9 Σ tg md T k.1.1 cmd k kc (List.rev c.(cstr_args)) bc c) bc.(ind_ctors)) cmd.(ind_bodies)
    | None => true end) (idx (mvp_bkeys T)).
Definition ctx9 (b : mvp_bshared) : bool := mvp_born_ctorsb_n3x true lic9 lsc9 Σ tg md b.(bsh_sh).(msh_keys) b.(bsh_T).
(* the key check *)
Definition keyk9 (mtc : mutual_inductive_body) (b : mvp_bshared) (k : mvp_key) : list nat :=
  match mvp_container Σ k with
  | Some cmd => let caps := mvp_bcaps b.(bsh_T) k in let ue := kue Σ tg md b k cmd in
    (if mvp_icontainer_nu cmd then [] else [1]) ++ (if cmd.(ind_npars) =? #|k.2| then [] else [2]) ++
    (if mvp_order_gb lsc9 ue Σ tg k.1.1 k cmd then [] else [3]) ++ (if mvp_s2_key_okb Σ tg mvp_ssw k cmd then [] else [4]) ++
    (if mvp_beta_key_okb_wylx_g lic9 lsc9 ue Σ tg md (mvp_beta_alt_mt ue Σ tg md mtc caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd then [] else [5])
  | None => [] end.
Definition kys9 (b : mvp_bshared) : list (nat * list nat) :=
  filter (fun e => negb (is_nil e.2)) (map (fun e : nat * mvp_key => (e.1, keyk9 b.(bsh_sh).(msh_mt) b e.2)) (idx (mvp_bkeys b.(bsh_T)))).
Definition kys9b (b : mvp_bshared) : list (nat * list nat) :=
  filter (fun e => negb (is_nil e.2)) (map (fun e : nat * mvp_key => (e.1, keyk9 b.(bsh_mt) b e.2)) (idx (mvp_bkeys b.(bsh_T)))).
Definition keyshg (b : mvp_bshared) : bool := mvp_born_keyb_shg true Σ tg md lic9 lsc9 b.
Definition gul9 (md0 : mutual_inductive_body) (b : mvp_bshared) : bool :=
  mvp_born_okb_gul9 true Σ kn tg md (acb15 Σ kn tg md) (fun T => mvp_tab_levels_e Σ md0 md T) b.
(* a late term under the inferring check *)
Definition srel (U : term) (s : sort) : string :=
  match U with tSort s' => " upb(inf,exp)=" ^ b01 (mvp_upb s' s) ^ " upb(exp,inf)=" ^ b01 (mvp_upb s s') | _ => " notsort" end.
Definition ltm9 (Γ : context) (n : nat) (T : term) (s : sort) : string :=
  let T' := mvp_lower n T in
  "low" ^ string_of_nat n ^ " " ^ b01 (lift0 n T' == T)
  ^ " lsc0 " ^ b01 (mvp_lsc0 Σ Γ T' s) ^ " lsc9 " ^ b01 (lsc9 Γ T' s)
  ^ " infp " ^ (match infp9 Γ T' with
                | Some U => b01 (U == tSort s) ^ (if U == tSort s then "" else " INF=" ^ string_of_term U ^ " EXP=" ^ string_of_sort s ^ srel U s)
                | None => "0 WHY8=" ^ whyi Σ Γ T' end).
Definition deps (q : nat) (t : term) : list nat :=
  map (fun j => q - 1 - j) (filter (fun j => negb (noccur_between j 1 t)) (seq 0 q)).
(* instance diagnosis under the projection-aware check *)
Fixpoint ldi9 (Γ : context) (n : nat) (ts : list term) (Δ : context) : list string :=
  match ts, Δ with
  | [], [] => []
  | t :: ts, d :: Δ =>
    match d.(decl_body), infp9 Γ d.(decl_type) with
    | None, Some (tSort s) =>
      if mvp_check_cvpi (lookup_global Σ) mvp_poly_inst c9 Γ s t d.(decl_type) then ldi9 Γ (S n) ts (subst_telescope [t] 0 Δ)
      else ["pos " ^ string_of_nat n ^ " ARG=" ^ string_of_term t ^ " EXPECTED=" ^ string_of_term d.(decl_type) ^ " s=" ^ string_of_sort s
            ^ " INFERRED=" ^ sot (infp9 Γ t) ^ " WHY8=" ^ whyi Σ Γ t]
    | Some _, _ => ["pos " ^ string_of_nat n ^ " letin"]
    | None, o => ["pos " ^ string_of_nat n ^ " DOMAIN=" ^ string_of_term d.(decl_type) ^ " INFERS=" ^ sot o ^ " WHY8=" ^ whyi Σ Γ d.(decl_type)]
    end
  | _, _ => ["length mismatch"]
  end.
Definition ldinst9 (Γ : context) (q : nat) (ts : list term) (Δ : context) : list string :=
  if forallb (mvp_lower_okb q) ts then ldi9 Γ 0 (map (mvp_lower q) ts) Δ
  else ["lower_okb false q=" ^ string_of_nat q ^ " idx=" ^ String.concat " ; " (map string_of_term ts)].
Definition ldfield9 C (cmd : mutual_inductive_body) (Γ : context) (g q : nat) (t : term) : list string :=
  match mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q t with
  | mk_rec b idx => match nth_error cmd.(ind_bodies) b with Some cb => ldinst9 Γ (q - g) idx (mvp_index_tele g cb) | None => [] end
  | mk_pi _ _ _ _ b idx => match nth_error cmd.(ind_bodies) b with Some cb => ldinst9 Γ (S (q - g)) idx (mvp_index_tele g cb) | None => [] end
  | mk_fixed => []
  end.
Definition ldctor9g C (cmd : mutual_inductive_body) bc (c : constructor_body) (g : nat) : list string :=
  let A := List.rev c.(cstr_args) in let Γ := cmd.(ind_params) ,,, List.rev (firstn g A) in
  alf (fun q d => if mvp_lead_fieldb_g lic9 C cmd Γ g q d.(decl_type) then [] else
         map (fun s => "field " ^ string_of_nat q ^ ": " ^ s) (ldfield9 C cmd Γ g q d.(decl_type))) 0 A
  ++ map (fun s => "concl: " ^ s) (ldinst9 Γ (#|A| - g) c.(cstr_indices) (mvp_index_tele g bc)).
Definition ld9 (b : mvp_bshared) (e : nat) : list string :=
  match nth_error (mvp_bkeys b.(bsh_T)) e with
  | Some k => match mvp_container Σ k with
    | Some cmd => let C := k.1.1 in
       ("lead_xb(cvy8)=" ^ b01 (mvp_lead_xb Σ (mvp_lead_cvic c9 Σ) C cmd) ^ " lead_xb(lic9)=" ^ b01 (mvp_lead_xb Σ lic9 C cmd) ^ " container " ^ string_of_kername C) ::
       concat (map (fun bc => concat (map (fun c => let g := mvp_lead C (List.rev c.(cstr_args)) in
         if mvp_lead_ctorb_at_g lic9 C cmd g bc c then [] else
         map (fun s => c.(cstr_name) ^ " g=" ^ string_of_nat g ^ " nargs=" ^ string_of_nat #|c.(cstr_args)| ^ " " ^ s) (ldctor9g C cmd bc c g)) bc.(ind_ctors))) cmd.(ind_bodies))
    | None => ["no container"] end
  | None => ["no entry"] end.
(* ctors lead: the failing fields of [mvp_born_leadb_n3x] *)
Definition lf9 (b : mvp_bshared) (i : nat) : list string :=
  let T := bsh_T b in
  match nth_error (mvp_bkeys T) i with
  | Some k => match mvp_container Σ k with
    | Some cmd => let kc := mvp_bcaps T k in let C := k.1.1 in
      concat (map (fun bc => concat (map (fun c => let Tc := List.rev c.(cstr_args) in
        let bat := mvp_bixk_at_n2 true Σ tg md T C cmd k kc Tc in
        if mvp_born_leadb_n3x true lic9 lsc9 Σ tg md T C cmd k kc Tc bc c then [] else
        let gb := mvp_born_first_g bat 0 Tc in
        let g := mvp_slead tg mvp_ssw k 0 Tc in
        let g1 := Nat.min (mvp_slead tg true k 0 Tc) gb in
        let Λ := List.rev (firstn g1 Tc) in
        let p1 := posf (fun i d => (i <=? gb) || negb (mvp_born_betaf tg k i d)) 0 Tc in
        let p3 := posf (fun i d => (i <=? gb) || negb (no_ind_occ C d.(decl_type)) || mvp_born_betaf tg k i d ||
            isSome (bat i d.(decl_type)) || mvp_late_fieldb_g lsc9 cmd i d || mvp_late_field1b_g lsc9 cmd Λ g1 i d) 0 Tc in
        let lg := mvp_lead_ctorb_at_g lic9 C cmd gb bc c in
        (c.(cstr_name) ^ " nargs=" ^ string_of_nat #|Tc| ^ " gb=" ^ string_of_nat gb ^ " g=" ^ string_of_nat g ^ " g1=" ^ string_of_nat g1
          ^ " beta-after-gb=[" ^ nls p1 ^ "] index_free=" ^ b01 (mvp_cmd_index_freeb cmd)
          ^ " lead_at_gb(cvy8)=" ^ b01 (mvp_lead_ctorb_at_g (mvp_lead_cvic c9 Σ) C cmd gb bc c)
          ^ " lead_at_gb(lic9)=" ^ b01 lg
          ^ " late-failing=[" ^ nls p3 ^ "]") ::
        map (fun q => match nth_error Tc q with
          | Some d => "   field " ^ string_of_nat q ^ " deps=[" ^ nls (deps q d.(decl_type)) ^ "] dsort=" ^ string_of_sort d.(decl_sort)
              ^ " A:" ^ ltm9 cmd.(ind_params) q d.(decl_type) d.(decl_sort)
              ^ " B:" ^ ltm9 (cmd.(ind_params) ,,, Λ) (q - g1) d.(decl_type) d.(decl_sort)
              ^ " TYPE=" ^ string_of_term d.(decl_type)
          | None => "-" end) p3
        ++ (if lg || (g <=? gb) then [] else map (fun s => "   LEAD " ^ s) (ldctor9g C cmd bc c gb))
        ) bc.(ind_ctors))) cmd.(ind_bodies))
    | None => ["no container"] end
  | None => ["no key"] end.
(* the g-form order test *)
Fixpoint ordf9 (ue : option LevelSet.t) (k : mvp_key) (C : kername) (cmd : mutual_inductive_body) (A : context) (cn : string)
  (seen : bool) (q : nat) (T : context) : list string :=
  match T with
  | [] => []
  | d :: T' =>
    (if negb (no_ind_occ C d.(decl_type)) || negb seen || mvp_late_lt_g lsc9 ue Σ tg cmd k A q d then []
     else let g := mvp_slead tg true k 0 A in
       [cn ^ " late field " ^ string_of_nat q ^ " g=" ^ string_of_nat g ^ " old_lt=" ^ b01 (mvp_copy_late_lt ue Σ tg cmd k A q d)
         ^ " deps=[" ^ nls (deps q d.(decl_type)) ^ "] dsort=" ^ string_of_sort d.(decl_sort)
         ^ " A:" ^ ltm9 cmd.(ind_params) q d.(decl_type) d.(decl_sort)
         ^ " B:" ^ ltm9 (cmd.(ind_params) ,,, List.rev (firstn g A)) (q - g) d.(decl_type) d.(decl_sort)
         ^ " TYPE=" ^ string_of_term d.(decl_type)]) ++
    (match mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q d.(decl_type) with
     | mk_pi _ s1 s2 X bi _ =>
       let ok2 := match nth_error cmd.(ind_bodies) bi with Some cb => (cb.(ind_sort) == s2) && (Sort.sort_of_product s1 s2 == d.(decl_sort)) | None => false end in
       if mvp_copy_late_termb Σ cmd q X s1 && ok2 then [] else
       [cn ^ " pi field " ^ string_of_nat q ^ " deps=[" ^ nls (deps q X) ^ "] dom: " ^ ltm9 cmd.(ind_params) q X s1 ^ " sorts " ^ b01 ok2
         ^ " s1=" ^ string_of_sort s1 ^ " s2=" ^ string_of_sort s2
         ^ " dsort=" ^ string_of_sort d.(decl_sort) ^ " TYPE=" ^ string_of_term d.(decl_type)]
     | mk_rec _ _ => if seen then [] else [cn ^ " first recursive field " ^ string_of_nat q]
     | _ => [] end) ++
    ordf9 ue k C cmd A cn (seen || negb (no_ind_occ C d.(decl_type))) (S q) T'
  end.
Definition or9 (b : mvp_bshared) (i : nat) : list string :=
  match nth_error (mvp_bkeys b.(bsh_T)) i with
  | Some k => match mvp_container Σ k with
    | Some cmd => let ue := kue Σ tg md b k cmd in
        ("order_old=" ^ b01 (mvp_copy_orderb Σ k.1.1 cmd) ^ " order_g=" ^ b01 (mvp_order_gb lsc9 ue Σ tg k.1.1 k cmd) ^ " container " ^ string_of_kername k.1.1) ::
        concat (map (fun bc => concat (map (fun c => let A := List.rev c.(cstr_args) in
          (if (if mvp_copy_late_fieldsb Σ k.1.1 cmd false 0 A then true
               else mvp_late_fieldsb_g (mvp_late_lt_g lsc9 ue Σ tg cmd k A) k.1.1 false 0 A) then [] else [c.(cstr_name) ^ " late_fieldsb_g FAILS nargs=" ^ string_of_nat #|A|]) ++
          (if mvp_copy_pi_domsb Σ k.1.1 cmd 0 A then [] else [c.(cstr_name) ^ " pi_domsb FAILS"]) ++
          (if (if mvp_copy_late_fieldsb Σ k.1.1 cmd false 0 A then true
               else mvp_late_fieldsb_g (mvp_late_lt_g lsc9 ue Σ tg cmd k A) k.1.1 false 0 A) && mvp_copy_pi_domsb Σ k.1.1 cmd 0 A then []
           else ordf9 ue k k.1.1 cmd A c.(cstr_name) false 0 A)) bc.(ind_ctors))) cmd.(ind_bodies))
    | None => ["no container"] end
  | None => ["no key"] end.
(* the g-form beta key *)
Fixpoint bfl9 (mtc : mutual_inductive_body) (b : mvp_bshared) (k : mvp_key) (cmd : mutual_inductive_body) (ue : option LevelSet.t)
  (A : context) (lt : nat -> context_decl -> bool)
  (cn : string) (fd : option (list term)) (seen : bool) (q : nat) (T : context) : list string :=
  match T with
  | [] => []
  | dc :: T' =>
    let caps := mvp_bcaps b.(bsh_T) k in let m := #|caps| in let cd := mvp_cap_doms caps in
    let isb := mvp_is_betab tg k q dc in
    let fw := mvp_beta_fieldb_w ue Σ tg md (mvp_beta_alt_mt ue Σ tg md mtc caps k cmd) fd m cd k q dc in
    let lateok := negb (no_ind_occ k.1.1 dc.(decl_type)) || isb || negb seen || lt q dc in
    (if fw && lateok then [] else
      let X := mvp_beta_spec k q dc.(decl_type) in
      let s := subst_instance k.1.2 dc.(decl_sort) in
      let g := mvp_slead tg true k 0 A in
      (cn ^ " field " ^ string_of_nat q ^ " isbeta " ^ b01 isb ^ " fieldb_w " ^ b01 fw ^ " lateok " ^ b01 lateok ^ " seen " ^ b01 seen
        ^ " s=" ^ string_of_sort s ^ " X=" ^ string_of_term X) ::
      (if lateok then [] else ["      LATE g=" ^ string_of_nat g ^ " deps=[" ^ nls (deps q dc.(decl_type)) ^ "] A:" ^ ltm9 cmd.(ind_params) q dc.(decl_type) dc.(decl_sort)
          ^ " B:" ^ ltm9 (cmd.(ind_params) ,,, List.rev (firstn g A)) (q - g) dc.(decl_type) dc.(decl_sort)]) ++
      (if fw then [] else
       match mvp_beta tg X with
       | None => ["      nobeta"]
       | Some t' =>
         ("      src " ^ b01 (isSome (mvp_beta_src tg X)) ^ " single " ^ b01 (mvp_beta_single tg fd X)
           ^ " okb " ^ b01 (mvp_beta_okb (mvp_beta_aok fd) (mvp_beta_xokw ue Σ (mvp_beta_fdoms fd cd q) X) (mvp_beta_fdoms fd cd q) X)
           ^ " redb " ^ b01 (mvp_beta_redb ue Σ tg md (m + q) t' s) ^ " alt_r9 " ^ b01 (mvp_beta_alt_r9 ue Σ tg md caps k cmd q X s)
           ^ " copyb " ^ b01 (mvp_beta_copyb_mt ue Σ tg md mtc caps q X s) ^ " ccopyb " ^ b01 (mvp_beta_ccopyb_mt ue Σ tg md mtc caps q X s)
           ^ " lccopyb " ^ b01 (mvp_beta_lccopyb_mt ue Σ tg md mtc caps q X s) ^ " lcupb " ^ b01 (mvp_beta_lcupb_mt ue Σ tg md mtc caps q X s)
           ^ " REDUCT=" ^ string_of_term t') ::
         cw Σ tg md ue caps k.1.2 (combine k.2 (List.rev cmd.(ind_params))) (#|caps| + q) X s
       end)) ++
    bfl9 mtc b k cmd ue A lt cn (option_map (cons (mvp_beta_fdom tg k q dc)) fd) (seen || isb) (S q) T'
  end.
Definition bk9 (mtb : bool) (b : mvp_bshared) (i : nat) : list string :=
  match nth_error (mvp_bkeys b.(bsh_T)) i with
  | Some k => match mvp_container Σ k with
    | Some cmd => let ue := kue Σ tg md b k cmd in
      let mtc := if mtb then b.(bsh_mt) else b.(bsh_sh).(msh_mt) in
      let caps := mvp_bcaps b.(bsh_T) k in
      let alt := mvp_beta_alt_mt ue Σ tg md mtc caps k cmd in
      ("KEY " ^ kstr k ^ " mt=" ^ (if mtb then "bsh_mt" else "msh_mt") ^ " ue=" ^ (match ue with Some _ => "Some" | None => "None" end) ^ " ncaps=" ^ string_of_nat #|caps|
        ^ " wyl=" ^ b01 (mvp_beta_key_okb_wyl ue Σ tg md true alt (Some []) #|caps| (mvp_cap_doms caps) k cmd)
        ^ " wylr_g=" ^ b01 (mvp_beta_key_okb_wylr_g lic9 lsc9 ue Σ tg md alt (Some []) #|caps| (mvp_cap_doms caps) k cmd)
        ^ " fields_g=" ^ b01 (mvp_ctors_allb cmd (fun A => mvp_beta_fieldsb_wl ue Σ tg md (mvp_late_lt_g lsc9 ue Σ tg cmd k A) alt (Some []) #|caps| (mvp_cap_doms caps) k false 0 A))
        ^ " extb=" ^ b01 mvp_extb ^ " blead_g=" ^ b01 (mvp_blead_gb lic9 tg k cmd)
        ^ " idx_okb_y=" ^ b01 (mvp_beta_idx_okb_y Σ tg true (Some []) k cmd)
        ^ " index_free=" ^ b01 (mvp_cmd_index_freeb cmd)) ::
      concat (map (fun bc => concat (map (fun c => let A := List.rev c.(cstr_args) in
        bfl9 mtc b k cmd ue A (mvp_late_lt_g lsc9 ue Σ tg cmd k A) c.(cstr_name) (Some []) false 0 A
        ++ (let g := mvp_blead tg k 0 A in if mvp_lead_ctorb_at_g lic9 k.1.1 cmd g bc c then [] else
            (c.(cstr_name) ^ " BLEAD g=" ^ string_of_nat g ^ " nargs=" ^ string_of_nat #|A| ^ " fails") :: map (fun s => "      " ^ s) (ldctor9g k.1.1 cmd bc c g))
        ) bc.(ind_ctors))) cmd.(ind_bodies))
    | None => ["no container"] end
  | None => ["no key"] end.
(* T5: the index instance of the failing born fields *)
Definition ix9 (md0 : mutual_inductive_body) (b : mvp_bshared) (i : nat) : list string :=
  let T := bsh_T b in let Le := mvp_tab_levels_e Σ md0 md T in
  let lk := lookup_global Σ in let oki := mvp_poly_inst in
  let ik := b.(bsh_sh).(msh_ik) in let keys := b.(bsh_sh).(msh_keys) in let no := #|b.(bsh_sh).(msh_origs)| in
  match nth_error (mvp_bkeys T) i with
  | Some k => match mvp_container Σ k with
    | Some cmd => let kc := mvp_bcaps T k in let C := k.1.1 in
      ("KEY " ^ kstr k) ::
      concat (map (fun bc => concat (map (fun c => let Tc := List.rev c.(cstr_args) in
        alf (fun q d => let r := mvp_bixk_at_n2 true Σ tg md T C cmd k kc Tc q d.(decl_type) in
           match r with
           | Some (_, ind', k', idx) =>
             if mvp_born_ixcv_at_n3a true Σ tg md ik keys b.(bsh_mt) no lk oki c9 (Some Le) T C cmd k kc Tc q r then [] else
             match mvp_bcontainer Σ ind' with
             | Some (_, bc') =>
               let Γ := mvp_bixk_fctx_n3 true Σ tg md ik keys b.(bsh_mt) no T C cmd k kc Tc q in
               let Δ := mvp_bixk_ixtele T k' bc' in
               (c.(cstr_name) ^ " field " ^ string_of_nat q ^ " inst(cvi)=" ^ b01 (mvp_inst_check_cvi lk oki c9 Γ idx Δ)
                 ^ " inst(cvpi)=" ^ b01 (mvp_inst_check_cvpi lk oki c9 Γ idx Δ)
                 ^ " ufree_idx=" ^ b01 (forallb (mvp_ufreeb_all (Some Le)) idx)
                 ^ " ufree_tele=" ^ b01 (forallb (fun d => mvp_ufreeb_all (Some Le) d.(decl_type)) Δ)
                 ^ " nidx=" ^ string_of_nat #|idx| ^ " ntele=" ^ string_of_nat #|Δ| ^ " ncaps'=" ^ string_of_nat #|mvp_bcaps T k'|
                 ^ " BORNKEY " ^ kstr k') ::
               map (fun s => "    " ^ s) (ldi9 Γ 0 idx Δ)
               ++ ["    TELE " ^ String.concat " ; " (map (fun d => string_of_term d.(decl_type) ^ " : " ^ string_of_sort d.(decl_sort)) Δ);
                   "    IDX " ^ String.concat " ; " (map string_of_term idx);
                   "    CTX " ^ String.concat " ; " (map (fun d => string_of_term d.(decl_type)) (firstn 8 Γ))]
             | None => [c.(cstr_name) ^ " field " ^ string_of_nat q ^ " no born container"] end
           | None => [] end) 0 Tc) bc.(ind_ctors))) cmd.(ind_bodies))
    | None => ["no container"] end
  | None => ["no key"] end.
(* T3: the sorts of the old copies in the compiled block (mvp_copies) and in the born table (bsh_cps) *)
Definition vs9 (b : mvp_bshared) : list string :=
  let keys := b.(bsh_sh).(msh_keys) in
  map (fun e : nat * (nested_body_view * nested_body_view) =>
    let a := e.2.1 in let c := e.2.2 in
    "copy " ^ string_of_nat e.1 ^ " " ^ a.(nbv_name) ^ " / " ^ c.(nbv_name)
    ^ " sort(mvp_copies)=" ^ string_of_sort a.(nbv_sort) ^ " sort(bsh_cps)=" ^ string_of_sort c.(nbv_sort)
    ^ " eq " ^ b01 (eqb a.(nbv_sort) c.(nbv_sort)) ^ " upb(old,born)=" ^ b01 (mvp_upb a.(nbv_sort) c.(nbv_sort)) ^ " upb(born,old)=" ^ b01 (mvp_upb c.(nbv_sort) a.(nbv_sort))
    ^ " capsorts=[" ^ String.concat "," (map (fun nb => string_of_sort nb.(nb_sort)) a.(nbv_captures)) ^ "]"
    ^ " idxsorts=[" ^ String.concat "," (map (fun nb => string_of_sort nb.(nb_sort)) a.(nbv_indices)) ^ "]"
    ^ " lift_caps(old)=" ^ string_of_sort (mvp_sort_lift a.(nbv_captures) a.(nbv_sort))
    ^ " lift_caps(born)=" ^ string_of_sort (mvp_sort_lift c.(nbv_captures) c.(nbv_sort))
    ^ match nth_error keys e.1 with
      | Some k => " KEY " ^ kstr k ^ match mvp_container Σ k with
          | Some cmd => " okb_u=" ^ b01 (mvp_cap_sorts_okb_u a.(nbv_captures) k.1.2 cmd) ^ " okb=" ^ b01 (mvp_cap_sorts_okb a.(nbv_captures) k.1.2 cmd)
             ^ " bodysorts=" ^ String.concat "," (map (fun bc => string_of_sort bc.(ind_sort)) cmd.(ind_bodies))
             ^ " bodysorts@k=" ^ String.concat "," (map (fun bc => string_of_sort bc.(ind_sort)@[k.1.2]) cmd.(ind_bodies))
             ^ " template=" ^ b01 (match cmd.(ind_universes) with Monomorphic_ctx => true | _ => false end)
          | None => " nocontainer" end
      | None => " nokey" end)
    (idx (combine (mvp_copies Σ kn tg md) b.(bsh_cps))).
End D19.
Definition cffl9u (P : PT) (u : sort -> sort -> bool) :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @cffl9 (orcu u) ft ft2 d' kn tg md2 md' b.
Definition capfl9u (P : PT) (u : sort -> sort -> bool) : list nat :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @capfl9 (orcu u) ft ft2 d' kn tg md2 md' b.
Definition ct9u (P : PT) (u : sort -> sort -> bool) : list nat :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @ct9 (orcu u) ft ft2 d' tg md2 b.
Definition ctx9u (P : PT) (u : sort -> sort -> bool) : bool :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @ctx9 (orcu u) ft ft2 d' tg md2 b.
Definition kys9u (P : PT) (u : sort -> sort -> bool) : list (nat * list nat) :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @kys9 (orcu u) ft ft2 d' tg md2 b.
Definition kys9bu (P : PT) (u : sort -> sort -> bool) : list (nat * list nat) :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @kys9b (orcu u) ft ft2 d' tg md2 b.
Definition keyshgu (P : PT) (u : sort -> sort -> bool) : bool :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @keyshg (orcu u) ft ft2 d' tg md2 b.
Definition gul9u (P : PT) (u : sort -> sort -> bool) : bool :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @gul9 (orcu u) ft ft2 d' kn tg md2 md' b.
Definition ld9u (P : PT) (i : nat) (u : sort -> sort -> bool) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @ld9 (orcu u) d' b i.
Definition lf9u (P : PT) (i : nat) (u : sort -> sort -> bool) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @lf9 (orcu u) ft ft2 d' tg md2 b i.
Definition or9u (P : PT) (i : nat) (u : sort -> sort -> bool) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @or9 (orcu u) ft ft2 d' tg md2 b i.
Definition bk9u (P : PT) (i : nat) (u : sort -> sort -> bool) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @bk9 (orcu u) ft ft2 d' tg md2 false b i.
Definition bkbu (P : PT) (i : nat) (u : sort -> sort -> bool) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @bk9 (orcu u) ft ft2 d' tg md2 true b i.
Definition ix9u (P : PT) (i : nat) (u : sort -> sort -> bool) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @ix9 (orcu u) ft ft2 d' tg md2 md' b i.
Definition vs9u (P : PT) (u : sort -> sort -> bool) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @vs9 (orcu u) ft d' kn tg md2 b.
