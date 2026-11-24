(* run 118: acceptance at the certified oracles (lead oracle d2-or-d8, key check reading the table),
   and string diagnostics for D117-4a/4b, the late fields and the copy order. *)
From MetaRocq.SetModel Require Import NestedMvpInfer NestedMvpLateG NestedMvpBornLx NestedMvpBornKeyS.
Section D15.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Context (Σ : global_declarations) (kn tg : kername) (md : mutual_inductive_body).
Definition lcv8 := mvp_cv_or (mvp_copy_cvy Σ) (mvp_copy_dv8 Σ).
Definition inf8 Γ t := mvp_infer_cv (lookup_global Σ) mvp_poly_inst lcv8 Γ t.
Definition cmp8 Γ s T B := mvp_cmp_cv lcv8 Γ s T B.
(* the first failing node of the inference *)
Fixpoint whyi (Γ : context) (t : term) {struct t} : string :=
  let args (l : list term) (Δ : context) :=
    (fix go (l : list term) (Δ : context) (n : nat) {struct l} : string :=
      match l, Δ with
      | [], [] => "ARGSOK"
      | a :: l', d :: Δ' =>
        match d.(decl_body), inf8 Γ a with
        | None, Some T => if cmp8 Γ d.(decl_sort) T d.(decl_type) then go l' (subst_telescope [a] 0 Δ') (S n)
            else "ARG" ^ string_of_nat n ^ "[T=" ^ string_of_term T ^ " EXP=" ^ string_of_term d.(decl_type) ^ " s=" ^ string_of_sort d.(decl_sort) ^ " a=" ^ string_of_term a ^ "]"
        | None, None => "arg" ^ string_of_nat n ^ ">" ^ whyi Γ a
        | Some _, _ => "LETIN" end
      | _, _ => "ARGSLEN" end) l Δ 0 in
  match t with
  | tApp na sA sB A B f a =>
    match inf8 Γ A, inf8 (Γ ,, vass na sA A) B, inf8 Γ f, inf8 Γ a with
    | None, _, _, _ => "appA>" ^ whyi Γ A
    | _, None, _, _ => "appB>" ^ whyi (Γ ,, vass na sA A) B
    | _, _, None, _ => "appF>" ^ whyi Γ f
    | _, _, _, None => "appa>" ^ whyi Γ a
    | Some TA, Some TB, Some Tf, Some Ta =>
      "APP[rel " ^ b01 (relevance_of_sort sA == binder_relevance na) ^ " TA " ^ b01 (TA == tSort sA) ^ " TB " ^ b01 (TB == tSort sB)
      ^ " cmpF " ^ b01 (cmp8 Γ (Sort.sort_of_product sA sB) Tf (tProd na sA sB A B)) ^ " cmpA " ^ b01 (cmp8 Γ sA Ta A)
      ^ " TA=" ^ string_of_term TA ^ " sA=" ^ string_of_sort sA ^ " TB=" ^ string_of_term TB ^ " sB=" ^ string_of_sort sB
      ^ " Tf=" ^ string_of_term Tf ^ " PROD=" ^ string_of_term (tProd na sA sB A B) ^ " Ta=" ^ string_of_term Ta ^ " A=" ^ string_of_term A ^ "]"
    end
  | tInd ind u l =>
    match lookup_global Σ ind.(inductive_mind) with
    | Some (InductiveDecl mdecl) =>
      match nth_error mdecl.(ind_bodies) ind.(inductive_ind) with
      | Some idecl => if mvp_poly_inst mdecl.(ind_universes) u then "IND " ^ string_of_kername ind.(inductive_mind) ^ " " ^ args l (List.rev (ind_telescope mdecl idecl u))
                      else "IND-oki " ^ string_of_kername ind.(inductive_mind)
      | None => "IND-nobody" end
    | _ => "IND-nolk " ^ string_of_kername ind.(inductive_mind) end
  | tConstruct ind c u l =>
    match lookup_global Σ ind.(inductive_mind) with
    | Some (InductiveDecl mdecl) =>
      match nth_error mdecl.(ind_bodies) ind.(inductive_ind) with
      | Some idecl => match nth_error idecl.(ind_ctors) c with
        | Some cdecl => if mvp_poly_inst mdecl.(ind_universes) u then "CSTR " ^ cdecl.(cstr_name) ^ " " ^ args l (List.rev (cstr_telescope ind mdecl cdecl u))
                      else "CSTR-oki " ^ cdecl.(cstr_name)
        | None => "CSTR-noctor" end
      | None => "CSTR-nobody" end
    | _ => "CSTR-nolk " ^ string_of_kername ind.(inductive_mind) end
  | tProd na s1 s2 A B =>
    match inf8 Γ A, inf8 (Γ ,, vass na s1 A) B with
    | None, _ => "prodA>" ^ whyi Γ A
    | _, None => "prodB>" ^ whyi (Γ ,, vass na s1 A) B
    | Some TA, Some TB => "PROD[rel " ^ b01 (relevance_of_sort s1 == binder_relevance na) ^ " TA=" ^ string_of_term TA ^ " s1=" ^ string_of_sort s1
        ^ " TB=" ^ string_of_term TB ^ " s2=" ^ string_of_sort s2 ^ "]" end
  | tUp s s' A =>
    match inf8 Γ A with
    | None => "up>" ^ whyi Γ A
    | Some TA => "UP[TA " ^ b01 (TA == tSort s) ^ " upb " ^ b01 (mvp_upb s s') ^ " TA=" ^ string_of_term TA ^ " s=" ^ string_of_sort s ^ " s'=" ^ string_of_sort s' ^ "]" end
  | tLambda _ _ _ _ _ _ => "LAMBDA extb=" ^ b01 mvp_extb
  | tConst c u => "CONST " ^ string_of_kername c
  | _ => "LEAF " ^ string_of_term t
  end.
Fixpoint ldi8 (Γ : context) (n : nat) (ts : list term) (Δ : context) : list string :=
  match ts, Δ with
  | [], [] => []
  | t :: ts, d :: Δ =>
    match d.(decl_body), mvp_infer_cv (lookup_global Σ) mvp_poly_inst lcv8 Γ d.(decl_type) with
    | None, Some (tSort s) =>
      if mvp_check_cvi (lookup_global Σ) mvp_poly_inst lcv8 Γ s t d.(decl_type) then ldi8 Γ (S n) ts (subst_telescope [t] 0 Δ)
      else ["pos " ^ string_of_nat n ^ " ARG=" ^ string_of_term t ^ " EXPECTED=" ^ string_of_term d.(decl_type)
            ^ " INFERRED=" ^ sot (mvp_infer_cv (lookup_global Σ) mvp_poly_inst lcv8 Γ t) ^ " WHY=" ^ whyi Γ t]
    | Some _, _ => ["pos " ^ string_of_nat n ^ " letin"]
    | None, o => ["pos " ^ string_of_nat n ^ " DOMAIN=" ^ string_of_term d.(decl_type) ^ " INFERS=" ^ sot o ^ " WHY=" ^ whyi Γ d.(decl_type)]
    end
  | _, _ => ["length mismatch"]
  end.
Definition ldinst8 (Γ : context) (q : nat) (ts : list term) (Δ : context) : list string :=
  if forallb (mvp_lower_okb q) ts then ldi8 Γ 0 (map (mvp_lower q) ts) Δ
  else ["lower_okb false q=" ^ string_of_nat q ^ " idx=" ^ String.concat " ; " (map string_of_term ts)].
Definition ldfield8 C (cmd : mutual_inductive_body) (Γ : context) (g q : nat) (t : term) : list string :=
  match mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q t with
  | mk_rec b idx => match nth_error cmd.(ind_bodies) b with Some cb => ldinst8 Γ (q - g) idx (mvp_index_tele g cb) | None => [] end
  | mk_pi _ _ _ _ b idx => match nth_error cmd.(ind_bodies) b with Some cb => ldinst8 Γ (S (q - g)) idx (mvp_index_tele g cb) | None => [] end
  | mk_fixed => []
  end.
Definition ldctor8 C (cmd : mutual_inductive_body) bc (c : constructor_body) : list string :=
  let A := List.rev c.(cstr_args) in let g := mvp_lead C A in
  alf (fun q d => map (fun s => "field " ^ string_of_nat q ^ ": " ^ s) (ldfield8 C cmd (mvp_lead_ctx C cmd c) g q d.(decl_type))) 0 A
  ++ map (fun s => "concl: " ^ s) (ldinst8 (mvp_lead_ctx C cmd c) (#|A| - g) c.(cstr_indices) (mvp_index_tele g bc)).
Definition lde8 (b : mvp_bshared) (e : nat) : list string :=
  match nth_error (mvp_bkeys b.(bsh_T)) e with
  | Some k => match mvp_container Σ k with
    | Some cmd => let C := k.1.1 in
       ("lead_yb=" ^ b01 (mvp_lead_yb mvp_yx Σ C cmd) ^ " cv=" ^ b01 (mvp_copy_lead_cvb (mvp_copy_cv Σ) Σ C cmd) ^ " cvy8=" ^ b01 (mvp_copy_lead_cvb lcv8 Σ C cmd) ^ " container " ^ string_of_kername C) ::
       concat (map (fun bc => concat (map (fun c => map (fun s => c.(cstr_name) ^ " g=" ^ string_of_nat (mvp_lead C (List.rev c.(cstr_args))) ^ " nargs=" ^ string_of_nat #|c.(cstr_args)| ^ " " ^ s) (ldctor8 C cmd bc c)) bc.(ind_ctors))) cmd.(ind_bodies))
    | None => ["no container"] end
  | None => ["no entry"] end.
(* the cap with the lead oracle d2-or-d8 and the index oracle d8 *)
Definition cfl (ue : option LevelSet.t) T k cmd mt caps : nat :=
  if negb (closedu_instance 0 k.1.2) then 1 else
  if negb (mvp_args_capb_n15 ue Σ kn tg md mt caps k cmd) then 2 else
  if negb (mvp_rec_ctors_okb_n3 true Σ tg md T k caps cmd) then 3 else
  if negb (mvp_ctors_allb cmd (mvp_rec_sorts_okb k.1.1 cmd 0)) then 4 else
  if negb (mvp_lead_xb Σ (mvp_lead_cvic lcv8 Σ) k.1.1 cmd) then 5 else
  if negb (mvp_copy_indices_xb Σ (mvp_copy_dv8 Σ) ue k cmd) then 6 else
  if mvp_container_capb_atl_lx true Σ tg md (acb15 Σ kn tg md) (mvp_copy_dv8 Σ) (mvp_lead_cvic lcv8 Σ) (mvp_lsc0 Σ) T ue k cmd mt caps then 0 else 7.
Definition cffl (md0 : mutual_inductive_body) (b : mvp_bshared) : list (nat * (nat * nat)) :=
  let T := bsh_T b in let Le := mvp_tab_levels_e Σ md0 md T in
  flat_map (fun e : nat * (mvp_key * list nested_binder) => match mvp_container Σ e.2.1 with
    | Some cmd => let a := cfl None T e.2.1 cmd b.(bsh_mt) e.2.2 in let c := cfl (Some Le) T e.2.1 cmd b.(bsh_mt) e.2.2 in
        if (a =? 0) || (c =? 0) then [] else [(e.1, (a, c))]
    | None => [] end) (idx T).
Definition capfl (md0 : mutual_inductive_body) (b : mvp_bshared) : list nat :=
  let L := mvp_tab_levels_e Σ md0 md (bsh_T b) in
  fk (fun e : mvp_key * list nested_binder => match mvp_container Σ e.1 with
    | Some cmd => mvp_container_capb_lx_l true Σ tg md (acb15 Σ kn tg md) (mvp_copy_dv8 Σ) (mvp_lead_cvic lcv8 Σ) (mvp_lsc0 Σ) L b.(bsh_T) e.1 cmd b.(bsh_mt) e.2
    | None => true end) (idx b.(bsh_T)).
(* keyb reading the compiled block from the table: failing sub-checks per key *)
Definition kue (b : mvp_bshared) k cmd : option LevelSet.t :=
  let caps := mvp_bcaps b.(bsh_T) k in
  if mvp_container_capb_atl_n3 true Σ tg md b.(bsh_T) None k cmd b.(bsh_mt) caps then None else Some (mvp_levels md cmd).
Definition keyk8 (b : mvp_bshared) (k : mvp_key) : list nat :=
  match mvp_container Σ k with
  | Some cmd => let caps := mvp_bcaps b.(bsh_T) k in let ue := kue b k cmd in
    (if mvp_icontainer_nu cmd then [] else [1]) ++ (if cmd.(ind_npars) =? #|k.2| then [] else [2]) ++
    (if mvp_copy_orderb Σ k.1.1 cmd then [] else [3]) ++ (if mvp_s2_key_okb Σ tg mvp_ssw k cmd then [] else [4]) ++
    (if mvp_beta_key_okb_wyl ue Σ tg md true (mvp_beta_alt_mt ue Σ tg md b.(bsh_sh).(msh_mt) caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd then [] else [5])
  | None => [] end.
Definition kys8 (b : mvp_bshared) : list (nat * list nat) :=
  filter (fun e => negb (is_nil e.2)) (map (fun e : nat * mvp_key => (e.1, keyk8 b e.2)) (idx (mvp_bkeys b.(bsh_T)))).
Definition keysh (b : mvp_bshared) : bool := mvp_born_keyb_sh true Σ tg md b.
Definition gul8s (md0 : mutual_inductive_body) (b : mvp_bshared) : bool :=
  mvp_born_okb_gul8s true Σ kn tg md (acb15 Σ kn tg md) (fun T => mvp_tab_levels_e Σ md0 md T) b.
(* per-key allb with cv := d2-or-d8 (as in the acceptance instance) *)
Definition kstr (k : mvp_key) : string := string_of_term (tInd (mkInd k.1.1 0) k.1.2 k.2).
Definition capstr (s : sort) (caps : list nested_binder) : string :=
  String.concat " ; " (map (fun nb => "(" ^ string_of_term nb.(nb_type) ^ " : " ^ string_of_sort nb.(nb_sort)
     ^ " prop " ^ b01 (Sort.is_propositional nb.(nb_sort)) ^ " t0 " ^ b01 (nb.(nb_sort) == Sort.type0) ^ " eq " ^ b01 (nb.(nb_sort) == s)
     ^ " upb " ^ b01 (mvp_upb nb.(nb_sort) s) ^ ")") caps).
Definition ask (md0 : mutual_inductive_body) (b : mvp_bshared) (i : nat) : list string :=
  let T := bsh_T b in let Le := mvp_tab_levels_e Σ md0 md T in
  let lk := lookup_global Σ in let cv := lcv8 in let oki := mvp_poly_inst in
  let ik := b.(bsh_sh).(msh_ik) in let keys := b.(bsh_sh).(msh_keys) in let no := #|b.(bsh_sh).(msh_origs)| in
  match nth_error (mvp_bkeys T) i with
  | Some k => match mvp_container Σ k with
    | Some cmd => let kc := mvp_bcaps T k in let C := k.1.1 in
      ("KEY " ^ kstr k) ::
      ("KEYCAPS okb_u=" ^ b01 (mvp_cap_sorts_okb_u kc k.1.2 cmd) ^ " bodysorts=" ^ String.concat "," (map (fun bc => string_of_sort bc.(ind_sort)@[k.1.2]) cmd.(ind_bodies))
         ^ " copysorts=" ^ String.concat "," (map (fun bc => string_of_sort (mvp_cap_sort_u kc k.1.2 cmd bc.(ind_sort)@[k.1.2])) cmd.(ind_bodies))
         ^ " caps=" ^ capstr (match cmd.(ind_bodies) with bc :: _ => bc.(ind_sort)@[k.1.2] | [] => Sort.type0 end) kc) ::
      concat (map (fun bc => concat (map (fun c => let Tc := List.rev c.(cstr_args) in
        alf (fun q d => let r := mvp_bixk_at_n2 true Σ tg md T C cmd k kc Tc q d.(decl_type) in
           match r with
           | Some (_, ind', k', idx) =>
             let b1 := mvp_born_ixcv_at_n3a true Σ tg md ik keys b.(bsh_mt) no lk oki cv (Some Le) T C cmd k kc Tc q r in
             let b2 := mvp_born_sortb_n3u true Σ tg T C cmd k kc q d r in
             let b3 := mvp_born_capb_n3 true Σ tg md T C cmd k kc Tc q idx in
             if b1 && b2 && b3 then [] else
             let fs := mvp_born_fsort true Σ tg C cmd k kc q d in
             [c.(cstr_name) ^ " field " ^ string_of_nat q ^ " ixcv=" ^ b01 b1 ^ " sortb=" ^ b01 b2 ^ " capb=" ^ b01 b3
              ^ " fsort=" ^ string_of_sort fs
              ^ " csort=" ^ (match mvp_born_csort Σ T r with Some s => string_of_sort s ^ " upb(c,f)=" ^ b01 (mvp_upb s fs) ^ " upb(f,c)=" ^ b01 (mvp_upb fs s) | None => "-" end)
              ^ " dsort=" ^ string_of_sort d.(decl_sort) ^ " dsort@k=" ^ string_of_sort d.(decl_sort)@[k.1.2]
              ^ " TYPE=" ^ string_of_term d.(decl_type)
              ^ " SPEC=" ^ string_of_term (subst (List.rev k.2) q (subst_instance k.1.2 d.(decl_type)));
              "   BORNKEY " ^ kstr k' ^ " IDX=" ^ String.concat " ; " (map string_of_term idx);
              "   BORNCAPS " ^ match mvp_bcontainer Σ ind' with
                | Some (c', b') => let kc' := mvp_bcaps T k' in
                   "okb_u=" ^ b01 (mvp_cap_sorts_okb_u kc' k'.1.2 c') ^ " bodysort=" ^ string_of_sort b'.(ind_sort)@[k'.1.2]
                   ^ " lift=" ^ string_of_sort (mvp_sort_lift kc' b'.(ind_sort)@[k'.1.2]) ^ " caps=" ^ capstr b'.(ind_sort)@[k'.1.2] kc'
                | None => "-" end]
           | None => [] end) 0 Tc) bc.(ind_ctors))) cmd.(ind_bodies))
    | None => ["no container"] end
  | None => ["no key"] end.
(* a late term: lowering by [n], old strict check, inference up to conversion in [Γ] *)
Definition ltm (Γ : context) (n : nat) (T : term) (s : sort) : string :=
  let T' := mvp_lower n T in
  "low" ^ string_of_nat n ^ " " ^ b01 (lift0 n T' == T)
  ^ " old " ^ b01 (mvp_check (lookup_global Σ) mvp_mono_inst Γ T' (tSort s))
  ^ " oldpoly " ^ b01 (mvp_check (lookup_global Σ) mvp_poly_inst Γ T' (tSort s))
  ^ " cvi " ^ (match inf8 Γ T' with Some U => b01 (U == tSort s) ^ (if U == tSort s then "" else " INF=" ^ string_of_term U ^ " EXP=" ^ string_of_sort s)
               | None => "0 WHY=" ^ whyi Γ T' end).
(* ctors lead: the failing late fields of [mvp_born_leadb_n3] *)
Definition lfs (b : mvp_bshared) (i : nat) : list string :=
  let T := bsh_T b in
  match nth_error (mvp_bkeys T) i with
  | Some k => match mvp_container Σ k with
    | Some cmd => let kc := mvp_bcaps T k in let C := k.1.1 in
      concat (map (fun bc => concat (map (fun c => let Tc := List.rev c.(cstr_args) in
        let bat := mvp_bixk_at_n2 true Σ tg md T C cmd k kc Tc in
        if mvp_born_leadb_n3 true Σ tg md T C cmd k kc Tc bc c then [] else
        let gb := mvp_born_first_g bat 0 Tc in
        let g := mvp_slead tg mvp_ssw k 0 Tc in
        let g1 := Nat.min (mvp_slead tg true k 0 Tc) gb in
        let Λ := List.rev (firstn g1 Tc) in
        let p1 := posf (fun i d => (i <=? gb) || negb (mvp_born_betaf tg k i d)) 0 Tc in
        let p3 := posf (fun i d => (i <=? gb) || negb (no_ind_occ C d.(decl_type)) || mvp_born_betaf tg k i d ||
            isSome (bat i d.(decl_type)) || mvp_copy_late_fieldb Σ cmd i d || mvp_copy_late_field1b Σ cmd Λ g1 i d) 0 Tc in
        (c.(cstr_name) ^ " nargs=" ^ string_of_nat #|Tc| ^ " gb=" ^ string_of_nat gb ^ " g=" ^ string_of_nat g ^ " g1=" ^ string_of_nat g1
          ^ " beta-after-gb=[" ^ nls p1 ^ "] index_free=" ^ b01 (mvp_cmd_index_freeb cmd)
          ^ " lead_at_gb(d2)=" ^ b01 (mvp_lead_ctorb_at_g (mvp_lead_cvic (mvp_copy_cvy Σ) Σ) C cmd gb bc c)
          ^ " lead_at_gb(d8)=" ^ b01 (mvp_lead_ctorb_at_g (mvp_lead_cvic lcv8 Σ) C cmd gb bc c)
          ^ " late-failing=[" ^ nls p3 ^ "]") ::
        map (fun q => match nth_error Tc q with
          | Some d => "   field " ^ string_of_nat q ^ " A:" ^ ltm cmd.(ind_params) q d.(decl_type) d.(decl_sort)
              ^ " B:" ^ ltm (cmd.(ind_params) ,,, Λ) (q - g1) d.(decl_type) d.(decl_sort)
              ^ " C(gb):" ^ ltm (cmd.(ind_params) ,,, List.rev (firstn gb Tc)) (q - gb) d.(decl_type) d.(decl_sort)
              ^ " TYPE=" ^ string_of_term d.(decl_type)
          | None => "-" end) p3
        ) bc.(ind_ctors))) cmd.(ind_bodies))
    | None => ["no container"] end
  | None => ["no key"] end.
(* copy order: failing fields of [mvp_copy_late_fieldsb] and of [mvp_copy_pi_domsb] *)
Fixpoint ordf (C : kername) (cmd : mutual_inductive_body) (cn : string) (seen : bool) (q : nat) (T : context) : list string :=
  match T with
  | [] => []
  | d :: T' =>
    (if negb (no_ind_occ C d.(decl_type)) || negb seen || mvp_copy_late_fieldb Σ cmd q d then []
     else [cn ^ " late field " ^ string_of_nat q ^ " " ^ ltm cmd.(ind_params) q d.(decl_type) d.(decl_sort) ^ " TYPE=" ^ string_of_term d.(decl_type)]) ++
    (match mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q d.(decl_type) with
     | mk_pi _ s1 s2 X bi _ =>
       let ok2 := match nth_error cmd.(ind_bodies) bi with Some cb => (cb.(ind_sort) == s2) && (Sort.sort_of_product s1 s2 == d.(decl_sort)) | None => false end in
       if mvp_copy_late_termb Σ cmd q X s1 && ok2 then [] else
       [cn ^ " pi field " ^ string_of_nat q ^ " dom: " ^ ltm cmd.(ind_params) q X s1 ^ " sorts " ^ b01 ok2 ^ " s1=" ^ string_of_sort s1 ^ " s2=" ^ string_of_sort s2
         ^ " dsort=" ^ string_of_sort d.(decl_sort) ^ " TYPE=" ^ string_of_term d.(decl_type)]
     | _ => [] end) ++
    ordf C cmd cn (seen || negb (no_ind_occ C d.(decl_type))) (S q) T'
  end.
Definition ord (b : mvp_bshared) (i : nat) : list string :=
  match nth_error (mvp_bkeys b.(bsh_T)) i with
  | Some k => match mvp_container Σ k with
    | Some cmd => ("order=" ^ b01 (mvp_copy_orderb Σ k.1.1 cmd) ^ " container " ^ string_of_kername k.1.1) ::
        concat (map (fun bc => concat (map (fun c => ordf k.1.1 cmd c.(cstr_name) false 0 (List.rev c.(cstr_args))) bc.(ind_ctors))) cmd.(ind_bodies))
    | None => ["no container"] end
  | None => ["no key"] end.
(* beta arm: the single-binder and telescope lambda-key tests, conjunct by conjunct *)
Definition clam1 (ue : option LevelSet.t) (caps : list nested_binder) (a pT : term) : string :=
  match a, pT with
  | tLambda na sA sS A (tSort b) (tInd ind u pars), tProd na' sA' sS' A' (tSort b') =>
    "clam1[" ^ b01 (sA' == sA) ^ b01 (sS' == sS) ^ b01 (A' == A) ^ b01 (b' == b) ^ b01 (na'.(binder_relevance) == na.(binder_relevance))
    ^ b01 (closedu 0 A) ^ b01 (mvp_ufreeb ue A) ^ b01 (closedn 0 A) ^ b01 (mvp_check (lookup_global Σ) mvp_mono_inst [] A (tSort sA))
    ^ b01 (relevance_of_sort sA == na.(binder_relevance)) ^ b01 (sS == Sort.super b) ^ b01 (ind.(inductive_mind) == tg) ^ b01 (u == mvp_instance md)
    ^ match nth_error md.(ind_bodies) ind.(inductive_ind) with
      | Some bd => let idx := skipn #|md.(ind_params)| pars in
         "|" ^ b01 (bd.(ind_sort) == b) ^ b01 (pars == mvp_params_at #|md.(ind_params)| (S #|caps|) ++ idx)
         ^ b01 (forallb (fun t => closedu 0 t && mvp_ufreeb ue t) idx)
         ^ b01 (mvp_inst_check (lookup_global Σ) mvp_mono_inst (md.(ind_params) ,,, nested_binders_context caps ,, vass na sA A) idx
                  (List.rev (lift_context (S #|caps|) 0 bd.(ind_indices))))
         ^ " bdsort=" ^ string_of_sort bd.(ind_sort) ^ " b=" ^ string_of_sort b ^ " sS=" ^ string_of_sort sS ^ " sA=" ^ string_of_sort sA ^ " sA'=" ^ string_of_sort sA'
         ^ " infA=" ^ sot (mvp_infer (lookup_global Σ) mvp_mono_inst [] A)
      | None => "|nobody" end ^ "]"
  | _, _ => "clam1[shape]"
  end.
Fixpoint clamn (ue : option LevelSet.t) (caps : list nested_binder) (Δ : context) (a T : term) {struct a} : string :=
  match a, T with
  | tLambda na sA sS A B t, tProd na' sA' sS' A' T' =>
    "L[" ^ b01 (sA' == sA) ^ b01 (sS' == sS) ^ b01 (A' == A) ^ b01 (na'.(binder_relevance) == na.(binder_relevance))
    ^ b01 (closedu 0 A) ^ b01 (mvp_ufreeb ue A) ^ b01 (closedn 0 A) ^ b01 (mvp_check (lookup_global Σ) mvp_mono_inst [] A (tSort sA))
    ^ b01 (relevance_of_sort sA == na.(binder_relevance)) ^ b01 (negb (Sort.is_propositional sS))
    ^ b01 (mvp_tele_eqb B T') ^ b01 (mvp_tele_okb ue Σ B sS) ^ b01 (mvp_tele_okb ue Σ T' sS)
    ^ " infA=" ^ sot (mvp_infer (lookup_global Σ) mvp_mono_inst [] A) ^ " sA=" ^ string_of_sort sA ^ "]" ^ clamn ue caps (vass na sA A :: Δ) t T'
  | tInd ind u pars, tSort b =>
    "I[" ^ b01 (negb (is_nil Δ)) ^ b01 (ind.(inductive_mind) == tg) ^ b01 (u == mvp_instance md)
    ^ match nth_error md.(ind_bodies) ind.(inductive_ind) with
      | Some bd => let idx := skipn #|md.(ind_params)| pars in
         "|" ^ b01 (bd.(ind_sort) == b) ^ b01 (pars == mvp_params_at #|md.(ind_params)| (#|Δ| + #|caps|) ++ idx)
         ^ b01 (forallb (fun t => closedu 0 t && mvp_ufreeb ue t) idx)
         ^ b01 (mvp_inst_check (lookup_global Σ) mvp_mono_inst (md.(ind_params) ,,, nested_binders_context caps ,,, Δ) idx
                  (List.rev (lift_context (#|Δ| + #|caps|) 0 bd.(ind_indices))))
         ^ " bdsort=" ^ string_of_sort bd.(ind_sort) ^ " b=" ^ string_of_sort b
      | None => "|nobody" end ^ "]"
  | tUp s1 s2 A, tSort b => "U[" ^ b01 (s2 == b) ^ b01 (mvp_upb s1 s2) ^ " s1=" ^ string_of_sort s1 ^ " s2=" ^ string_of_sort s2 ^ "]" ^ clamn ue caps Δ A (tSort s1)
  | _, _ => "shape"
  end.
Fixpoint cw (ue : option LevelSet.t) (caps : list nested_binder) (ui : Instance.t) (cands : list (term × context_decl)) (d : nat) (X : term) (s : sort) : list string :=
  match X with
  | tProd na s1 s2 B T =>
    ("      PROD[" ^ b01 (closedu 0 B) ^ b01 (mvp_ufreeb ue B) ^ b01 (closedn 0 B) ^ b01 (mvp_check (lookup_global Σ) mvp_mono_inst [] B (tSort s1))
     ^ b01 (relevance_of_sort s1 == na.(binder_relevance)) ^ b01 (s == Sort.sort_of_product s1 s2) ^ b01 (negb (isSome (mvp_beta_src tg T))) ^ "]") ::
    cw ue caps ui cands (S d) T s2
  | tApp _ _ _ _ _ lam _ =>
    ("      APP lam=" ^ string_of_term lam ^ " s=" ^ string_of_sort s) ::
    map (fun ap : term × context_decl => let pT := subst_instance ui ap.2.(decl_type) in
      "      CAND lameq " ^ b01 (lam == lift0 (d - #|caps|) ap.1) ^ " headeq " ^ b01 (mvp_head lam == lift0 (d - #|caps|) ap.1)
      ^ " lamsort " ^ b01 (mvp_lam_sortb ap.1 s) ^ " lamnsort " ^ b01 (mvp_lamn_sortb ui ap.2 s)
      ^ " c1 " ^ b01 (mvp_clam_arg_mb ue Σ tg md caps ui ap.1 ap.2) ^ " cn " ^ b01 (mvp_clamn_arg_mb ue Σ tg md caps ui ap.1 ap.2)
      ^ " " ^ clam1 ue caps ap.1 pT ^ " " ^ clamn ue caps [] ap.1 pT
      ^ " a=" ^ string_of_term ap.1 ^ " pT=" ^ string_of_term pT) cands
  | _ => ["      SHAPE"]
  end.
Fixpoint bfl (b : mvp_bshared) (k : mvp_key) (cmd : mutual_inductive_body) (ue : option LevelSet.t) (lt : nat -> context_decl -> bool)
  (cn : string) (fd : option (list term)) (seen : bool) (q : nat) (T : context) : list string :=
  match T with
  | [] => []
  | dc :: T' =>
    let caps := mvp_bcaps b.(bsh_T) k in let m := #|caps| in let cd := mvp_cap_doms caps in
    let mtc := b.(bsh_sh).(msh_mt) in
    let isb := mvp_is_betab tg k q dc in
    let fw := mvp_beta_fieldb_w ue Σ tg md (mvp_beta_alt_mt ue Σ tg md mtc caps k cmd) fd m cd k q dc in
    let lateok := negb (no_ind_occ k.1.1 dc.(decl_type)) || isb || negb seen || lt q dc in
    (if fw && lateok then [] else
      let X := mvp_beta_spec k q dc.(decl_type) in
      let s := subst_instance k.1.2 dc.(decl_sort) in
      (cn ^ " field " ^ string_of_nat q ^ " isbeta " ^ b01 isb ^ " fieldb_w " ^ b01 fw ^ " lateok " ^ b01 lateok ^ " seen " ^ b01 seen
        ^ " s=" ^ string_of_sort s ^ " X=" ^ string_of_term X) ::
      (if lateok then [] else ["      LATE " ^ ltm cmd.(ind_params) q dc.(decl_type) dc.(decl_sort)]) ++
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
         cw ue caps k.1.2 (combine k.2 (List.rev cmd.(ind_params))) (#|caps| + q) X s
       end)) ++
    bfl b k cmd ue lt cn (option_map (cons (mvp_beta_fdom tg k q dc)) fd) (seen || isb) (S q) T'
  end.
Definition bk8 (b : mvp_bshared) (i : nat) : list string :=
  match nth_error (mvp_bkeys b.(bsh_T)) i with
  | Some k => match mvp_container Σ k with
    | Some cmd => let ue := kue b k cmd in
      ("KEY " ^ kstr k ^ " ue=" ^ (match ue with Some _ => "Some" | None => "None" end) ^ " ncaps=" ^ string_of_nat #|mvp_bcaps b.(bsh_T) k|
        ^ " idx_okb_y=" ^ b01 (mvp_beta_idx_okb_y Σ tg true (Some []) k cmd)
        ^ " index_free=" ^ b01 (mvp_cmd_index_freeb cmd)) ::
      concat (map (fun bc => concat (map (fun c => let A := List.rev c.(cstr_args) in
        bfl b k cmd ue (mvp_copy_late_lt ue Σ tg cmd k A) c.(cstr_name) (Some []) false 0 A) bc.(ind_ctors))) cmd.(ind_bodies))
    | None => ["no container"] end
  | None => ["no key"] end.
End D15.
Definition cfflu (P : PT) (u : sort -> sort -> bool) :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @cffl (orcu u) ft ft2 d' kn tg md2 md' b.
Definition capflu (P : PT) (u : sort -> sort -> bool) : list nat :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @capfl (orcu u) ft ft2 d' kn tg md2 md' b.
Definition kys8u (P : PT) (u : sort -> sort -> bool) : list (nat * list nat) :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @kys8 (orcu u) ft ft2 d' tg md2 b.
Definition keyshu (P : PT) (u : sort -> sort -> bool) : bool :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @keysh (orcu u) ft ft2 d' tg md2 b.
Definition gul8su (P : PT) (u : sort -> sort -> bool) : bool :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @gul8s (orcu u) ft ft2 d' kn tg md2 md' b.
Definition lde8u (P : PT) (e : nat) (u : sort -> sort -> bool) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @lde8 (orcu u) d' b e.
Definition asku (P : PT) (i : nat) (u : sort -> sort -> bool) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @ask (orcu u) ft ft2 d' tg md2 md' b i.
Definition lfsu (P : PT) (i : nat) (u : sort -> sort -> bool) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @lfs (orcu u) ft ft2 d' tg md2 b i.
Definition ordu (P : PT) (i : nat) (u : sort -> sort -> bool) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @ord (orcu u) d' b i.
Definition bk8u (P : PT) (i : nat) (u : sort -> sort -> bool) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @bk8 (orcu u) ft ft2 d' tg md2 b i.
