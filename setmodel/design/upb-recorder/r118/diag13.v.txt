(* r117: concrete first failures of the remaining conjuncts (strings). *)
From MetaRocq.SetModel Require Import NestedMvpXOracle NestedMvpBornUp NestedMvpBornChecks NestedMvpBornChecksN3 NestedMvpBornSortEq NestedMvpCvLead NestedMvpILead.
Definition nls (l : list nat) : string := String.concat " " (map string_of_nat l).
Fixpoint posf {A} (f : nat -> A -> bool) (n : nat) (l : list A) : list nat :=
  match l with [] => [] | x :: l => (if f n x then [] else [n]) ++ posf f (S n) l end.
Fixpoint alf {A} (f : nat -> A -> list string) (q : nat) (F : list A) : list string :=
  match F with [] => [] | d :: F => f q d ++ alf f (S q) F end.
Section Dg.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Context (Σ : global_declarations) (kn tg : kername) (md : mutual_inductive_body).
(* beta arm of keyb: the field, its reduct, its sort *)
Definition kfs (b : mvp_bshared) (i j n : nat) : list string :=
  match nth_error (mvp_bkeys b.(bsh_T)) i with
  | Some k => match mvp_container Σ k with
    | Some cmd =>
      match nth_error (concat (map (fun bc => bc.(ind_ctors)) cmd.(ind_bodies))) j with
      | Some cb => match kf_at tg k (Some []) 0 n (List.rev cb.(cstr_args)) with
        | Some (fd, q, dc) => let X := mvp_beta_spec k q dc.(decl_type) in
           ["ctor=" ^ cb.(cstr_name); "X=" ^ string_of_term X; "reduct=" ^ sot (mvp_beta tg X);
            "sort=" ^ string_of_sort (subst_instance k.1.2 dc.(decl_sort)); "ncaps=" ^ string_of_nat #|mvp_bcaps b.(bsh_T) k|]
        | None => ["no field"] end
      | None => ["no ctor"] end
    | None => ["no container"] end
  | None => ["no key"] end.
(* lead restriction of the cap: mvp_lead_yb *)
Definition lcv := mvp_copy_cvy Σ.
Fixpoint ldi (Γ : context) (n : nat) (ts : list term) (Δ : context) : list string :=
  match ts, Δ with
  | [], [] => []
  | t :: ts, d :: Δ =>
    match d.(decl_body), mvp_infer_cv (lookup_global Σ) mvp_poly_inst lcv Γ d.(decl_type) with
    | None, Some (tSort s) =>
      if mvp_check_cvi (lookup_global Σ) mvp_poly_inst lcv Γ s t d.(decl_type) then ldi Γ (S n) ts (subst_telescope [t] 0 Δ)
      else ["pos " ^ string_of_nat n ^ " ARG=" ^ string_of_term t ^ " EXPECTED=" ^ string_of_term d.(decl_type)
            ^ " INFERRED=" ^ sot (mvp_infer_cv (lookup_global Σ) mvp_poly_inst lcv Γ t)]
    | Some _, _ => ["pos " ^ string_of_nat n ^ " letin"]
    | None, o => ["pos " ^ string_of_nat n ^ " DOMAIN=" ^ string_of_term d.(decl_type) ^ " INFERS=" ^ sot o]
    end
  | _, _ => ["length mismatch"]
  end.
Definition ldinst (Γ : context) (q : nat) (ts : list term) (Δ : context) : list string :=
  if forallb (mvp_lower_okb q) ts then ldi Γ 0 (map (mvp_lower q) ts) Δ
  else ["lower_okb false q=" ^ string_of_nat q ^ " idx=" ^ String.concat " ; " (map string_of_term ts)].
Definition ldfield C (cmd : mutual_inductive_body) (Γ : context) (g q : nat) (t : term) : list string :=
  match mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q t with
  | mk_rec b idx => match nth_error cmd.(ind_bodies) b with Some cb => ldinst Γ (q - g) idx (mvp_index_tele g cb) | None => [] end
  | mk_pi _ _ _ _ b idx => match nth_error cmd.(ind_bodies) b with Some cb => ldinst Γ (S (q - g)) idx (mvp_index_tele g cb) | None => [] end
  | mk_fixed => []
  end.
Definition ldctor C (cmd : mutual_inductive_body) bc (c : constructor_body) : list string :=
  let A := List.rev c.(cstr_args) in let g := mvp_lead C A in
  alf (fun q d => map (fun s => "field " ^ string_of_nat q ^ ": " ^ s) (ldfield C cmd (mvp_lead_ctx C cmd c) g q d.(decl_type))) 0 A
  ++ map (fun s => "concl: " ^ s) (ldinst (mvp_lead_ctx C cmd c) (#|A| - g) c.(cstr_indices) (mvp_index_tele g bc)).
Definition lde (b : mvp_bshared) (e : nat) : list string :=
  match nth_error (mvp_bkeys b.(bsh_T)) e with
  | Some k => match mvp_container Σ k with
    | Some cmd => let C := k.1.1 in
       ("lead_yb=" ^ b01 (mvp_lead_yb mvp_yx Σ C cmd) ^ " cv=" ^ b01 (mvp_copy_lead_cvb (mvp_copy_cv Σ) Σ C cmd) ^ " container " ^ string_of_kername C) ::
       concat (map (fun bc => concat (map (fun c => map (fun s => c.(cstr_name) ^ " g=" ^ string_of_nat (mvp_lead C (List.rev c.(cstr_args))) ^ " nargs=" ^ string_of_nat #|c.(cstr_args)| ^ " " ^ s) (ldctor C cmd bc c)) bc.(ind_ctors))) cmd.(ind_bodies))
    | None => ["no container"] end
  | None => ["no entry"] end.
(* allb: the failing born fields of a key *)
Definition alk (md0 : mutual_inductive_body) (b : mvp_bshared) (i : nat) : list string :=
  let T := bsh_T b in let Le := mvp_tab_levels_e Σ md0 md T in
  let lk := lookup_global Σ in let cv := mvp_copy_cvy Σ in let oki := mvp_poly_inst in
  let ik := b.(bsh_sh).(msh_ik) in let keys := b.(bsh_sh).(msh_keys) in let no := #|b.(bsh_sh).(msh_origs)| in
  match nth_error (mvp_bkeys T) i with
  | Some k => match mvp_container Σ k with
    | Some cmd => let kc := mvp_bcaps T k in let C := k.1.1 in
      concat (map (fun bc => concat (map (fun c => let Tc := List.rev c.(cstr_args) in
        alf (fun q d => let r := mvp_bixk_at_n2 true Σ tg md T C cmd k kc Tc q d.(decl_type) in
           match r with
           | Some (_, _, _, idx) =>
             let b1 := mvp_born_ixcv_at_n3a true Σ tg md ik keys b.(bsh_mt) no lk oki cv (Some Le) T C cmd k kc Tc q r in
             let b2 := mvp_born_sortb_n3u true Σ tg T C cmd k kc q d r in
             let b3 := mvp_born_capb_n3 true Σ tg md T C cmd k kc Tc q idx in
             if b1 && b2 && b3 then [] else
             [c.(cstr_name) ^ " field " ^ string_of_nat q ^ " ixcv=" ^ b01 b1 ^ " sortb=" ^ b01 b2 ^ " capb=" ^ b01 b3
              ^ " fsort=" ^ string_of_sort (mvp_born_fsort true Σ tg C cmd k kc q d)
              ^ " csort=" ^ (match mvp_born_csort Σ T r with Some s => string_of_sort s | None => "-" end)
              ^ " dsort=" ^ string_of_sort d.(decl_sort)
              ^ " TYPE=" ^ string_of_term d.(decl_type)]
           | None => [] end) 0 Tc) bc.(ind_ctors))) cmd.(ind_bodies))
    | None => ["no container"] end
  | None => ["no key"] end.
(* ctors lead: mvp_born_leadb_n3 *)
Definition clk (b : mvp_bshared) (i : nat) : list string :=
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
        let p1 := posf (fun i d => (i <=? gb) || negb (mvp_born_betaf tg k i d)) 0 Tc in
        let p3 := posf (fun i d => (i <=? gb) || negb (no_ind_occ C d.(decl_type)) || mvp_born_betaf tg k i d ||
            isSome (bat i d.(decl_type)) || mvp_copy_late_fieldb Σ cmd i d || mvp_copy_late_field1b Σ cmd (List.rev (firstn g1 Tc)) g1 i d) 0 Tc in
        (c.(cstr_name) ^ " nargs=" ^ string_of_nat #|Tc| ^ " gb=" ^ string_of_nat gb ^ " g=" ^ string_of_nat g ^ " g1=" ^ string_of_nat g1
          ^ " beta-fields-after-gb=[" ^ nls p1 ^ "] index_free=" ^ b01 (mvp_cmd_index_freeb cmd)
          ^ " lead_at_gb=" ^ b01 (mvp_lead_ctorb_at_g (mvp_lead_cvic (mvp_copy_cvy Σ) Σ) C cmd gb bc c)
          ^ " late-fields-failing=[" ^ nls p3 ^ "]") ::
        map (fun q => "   field " ^ string_of_nat q ^ " TYPE=" ^ match nth_error Tc q with Some d => string_of_term d.(decl_type) | None => "-" end) (p1 ++ p3)
        ) bc.(ind_ctors))) cmd.(ind_bodies))
    | None => ["no container"] end
  | None => ["no key"] end.
End Dg.
Definition kfsu (P : PT) (i j n : nat) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in kfs d' tg b i j n.
Definition ldeu (P : PT) (e : nat) (u : sort -> sort -> bool) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @lde (orcu u) d' b e.
Definition alku (P : PT) (i : nat) (u : sort -> sort -> bool) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @alk (orcu u) ft ft2 d' tg md2 md' b i.
Definition clku (P : PT) (i : nat) (u : sort -> sort -> bool) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @clk (orcu u) ft ft2 d' tg md2 b i.
