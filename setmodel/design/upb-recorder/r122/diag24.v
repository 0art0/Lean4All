(* r121 diag24: COMPLETE inventory of the failing sub-checks of the born acceptance on one entry.
   Every sub-check of every conjunct is evaluated independently (no stop at the first failure); where a
   failure blocks the next sub-check (lowering of an index, beta field after a born field) the evaluation
   continues with the planned repair (zeta-expanding lowering; born-aware field-domain list).
   Row format: ROW|entry|constructor|field|sub-check|detail.  Parametric in the conversion oracle [cv]. *)
From MetaRocq.SetModel Require Import NestedMvpInferP NestedMvpLateG NestedMvpBornLeadGx NestedMvpBornLp NestedMvpBornFields NestedMvpBornLeadGx2 NestedMvpBornL12.
Section D24i.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Context (Σ : global_declarations) (kn tg : kername) (md : mutual_inductive_body).
Context (cv : context -> Sort.t -> term -> term -> bool) (dv : context -> Sort.t -> term -> term -> bool).
Let lk := lookup_global Σ.
Let oki := mvp_poly_inst.
Let lic := mvp_lic_p cv Σ.
Let lsc := mvp_lsc_p cv Σ.
Let infp Γ t := mvp_infer_cvp lk oki cv Γ t.
Definition row (e : nat) (cn fld code det : string) : string :=
  "ROW|" ^ string_of_nat e ^ "|" ^ cn ^ "|" ^ fld ^ "|" ^ code ^ "|" ^ det.
(* instance check, all failing positions *)
Fixpoint ldiA (Γ : context) (n : nat) (ts : list term) (Δ : context) : list string :=
  match ts, Δ with
  | [], [] => []
  | t :: ts, d :: Δ =>
    (match d.(decl_body), infp Γ d.(decl_type) with
     | None, Some (tSort s) =>
       if mvp_check_cvpi lk oki cv Γ s t d.(decl_type) then []
       else ["inst.pos" ^ string_of_nat n ^ "|ARG=" ^ string_of_term t ^ " EXPECTED=" ^ string_of_term d.(decl_type) ^ " s=" ^ string_of_sort s
            ^ " INFERRED=" ^ sot (infp Γ t)]
     | Some _, _ => ["inst.pos" ^ string_of_nat n ^ ".letin|"]
     | None, o => ["inst.pos" ^ string_of_nat n ^ ".domain|DOMAIN=" ^ string_of_term d.(decl_type) ^ " INFERS=" ^ sot o]
     end) ++ ldiA Γ (S n) ts (subst_telescope [t] 0 Δ)
  | _, _ => ["inst.length|"]
  end.
(* [Ξ]: the trailing declarations (innermost first) the indices must not mention *)
Definition ldinstA (Γ : context) (Ξ : context) (ts : list term) (Δ : context) : list string :=
  let q := #|Ξ| in
  if mvp_lic_p cv Σ Γ (map (mvp_lower q) ts) Δ && forallb (mvp_lower_okb q) ts then [] else
  if forallb (mvp_lower_okb q) ts then ldiA Γ 0 (map (mvp_lower q) ts) Δ
  else
    let q' := context_assumptions Ξ in
    let ts' := map (expand_lets Ξ) ts in
    concat (mapi (fun i t => if mvp_lower_okb q t then [] else
       ["lower.idx" ^ string_of_nat i ^ "|q=" ^ string_of_nat q ^ " mentions=[" ^ nls (filter (fun j => negb (noccur_between j 1 t)) (seq 0 q))
         ^ "] letbound=[" ^ nls (filter (fun j => match nth_error Ξ j with Some d => isSome d.(decl_body) | None => false end) (seq 0 q))
         ^ "] zeta_lower_ok=" ^ b01 (mvp_lower_okb q' (expand_lets Ξ t)) ^ " IDX=" ^ string_of_term t]) ts)
    ++ (if forallb (mvp_lower_okb q') ts' then map (fun s => "afterzeta." ^ s) (ldiA Γ 0 (map (mvp_lower q') ts') Δ) else ["afterzeta.lower|still not lowerable"]).
Definition ldfieldA C (cmd : mutual_inductive_body) (Γ : context) (A : context) (g q : nat) (t : term) : list string :=
  let Ξ := List.rev (firstn (q - g) (skipn g A)) in
  match mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q t with
  | mk_rec b idx => match nth_error cmd.(ind_bodies) b with Some cb => ldinstA Γ Ξ idx (mvp_index_tele g cb) | None => [] end
  | mk_pi na s1 _ X b idx => match nth_error cmd.(ind_bodies) b with Some cb => ldinstA Γ (vass na s1 X :: Ξ) idx (mvp_index_tele g cb) | None => [] end
  | mk_fixed => []
  end.
(* the lead check of one constructor at lead [g]: rows (field, code|detail) *)
Definition ldctorA (e : nat) (pre : string) C (cmd : mutual_inductive_body) bc (c : constructor_body) (g : nat) : list string :=
  let A := List.rev c.(cstr_args) in let Γ := cmd.(ind_params) ,,, List.rev (firstn g A) in
  alf (fun q d => if mvp_lead_fieldb_g lic C cmd Γ g q d.(decl_type) then [] else
         map (fun s => "ROW|" ^ string_of_nat e ^ "|" ^ c.(cstr_name) ^ "|" ^ string_of_nat q ^ "|" ^ pre ^ "." ^ s) (ldfieldA C cmd Γ A g q d.(decl_type))) 0 A
  ++ map (fun s => "ROW|" ^ string_of_nat e ^ "|" ^ c.(cstr_name) ^ "|concl|" ^ pre ^ "." ^ s)
       (ldinstA Γ (List.rev (skipn g A)) c.(cstr_indices) (mvp_index_tele g bc)).
Definition ctorsA {X} (cmd : mutual_inductive_body) (f : one_inductive_body -> constructor_body -> list X) : list X :=
  concat (map (fun bc => concat (map (f bc) bc.(ind_ctors))) cmd.(ind_bodies)).
Definition ltmA (Γ : context) (n : nat) (T : term) (s : sort) : string :=
  let T' := mvp_lower n T in
  "low" ^ string_of_nat n ^ "=" ^ b01 (lift0 n T' == T) ^ " lsc=" ^ b01 (lsc Γ T' s)
  ^ " infp=" ^ (match infp Γ T' with Some U => (if U == tSort s then "ok" else string_of_term U ^ " EXP " ^ string_of_sort s) | None => "none" end).
(* beta fields of one constructor; [bornaware]: dummy domain at born positions *)
Fixpoint bflA (e : nat) (pre : string) (bat : nat -> term -> bool) (bornaware : bool) (k : mvp_key) (cmd : mutual_inductive_body) (ue : option LevelSet.t)
  (alt : nat -> term -> Sort.t -> bool) (m : nat) (cd : list term)
  (A : context) (cn : string) (fd : option (list term)) (seen sborn : bool) (q : nat) (T : context) : list string :=
  match T with
  | [] => []
  | dc :: T' =>
    let isb := mvp_is_betab tg k q dc in
    let isborn := bat q dc.(decl_type) in
    let fw := mvp_beta_fieldb_w ue Σ tg md alt fd m cd k q dc in
    let lateok := negb (no_ind_occ k.1.1 dc.(decl_type)) || isb || negb seen || mvp_late_lt_g lsc ue Σ tg cmd k A q dc in
    (if fw then [] else
      let X := mvp_beta_spec k q dc.(decl_type) in
      let s := subst_instance k.1.2 dc.(decl_sort) in
      [row e cn (string_of_nat q) (pre ^ ".fieldb_w") ("isbeta=" ^ b01 isb ^ " afterborn=" ^ b01 sborn ^ " seen=" ^ b01 seen
        ^ match mvp_beta tg X with
          | None => " nobeta"
          | Some t' => " src=" ^ b01 (isSome (mvp_beta_src tg X)) ^ " single=" ^ b01 (mvp_beta_single tg fd X)
             ^ " okb=" ^ b01 (mvp_beta_okb (mvp_beta_aok fd) (mvp_beta_xokw ue Σ (mvp_beta_fdoms fd cd q) X) (mvp_beta_fdoms fd cd q) X)
             ^ " redb=" ^ b01 (mvp_beta_redb ue Σ tg md (m + q) t' s) ^ " alt=" ^ b01 (alt q X s) ^ " REDUCT=" ^ string_of_term t' end
        ^ " s=" ^ string_of_sort s ^ " X=" ^ string_of_term X)]) ++
    (if lateok then [] else
      let g := mvp_slead tg true k 0 A in
      [row e cn (string_of_nat q) (pre ^ ".late") ("g=" ^ string_of_nat g ^ " deps=[" ^ nls (deps q dc.(decl_type)) ^ "] A:" ^ ltmA cmd.(ind_params) q dc.(decl_type) dc.(decl_sort)
          ^ " B:" ^ ltmA (cmd.(ind_params) ,,, List.rev (firstn g A)) (q - g) dc.(decl_type) dc.(decl_sort) ^ " TYPE=" ^ string_of_term dc.(decl_type))]) ++
    bflA e pre bat bornaware k cmd ue alt m cd A cn
      (option_map (cons (if bornaware && isborn then tRel 0 else mvp_beta_fdom tg k q dc)) fd) (seen || isb) (sborn || isborn) (S q) T'
  end.
(* the order test, all failing fields *)
Fixpoint ordA (e : nat) (ue : option LevelSet.t) (k : mvp_key) (C : kername) (cmd : mutual_inductive_body) (A : context) (cn : string)
  (seen : bool) (q : nat) (T : context) : list string :=
  match T with
  | [] => []
  | d :: T' =>
    (if negb (no_ind_occ C d.(decl_type)) || negb seen || mvp_late_lt_g lsc ue Σ tg cmd k A q d then []
     else let g := mvp_slead tg true k 0 A in
       [row e cn (string_of_nat q) "key.order.late" ("g=" ^ string_of_nat g ^ " deps=[" ^ nls (deps q d.(decl_type)) ^ "] A:" ^ ltmA cmd.(ind_params) q d.(decl_type) d.(decl_sort)
         ^ " B:" ^ ltmA (cmd.(ind_params) ,,, List.rev (firstn g A)) (q - g) d.(decl_type) d.(decl_sort) ^ " TYPE=" ^ string_of_term d.(decl_type))]) ++
    (match mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q d.(decl_type) with
     | mk_pi _ s1 s2 X bi _ =>
       let ok2 := match nth_error cmd.(ind_bodies) bi with Some cb => (cb.(ind_sort) == s2) && (Sort.sort_of_product s1 s2 == d.(decl_sort)) | None => false end in
       if mvp_copy_late_termb Σ cmd q X s1 && ok2 then [] else
       [row e cn (string_of_nat q) "key.order.pidom" ("deps=[" ^ nls (deps q X) ^ "] dom: " ^ ltmA cmd.(ind_params) q X s1 ^ " sorts=" ^ b01 ok2)]
     | _ => [] end) ++
    ordA e ue k C cmd A cn (seen || negb (no_ind_occ C d.(decl_type))) (S q) T'
  end.
Definition bsm (b : bool) : string := if b then "pass" else "FAIL".
Definition inv (md0 : mutual_inductive_body) (b : mvp_bshared) (e : nat) : list string :=
  let T := bsh_T b in let Le := mvp_tab_levels_e Σ md0 md T in
  let ik := b.(bsh_sh).(msh_ik) in let keys := b.(bsh_sh).(msh_keys) in let no := #|b.(bsh_sh).(msh_origs)| in
  match nth_error T e with
  | Some (k, caps) => match mvp_container Σ k with
    | Some cmd => let C := k.1.1 in let mt := b.(bsh_mt) in
      let old := existsb (fun k0 => k == k0) keys in
      let bat := mvp_bixk_at_n2 true Σ tg md T C cmd k caps in
      let capone (ue : option LevelSet.t) (u : string) : list string :=
        let alt := mvp_beta_alt_mt ue Σ tg md mt caps k cmd in let m := #|caps| in let cd := mvp_cap_doms caps in
        (if closedu_instance 0 k.1.2 then [] else [row e "-" "-" ("cap" ^ u ^ ".closedu") ""]) ++
        (if mvp_args_capb_n15 ue Σ kn tg md mt caps k cmd then [] else [row e "-" "-" ("cap" ^ u ^ ".args") ""]) ++
        (if mvp_rec_ctors_okb_n3 true Σ tg md T k caps cmd then [] else [row e "-" "-" ("cap" ^ u ^ ".rec_ctors") ""]) ++
        (if mvp_ctors_allb cmd (mvp_rec_sorts_okb k.1.1 cmd 0) then [] else [row e "-" "-" ("cap" ^ u ^ ".rec_sorts") ""]) ++
        (if mvp_lead_xb Σ lic C cmd then [] else
           ctorsA cmd (fun bc c => let g := mvp_lead C (List.rev c.(cstr_args)) in
             if mvp_lead_ctorb_at_g lic C cmd g bc c then [] else ldctorA e ("cap" ^ u ^ ".lead") C cmd bc c g)) ++
        (if mvp_copy_indices_xb Σ dv ue k cmd then [] else [row e "-" "-" ("cap" ^ u ^ ".indices") ""]) ++
        (if mvp_beta_key_okb_y ue Σ tg md mvp_yx alt (Some []) m cd k cmd then [] else
         if (if mvp_bx then mvp_beta_key_okb_wyl ue Σ tg md mvp_yx alt (Some []) m cd k cmd else false) then [] else
         if mvp_beta_key_okb_wylr_g lic lsc ue Σ tg md alt (Some []) m cd k cmd then [] else
           ctorsA cmd (fun bc c => let A := List.rev c.(cstr_args) in
             bflA e ("cap" ^ u ^ ".beta") (fun q t => isSome (bat A q t)) false k cmd ue alt m cd A c.(cstr_name) (Some []) false false 0 A
             ++ (let g := mvp_blead tg k 0 A in if mvp_lead_ctorb_at_g lic C cmd g bc c then [] else ldctorA e ("cap" ^ u ^ ".beta.blead") C cmd bc c g))
           ++ (if mvp_extb then [] else [row e "-" "-" ("cap" ^ u ^ ".beta.extb") ""])) in
      let ue := kue Σ tg md b k cmd in
      let alt := mvp_beta_alt_mt ue Σ tg md mt caps k cmd in let m := #|caps| in let cd := mvp_cap_doms caps in
      ("INFO|" ^ string_of_nat e ^ "|old=" ^ b01 old ^ " ncaps=" ^ string_of_nat #|caps| ^ " kue=" ^ (match ue with Some _ => "Some" | None => "None" end)
         ^ " index_free=" ^ b01 (mvp_cmd_index_freeb cmd)
         ^ " capN=" ^ bsm (mvp_container_capb_atl_lx true Σ tg md (acb15 Σ kn tg md) dv lic lsc T None k cmd mt caps)
         ^ " capS=" ^ bsm (mvp_container_capb_atl_lx true Σ tg md (acb15 Σ kn tg md) dv lic lsc T (Some Le) k cmd mt caps)
         ^ " allb=" ^ bsm (mvp_born_allb_n3u_k true Σ tg md ik keys mt no lk oki cv (Some Le) T k)
         ^ " ctorslead=" ^ bsm (forallb (fun bc => forallb (fun c => mvp_born_leadb_n3x true lic lsc Σ tg md T C cmd k caps (List.rev c.(cstr_args)) bc c) bc.(ind_ctors)) cmd.(ind_bodies))
         ^ " ctorsred=" ^ bsm (old || forallb (fun bc => forallb (fun c => alli (mvp_born_redcb_n3 true Σ tg md T C cmd k caps (List.rev c.(cstr_args))) 0 (List.rev c.(cstr_args))) bc.(ind_ctors)) cmd.(ind_bodies))
         ^ " key.order=" ^ bsm (mvp_order_gb lsc ue Σ tg C k cmd) ^ " key.s2=" ^ bsm (mvp_s2_key_okb Σ tg mvp_ssw k cmd)
         ^ " key.beta=" ^ bsm (mvp_beta_key_okb_wylx_g lic lsc ue Σ tg md alt (Some []) m cd k cmd)
         ^ " KEY " ^ kstr k) ::
      ctorsA cmd (fun bc c => ["CTOR|" ^ string_of_nat e ^ "|" ^ c.(cstr_name) ^ "|nargs=" ^ string_of_nat #|c.(cstr_args)|
          ^ " lead=" ^ string_of_nat (mvp_lead C (List.rev c.(cstr_args)))
          ^ " blead=" ^ string_of_nat (mvp_blead tg k 0 (List.rev c.(cstr_args)))
          ^ " slead=" ^ string_of_nat (mvp_slead tg mvp_ssw k 0 (List.rev c.(cstr_args)))
          ^ " gb=" ^ string_of_nat (mvp_born_first_g (bat (List.rev c.(cstr_args))) 0 (List.rev c.(cstr_args)))
          ^ " born=[" ^ nls (posf (fun q d => negb (isSome (bat (List.rev c.(cstr_args)) q d.(decl_type)))) 0 (List.rev c.(cstr_args)))
          ^ "] beta=[" ^ nls (posf (fun q d => negb (mvp_is_betab tg k q d)) 0 (List.rev c.(cstr_args)))
          ^ "] rec=[" ^ nls (posf (fun q d => no_ind_occ C d.(decl_type)) 0 (List.rev c.(cstr_args)))
          ^ "] let=[" ^ nls (posf (fun q d => negb (isSome d.(decl_body))) 0 (List.rev c.(cstr_args))) ^ "]"]) ++
      (* cap, both modes *)
      (if mvp_container_capb_atl_lx true Σ tg md (acb15 Σ kn tg md) dv lic lsc T None k cmd mt caps then [] else capone None "N") ++
      (if mvp_container_capb_atl_lx true Σ tg md (acb15 Σ kn tg md) dv lic lsc T (Some Le) k cmd mt caps then [] else capone (Some Le) "S") ++
      (* allb *)
      (if mvp_born_allb_n3u_k true Σ tg md ik keys mt no lk oki cv (Some Le) T k then [] else [row e "-" "-" "allb" ""]) ++
      (* ctors lead *)
      ctorsA cmd (fun bc c => let Tc := List.rev c.(cstr_args) in let cn := c.(cstr_name) in
        if mvp_born_leadb_n3x true lic lsc Σ tg md T C cmd k caps Tc bc c then [] else
        let gb := mvp_born_first_g (bat Tc) 0 Tc in
        let g := mvp_slead tg mvp_ssw k 0 Tc in
        let g1 := Nat.min (mvp_slead tg true k 0 Tc) gb in
        let Λ := List.rev (firstn g1 Tc) in
        map (fun i => row e cn (string_of_nat i) "ct.beta_after_born" ("gb=" ^ string_of_nat gb)) (posf (fun i d => (i <=? gb) || negb (mvp_born_betaf tg k i d)) 0 Tc) ++
        (if g <=? gb then [] else
          (if mvp_cmd_index_freeb cmd || mvp_lead_ctorb_at_g lic C cmd gb bc c then [] else ldctorA e "ct.lead_at_gb" C cmd bc c gb) ++
          map (fun q => row e cn (string_of_nat q) "ct.late" (match nth_error Tc q with
              | Some d => "deps=[" ^ nls (deps q d.(decl_type)) ^ "] A:" ^ ltmA cmd.(ind_params) q d.(decl_type) d.(decl_sort)
                  ^ " B:" ^ ltmA (cmd.(ind_params) ,,, Λ) (q - g1) d.(decl_type) d.(decl_sort) ^ " TYPE=" ^ string_of_term d.(decl_type)
              | None => "" end))
            (posf (fun i d => (i <=? gb) || negb (no_ind_occ C d.(decl_type)) || mvp_born_betaf tg k i d ||
              isSome (bat Tc i d.(decl_type)) || mvp_late_fieldb_g lsc cmd i d || mvp_late_field1b_g lsc cmd Λ g1 i d) 0 Tc))) ++
      (* ctors red *)
      (if old then [] else ctorsA cmd (fun bc c => let Tc := List.rev c.(cstr_args) in
         map (fun i => row e c.(cstr_name) (string_of_nat i) "ct.redc" "") (posf (mvp_born_redcb_n3 true Σ tg md T C cmd k caps Tc) 0 Tc))) ++
      (* key check, alternatives in the born block *)
      (if mvp_icontainer_nu cmd then [] else [row e "-" "-" "key.nu" ""]) ++
      (if cmd.(ind_npars) =? #|k.2| then [] else [row e "-" "-" "key.npars" ""]) ++
      (if mvp_order_gb lsc ue Σ tg C k cmd then [] else
         ctorsA cmd (fun bc c => let A := List.rev c.(cstr_args) in ordA e ue k C cmd A c.(cstr_name) false 0 A)) ++
      (if mvp_s2_key_okb Σ tg mvp_ssw k cmd then [] else [row e "-" "-" "key.s2" ""]) ++
      (if mvp_beta_key_okb_wylx_g lic lsc ue Σ tg md alt (Some []) m cd k cmd then [] else
         ctorsA cmd (fun bc c => let A := List.rev c.(cstr_args) in
           bflA e "key.beta" (fun q t => isSome (bat A q t)) false k cmd ue alt m cd A c.(cstr_name) (Some []) false false 0 A) ++
         (if mvp_beta_idx_okb_y Σ tg true (Some []) k cmd then [] else
            ctorsA cmd (fun bc c => let A := List.rev c.(cstr_args) in
              let g := mvp_blead tg k 0 A in if mvp_lead_ctorb_at_g lic C cmd g bc c then [] else ldctorA e "key.beta.blead" C cmd bc c g))) ++
      (* continuation past "beta field after a born field": the beta fields with the born-aware domain list *)
      ctorsA cmd (fun bc c => let A := List.rev c.(cstr_args) in
           bflA e "cont.beta_bornaware" (fun q t => isSome (bat A q t)) true k cmd ue alt m cd A c.(cstr_name) (Some []) false false 0 A)
    | None => ["INFO|" ^ string_of_nat e ^ "|no container"] end
  | None => ["no entry"] end.
Definition inv14 (md0 : mutual_inductive_body) (b : mvp_bshared) (e : nat) : list string :=
  let T := bsh_T b in let Le := mvp_tab_levels_e Σ md0 md T in
  let ik := b.(bsh_sh).(msh_ik) in let keys := b.(bsh_sh).(msh_keys) in let no := #|b.(bsh_sh).(msh_origs)| in
  match nth_error T e with
  | Some (k, caps) => match mvp_container Σ k with
    | Some cmd => let C := k.1.1 in let mt := b.(bsh_mt) in
      let old := existsb (fun k0 => k == k0) keys in
      let bat := mvp_bixk_at_n2 true Σ tg md T C cmd k caps in
      let capone (ue : option LevelSet.t) (u : string) : list string :=
        let alt := mvp_beta_alt_mt ue Σ tg md mt caps k cmd in let m := #|caps| in let cd := mvp_cap_doms caps in
        (if closedu_instance 0 k.1.2 then [] else [row e "-" "-" ("cap" ^ u ^ ".closedu") ""]) ++
        (if mvp_args_capb_n15 ue Σ kn tg md mt caps k cmd then [] else [row e "-" "-" ("cap" ^ u ^ ".args") ""]) ++
        (if mvp_rec_ctors_okb_n3 true Σ tg md T k caps cmd then [] else [row e "-" "-" ("cap" ^ u ^ ".rec_ctors") ""]) ++
        (if mvp_ctors_allb cmd (mvp_rec_sorts_okb k.1.1 cmd 0) then [] else [row e "-" "-" ("cap" ^ u ^ ".rec_sorts") ""]) ++
        (if mvp_lead_xb Σ lic C cmd then [] else
           ctorsA cmd (fun bc c => let g := mvp_lead C (List.rev c.(cstr_args)) in
             if mvp_lead_ctorb_at_g lic C cmd g bc c then [] else ldctorA e ("cap" ^ u ^ ".lead") C cmd bc c g)) ++
        (if mvp_copy_indices_xb Σ dv ue k cmd then [] else [row e "-" "-" ("cap" ^ u ^ ".indices") ""]) ++
        (if mvp_beta_key_okb_n3b true Σ tg md lic lsc (mvp_xoko Σ) T ue k cmd mt caps then [] else
           ctorsA cmd (fun bc c => let A := List.rev c.(cstr_args) in
             bflA e ("cap" ^ u ^ ".beta") (fun q t => isSome (bat A q t)) true k cmd ue alt m cd A c.(cstr_name) (Some []) false false 0 A
             ++ (let g := mvp_blead tg k 0 A in if mvp_lead_ctorb_at_g lic C cmd g bc c then [] else ldctorA e ("cap" ^ u ^ ".beta.blead") C cmd bc c g))
           ++ (if mvp_extb then [] else [row e "-" "-" ("cap" ^ u ^ ".beta.extb") ""])) in
      let ue := kue Σ tg md b k cmd in
      let alt := mvp_beta_alt_mt ue Σ tg md mt caps k cmd in let m := #|caps| in let cd := mvp_cap_doms caps in
      ("INFO|" ^ string_of_nat e ^ "|old=" ^ b01 old ^ " ncaps=" ^ string_of_nat #|caps| ^ " kue=" ^ (match ue with Some _ => "Some" | None => "None" end)
         ^ " index_free=" ^ b01 (mvp_cmd_index_freeb cmd)
         ^ " capN=" ^ bsm (mvp_container_capb_atl_lb true Σ tg md (acb15 Σ kn tg md) dv lic lsc (mvp_xoko Σ) T None k cmd mt caps)
         ^ " capS=" ^ bsm (mvp_container_capb_atl_lb true Σ tg md (acb15 Σ kn tg md) dv lic lsc (mvp_xoko Σ) T (Some Le) k cmd mt caps)
         ^ " allb=" ^ bsm (mvp_born_allb_n3u_k true Σ tg md ik keys mt no lk oki cv (Some Le) T k)
         ^ " ctorslead=" ^ bsm (forallb (fun bc => forallb (fun c => mvp_born_leadb_n3x2 true lic lsc Σ tg md T C cmd k caps (List.rev c.(cstr_args)) bc c) bc.(ind_ctors)) cmd.(ind_bodies))
         ^ " ctorsred=" ^ bsm (old || forallb (fun bc => forallb (fun c => alli (mvp_born_redcb_n3 true Σ tg md T C cmd k caps (List.rev c.(cstr_args))) 0 (List.rev c.(cstr_args))) bc.(ind_ctors)) cmd.(ind_bodies))
         ^ " key.order=" ^ bsm (mvp_order_gb lsc ue Σ tg C k cmd) ^ " key.s2=" ^ bsm (mvp_s2_key_okb Σ tg mvp_ssw k cmd)
         ^ " key.beta=" ^ bsm (mvp_beta_key_okb_n3b true Σ tg md lic lsc (mvp_xoko Σ) T ue k cmd mt caps)
         ^ " KEY " ^ kstr k) ::
      ctorsA cmd (fun bc c => ["CTOR|" ^ string_of_nat e ^ "|" ^ c.(cstr_name) ^ "|nargs=" ^ string_of_nat #|c.(cstr_args)|
          ^ " lead=" ^ string_of_nat (mvp_lead C (List.rev c.(cstr_args)))
          ^ " blead=" ^ string_of_nat (mvp_blead tg k 0 (List.rev c.(cstr_args)))
          ^ " slead=" ^ string_of_nat (mvp_slead tg mvp_ssw k 0 (List.rev c.(cstr_args)))
          ^ " gb=" ^ string_of_nat (mvp_born_first_g (bat (List.rev c.(cstr_args))) 0 (List.rev c.(cstr_args)))
          ^ " born=[" ^ nls (posf (fun q d => negb (isSome (bat (List.rev c.(cstr_args)) q d.(decl_type)))) 0 (List.rev c.(cstr_args)))
          ^ "] beta=[" ^ nls (posf (fun q d => negb (mvp_is_betab tg k q d)) 0 (List.rev c.(cstr_args)))
          ^ "] rec=[" ^ nls (posf (fun q d => no_ind_occ C d.(decl_type)) 0 (List.rev c.(cstr_args)))
          ^ "] let=[" ^ nls (posf (fun q d => negb (isSome d.(decl_body))) 0 (List.rev c.(cstr_args))) ^ "]"]) ++
      (* cap, both modes *)
      (if mvp_container_capb_atl_lb true Σ tg md (acb15 Σ kn tg md) dv lic lsc (mvp_xoko Σ) T None k cmd mt caps then [] else capone None "N") ++
      (if mvp_container_capb_atl_lb true Σ tg md (acb15 Σ kn tg md) dv lic lsc (mvp_xoko Σ) T (Some Le) k cmd mt caps then [] else capone (Some Le) "S") ++
      (* allb *)
      (if mvp_born_allb_n3u_k true Σ tg md ik keys mt no lk oki cv (Some Le) T k then [] else [row e "-" "-" "allb" ""]) ++
      (* ctors lead *)
      ctorsA cmd (fun bc c => let Tc := List.rev c.(cstr_args) in let cn := c.(cstr_name) in
        if mvp_born_leadb_n3x2 true lic lsc Σ tg md T C cmd k caps Tc bc c then [] else
        let gb := mvp_born_first_g (bat Tc) 0 Tc in
        let g := mvp_slead tg mvp_ssw k 0 Tc in
        let g1 := Nat.min (mvp_slead tg true k 0 Tc) gb in
        let Λ := List.rev (firstn g1 Tc) in
        (if g <=? gb then [] else
          (if mvp_cmd_index_freeb cmd || mvp_lead_ctorb_at_g lic C cmd gb bc c then [] else ldctorA e "ct.lead_at_gb" C cmd bc c gb) ++
          map (fun q => row e cn (string_of_nat q) "ct.late" (match nth_error Tc q with
              | Some d => "deps=[" ^ nls (deps q d.(decl_type)) ^ "] A:" ^ ltmA cmd.(ind_params) q d.(decl_type) d.(decl_sort)
                  ^ " B:" ^ ltmA (cmd.(ind_params) ,,, Λ) (q - g1) d.(decl_type) d.(decl_sort) ^ " TYPE=" ^ string_of_term d.(decl_type)
              | None => "" end))
            (posf (fun i d => (i <=? gb) || negb (no_ind_occ C d.(decl_type)) || mvp_born_betaf tg k i d ||
              isSome (bat Tc i d.(decl_type)) || mvp_late_fieldb_g lsc cmd i d || mvp_late_field1b_g lsc cmd Λ g1 i d) 0 Tc))) ++
      (* ctors red *)
      (if old then [] else ctorsA cmd (fun bc c => let Tc := List.rev c.(cstr_args) in
         map (fun i => row e c.(cstr_name) (string_of_nat i) "ct.redc" "") (posf (mvp_born_redcb_n3 true Σ tg md T C cmd k caps Tc) 0 Tc))) ++
      (* key check, alternatives in the born block *)
      (if mvp_icontainer_nu cmd then [] else [row e "-" "-" "key.nu" ""]) ++
      (if cmd.(ind_npars) =? #|k.2| then [] else [row e "-" "-" "key.npars" ""]) ++
      (if mvp_order_gb lsc ue Σ tg C k cmd then [] else
         ctorsA cmd (fun bc c => let A := List.rev c.(cstr_args) in ordA e ue k C cmd A c.(cstr_name) false 0 A)) ++
      (if mvp_s2_key_okb Σ tg mvp_ssw k cmd then [] else [row e "-" "-" "key.s2" ""]) ++
      (if mvp_beta_key_okb_n3b true Σ tg md lic lsc (mvp_xoko Σ) T ue k cmd mt caps then [] else
         ctorsA cmd (fun bc c => let A := List.rev c.(cstr_args) in
           bflA e "key.beta" (fun q t => isSome (bat A q t)) true k cmd ue alt m cd A c.(cstr_name) (Some []) false false 0 A) ++
         (if mvp_beta_idx_okb_y Σ tg true (Some []) k cmd then [] else
            ctorsA cmd (fun bc c => let A := List.rev c.(cstr_args) in
              let g := mvp_blead tg k 0 A in if mvp_lead_ctorb_at_g lic C cmd g bc c then [] else ldctorA e "key.beta.blead" C cmd bc c g)))
    | None => ["INFO|" ^ string_of_nat e ^ "|no container"] end
  | None => ["no entry"] end.
Definition invsum14 (md0 : mutual_inductive_body) (b : mvp_bshared) (e : nat) : list string := firstn 1 (inv14 md0 b e).
(* one line per entry: every conjunct *)
Definition invsum (md0 : mutual_inductive_body) (b : mvp_bshared) (e : nat) : list string := firstn 1 (inv md0 b e).
End D24i.
Definition inv10u (P : PT) (e : nat) (u : sort -> sort -> bool) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @inv (orcu u) ft ft2 d' kn tg md2 (@c10 (orcu u) d') (@dv9 (orcu u) d') md' b e.
Definition invsum10u (P : PT) (e : nat) (u : sort -> sort -> bool) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @invsum (orcu u) ft ft2 d' kn tg md2 (@c10 (orcu u) d') (@dv9 (orcu u) d') md' b e.
