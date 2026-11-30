(* run 116 (T2/T3): causes of the non-argument capb sub-checks, and the original occurrences of a container in the block. *)
Section T2.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Context (Σ : global_declarations) (kn tg : kername) (md : mutual_inductive_body).
Fixpoint ila (lk : kername -> option global_decl) (Γ : context) (n : nat) (l : list term) (Δ : context) : string :=
  match l, Δ with
  | [], [] => "INDOK?"
  | a :: l', d :: Δ' =>
    match d.(decl_body), mvp_infer_app lk mvp_poly_inst Γ a with
    | None, Some T => if T == d.(decl_type) then ila lk Γ (S n) l' (subst_telescope [a] 0 Δ')
      else "INDARG " ^ string_of_nat n ^ " T=" ^ string_of_term T ^ " EXP=" ^ string_of_term d.(decl_type)
    | _, _ => "INDBODY/NOINF " ^ string_of_nat n end
  | _, _ => "INDLEN" end.
Fixpoint ifa (lk : kername -> option global_decl) (Γ : context) (t : term) {struct t} : string :=
  let inf Γ t := isSome (mvp_infer_app lk mvp_poly_inst Γ t) in
  let ty Γ t := sot (mvp_infer_app lk mvp_poly_inst Γ t) in
  match t with
  | tApp na sA sB A B f u => if negb (inf Γ f) then ifa lk Γ f else if negb (inf Γ u) then ifa lk Γ u else
      if negb (inf Γ A) then ifa lk Γ A else if negb (inf (Γ ,, vass na sA A) B) then ifa lk (Γ ,, vass na sA A) B else
      "APP Tf=" ^ ty Γ f ^ " Tu=" ^ ty Γ u ^ " A=" ^ string_of_term A ^ " t=" ^ string_of_term t
  | tProd na s1 s2 A B => if negb (inf Γ A) then ifa lk Γ A else
      if negb (inf (Γ ,, vass na s1 A) B) then ifa lk (Γ ,, vass na s1 A) B
      else "PROD TA=" ^ ty Γ A ^ " TB=" ^ ty (Γ ,, vass na s1 A) B ^ " t=" ^ string_of_term t
  | tLambda na s1 s2 A B b => let Γ' := Γ ,, vass na s1 A in
      if negb (inf Γ A) then ifa lk Γ A else if negb (inf Γ' B) then ifa lk Γ' B else if negb (inf Γ' b) then ifa lk Γ' b else
      "LAM TA=" ^ ty Γ A ^ " TB=" ^ ty Γ' B ^ " Tb=" ^ ty Γ' b ^ " t=" ^ string_of_term t
  | tUp s s' A => if negb (inf Γ A) then ifa lk Γ A else "UP upb=" ^ b01 (mvp_upb s s') ^ " TA=" ^ ty Γ A ^ " t=" ^ string_of_term t
  | tInd ind u args =>
      let fix go (l : list term) : option string :=
        match l with [] => None | a :: l' => if negb (inf Γ a) then Some (ifa lk Γ a) else go l' end in
      match go args with
      | Some r => r
      | None => match lk ind.(inductive_mind) with
        | Some (InductiveDecl mdecl) => match nth_error mdecl.(ind_bodies) ind.(inductive_ind) with
          | Some idecl => "IND oki=" ^ b01 (mvp_poly_inst mdecl.(ind_universes) u) ^ " "
              ^ ila lk Γ 0 args (List.rev (ind_telescope mdecl idecl u)) ^ " t=" ^ string_of_term t
          | None => "INDNOBODY" end
        | _ => "INDNOLK" end end
  | _ => "LEAF " ^ string_of_term t end.
Definition infs (lk : kername -> option global_decl) (t : term) : string :=
  match mvp_infer_app lk mvp_poly_inst [] t with Some T => string_of_term T | None => "NONE at " ^ ifa lk [] t end.
Definition capd (ue : option LevelSet.t) (j : nat) (nb : nested_binder) : string :=
  let L := match ue with Some L => L | None => LevelSet.empty end in
  let lk := lookup_global Σ in let ty := nb.(nb_type) in
  "CAP " ^ string_of_nat j ^ " okb " ^ b01 (mvp_cap_binder_okb ue Σ nb) ^ " wb " ^ b01 (mvp_cap_binder_wb ue Σ nb)
  ^ " closedu " ^ b01 (closedu 0 ty) ^ " ufree " ^ b01 (mvp_ufreeb ue ty) ^ " levels_wb " ^ b01 (mvp_levels_wb L ty)
  ^ " closedn " ^ b01 (closedn 0 ty) ^ " rel " ^ b01 (relevance_of_sort nb.(nb_sort) == nb.(nb_name).(binder_relevance))
  ^ " check " ^ b01 (mvp_check lk mvp_mono_inst [] ty (tSort nb.(nb_sort)))
  ^ " check_app " ^ b01 (mvp_check_app lk mvp_poly_inst [] ty (tSort nb.(nb_sort)))
  ^ " sort=" ^ string_of_sort nb.(nb_sort) ^ " infer_app=" ^ infs lk ty ^ " type=" ^ string_of_term ty.
Fixpoint t2go (ue : option LevelSet.t) mt caps ui prev safe (i : nat) (args : list term) (ps : context) : list string :=
  match args, ps with
  | a :: args, p :: ps =>
    let p' := mvp_inst_decl ui prev p in
    let T := p'.(decl_type) in
    let T0 := subst_instance ui p.(decl_type) in
    let L := match ue with Some L => L | None => LevelSet.empty end in
    let lk := lookup_global Σ in
    ("PARAM " ^ string_of_nat i ^ " assum " ^ b01 (is_assumption p)
     ^ " dtype_wb " ^ b01 (mvp_dtype_wb ue Σ mvp_nx T) ^ " [okb " ^ b01 (mvp_dtype_okb ue Σ T) ^ " closedn " ^ b01 (closedn 0 T)
     ^ " closedu " ^ b01 (closedu 0 T) ^ " levels_wb " ^ b01 (mvp_levels_wb L T) ^ " infer_app " ^ infs lk T ^ "]"
     ^ " ddeps " ^ b01 (mvp_ddeps_okb safe T0) ^ " safe [" ^ String.concat "" (map b01 safe) ^ "]"
     ^ " arg14 " ^ b01 (mvp_arg_capb_n14 ue Σ kn tg md mt caps ui a p') ^ " arg14raw " ^ b01 (mvp_arg_capb_n14 ue Σ kn tg md mt caps ui a p)
     ^ " dsafe " ^ b01 (mvp_dsafe_argb ue Σ ui a p') ^ " [closedarg " ^ b01 (mvp_closed_arg_okb ue Σ ui a p')
     ^ " uparg " ^ b01 (mvp_up_arg_okb ue Σ ui a p') ^ " closedu " ^ b01 (closedu 0 a) ^ " ufree " ^ b01 (mvp_ufreeb ue a)
     ^ " levels_upb " ^ b01 (mvp_levels_upb L a) ^ " levels_wb " ^ b01 (mvp_levels_wb L a) ^ " closedn " ^ b01 (closedn 0 a)
     ^ " check " ^ b01 (mvp_check lk mvp_mono_inst [] a T) ^ " check_up " ^ b01 (mvp_check_up lk mvp_mono_inst [] a T)
     ^ " check_up_poly " ^ b01 (mvp_check_up lk mvp_poly_inst [] a T)
     ^ " check_app_poly " ^ b01 (mvp_check_app lk mvp_poly_inst [] a T) ^ " infer_app " ^ (if closedn 0 a then infs lk a else "open") ^ "]")
    :: ("  T0=" ^ string_of_term T0) :: ("  T=" ^ string_of_term T) :: ("  a=" ^ string_of_term a)
    :: t2go ue mt caps ui (a :: prev) (mvp_dsafe_argb ue Σ ui a p' :: safe) (S i) args ps
  | _, _ => [] end.
Definition t2 (md0 : mutual_inductive_body) (b : mvp_bshared) (only : list nat) : list (nat * list string) :=
  let T := bsh_T b in let Le := Some (mvp_tab_levels_e Σ md0 md T) in
  flat_map (fun e : nat * (mvp_key * list nested_binder) =>
    if existsb (Nat.eqb e.1) only then
    let k := e.2.1 in let caps := e.2.2 in
    match mvp_container Σ k with
    | Some cmd => [(e.1, ("KEYNAME " ^ string_of_kername k.1.1 ^ " ncaps " ^ string_of_nat #|caps|
          ^ " tel_okb " ^ b01 (mvp_cap_telescope_okb Le Σ caps) ^ " tel_wb " ^ b01 (mvp_cap_tel_wb Le Σ mvp_wx caps))
        :: map (fun x : nat * nested_binder => capd Le x.1 x.2) (idx caps)
        ++ t2go Le b.(bsh_mt) caps k.1.2 [] [] 0 k.2 (List.rev cmd.(ind_params)))]
    | None => [] end else []) (idx T).
End T2.
Definition t2u (P : PT) (only : list nat) (u : sort -> sort -> bool) :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @t2 (orcu u) d' kn tg md2 md' b only.
(* T3: occurrences of an inductive named nm in the constructor argument types of a block. *)
Fixpoint occs (nm : string) (t : term) {struct t} : list term :=
  match t with
  | tInd i u args => (if i.(inductive_mind).2 == nm then [t] else [])
      ++ (fix go (l : list term) : list term := match l with [] => [] | a :: l => occs nm a ++ go l end) args
  | tProd _ _ _ A B => occs nm A ++ occs nm B
  | tLambda _ _ _ A B b => occs nm A ++ occs nm b
  | tApp _ _ _ A B f u => occs nm f ++ occs nm u
  | tUp _ _ a => occs nm a
  | tUpA T _ f => occs nm f
  | _ => [] end.
Definition occb (nm : string) (m : mutual_inductive_body) : list (string * list (nat * list string)) :=
  flat_map (fun bd : one_inductive_body => flat_map (fun c : constructor_body =>
    let l := flat_map (fun x : nat * context_decl => match occs nm x.2.(decl_type) with [] => [] | o => [(x.1, map string_of_term o)] end)
               (idx (List.rev c.(cstr_args))) in
    match l with [] => [] | _ => [(bd.(ind_name) ^ "." ^ c.(cstr_name), l)] end) bd.(ind_ctors)) m.(ind_bodies).
Definition occu (P : PT) (which : nat) :=
  let '(d', tg, md2, ft, ft2, b, md') := P in
  occb (match which with 0 => "All" | 1 => "All3" | 2 => "All2" | 3 => "prod" | _ => "sigT" end) md2.
Definition occ0 (which : nat) :=
  occb (match which with 0 => "All" | 1 => "All3" | 2 => "All2" | 3 => "prod" | _ => "sigT" end) md.
