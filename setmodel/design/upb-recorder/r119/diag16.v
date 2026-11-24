(* r118 diag16: bit-level dump of the copy-reference beta arm (lccopyb) and of the beta-lead test *)
Section D16.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Context (Σ : global_declarations) (kn tg : kername) (md : mutual_inductive_body).

Fixpoint ric (loc : nat -> term -> bool) (o : nat) (Γ : context) (rs : list term) (Δ : context) : string :=
  match rs, Δ with
  | [], [] => " END"
  | t :: rs, d :: Δ =>
    match t with
    | tRel r =>
      " IDX[r=" ^ string_of_nat r ^ " nolet " ^ b01 (negb (isSome d.(decl_body))) ^ " loc " ^ b01 (loc r d.(decl_type)) ^ " o<=r " ^ b01 (o <=? r)
      ^ " at " ^ match nth_error Γ (r - o) with
                 | Some d' => b01 (d.(decl_type) == lift0 (S r) d'.(decl_type)) ^ " G=" ^ string_of_term (lift0 (S r) d'.(decl_type))
                 | None => "none" end
      ^ " EXP=" ^ string_of_term d.(decl_type) ^ "]" ^ ric loc o Γ rs (subst_telescope [tRel r] 0 Δ)
    | _ => " IDX[notrel " ^ string_of_term t ^ "]"
    end
  | _, _ => " LENGTH[" ^ string_of_nat #|rs| ^ "," ^ string_of_nat #|Δ| ^ "]"
  end.

Definition rli (ue : option LevelSet.t) (mtc : mutual_inductive_body) (caps : list nested_binder) (loc : nat -> term -> bool) (o : nat) (t : term) (s : sort) : string :=
  match t with
  | tInd ind u pars =>
    let np := #|md.(ind_params)| in
    "LEAF[nb=" ^ string_of_nat #|md.(ind_bodies)| ^ " np=" ^ string_of_nat np ^ " ncaps=" ^ string_of_nat #|caps| ^ " o=" ^ string_of_nat o
    ^ " i=" ^ string_of_nat ind.(inductive_ind)
    ^ " mind " ^ b01 (ind.(inductive_mind) == tg) ^ " inst " ^ b01 (u == mvp_instance md) ^ " copy " ^ b01 (#|md.(ind_bodies)| <=? ind.(inductive_ind))
    ^ " ufree " ^ b01 (mvp_ufreeb ue (tSort s))
    ^ match nth_error mtc.(ind_bodies) ind.(inductive_ind) with
      | Some b => let rs := skipn np pars in
         " sort " ^ b01 (b.(ind_sort) == s) ^ " bsort=" ^ string_of_sort b.(ind_sort)
         ^ " pars " ^ b01 (pars == mvp_params_at np (o + #|caps|) ++ rs) ^ " nidx=" ^ string_of_nat #|b.(ind_indices)| ^ " nrs=" ^ string_of_nat #|rs|
         ^ ric loc o (md.(ind_params) ,,, nested_binders_context caps) rs
             (subst_telescope (List.rev (mvp_params_at np (o + #|caps|))) 0 (List.rev (subst_instance (mvp_instance md) b.(ind_indices))))
      | None => " NOBODY nmt=" ^ string_of_nat #|mtc.(ind_bodies)| end ^ "]"
  | _ => "LEAF[notind]"
  end.

Fixpoint rlc (ue : option LevelSet.t) (mtc : mutual_inductive_body) (caps : list nested_binder) (o : nat) (X : term) (s : sort) : string :=
  match X with
  | tProd na s1 s2 B T =>
    "P[" ^ b01 (closedu 0 B) ^ b01 (mvp_ufreeb ue B) ^ b01 (closedn 0 B) ^ b01 (mvp_check (lookup_global Σ) mvp_mono_inst [] B (tSort s1))
    ^ b01 (relevance_of_sort s1 == na.(binder_relevance)) ^ b01 (s == Sort.sort_of_product s1 s2) ^ "]" ^ rlc ue mtc caps (S o) T s2
  | tApp _ _ _ _ _ _ _ =>
    match mvp_beta_leaf tg X with
    | Some t' => rli ue mtc caps (mvp_loc_argb tg (mvp_args X)) o t' s
       ^ " ARGS=" ^ String.concat " ; " (map (fun a => string_of_term a.2 ^ " : " ^ string_of_term a.1.2) (mvp_args X))
    | None => "noleaf"
    end
  | _ => "X[shape]"
  end.

Fixpoint bcf (b : mvp_bshared) (k : mvp_key) (ue : option LevelSet.t) (cn : string) (q : nat) (T : context) : list string :=
  match T with
  | [] => []
  | dc :: T' =>
    let caps := mvp_bcaps b.(bsh_T) k in
    let X := mvp_beta_spec k q dc.(decl_type) in
    let s := subst_instance k.1.2 dc.(decl_sort) in
    (if mvp_is_betab tg k q dc then
       [cn ^ " field " ^ string_of_nat q ^ " src=" ^ (match mvp_beta_src tg X with Some b0 => string_of_sort b0 | None => "-" end)
          ^ " s=" ^ string_of_sort s
          ^ " OLD: " ^ rlc ue b.(bsh_sh).(msh_mt) caps q X s;
        cn ^ " field " ^ string_of_nat q ^ " BORN: " ^ rlc ue b.(bsh_mt) caps q X s]
     else []) ++ bcf b k ue cn (S q) T'
  end.

Definition bc16 (b : mvp_bshared) (i : nat) : list string :=
  match nth_error (mvp_bkeys b.(bsh_T)) i with
  | Some k => match mvp_container Σ k with
    | Some cmd => let ue := kue Σ tg md b k cmd in
      ("nmt_old=" ^ string_of_nat #|b.(bsh_sh).(msh_mt).(ind_bodies)| ^ " nmt_born=" ^ string_of_nat #|b.(bsh_mt).(ind_bodies)|) ::
      concat (map (fun bc => concat (map (fun c => bcf b k ue c.(cstr_name) 0 (List.rev c.(cstr_args))) bc.(ind_ctors))) cmd.(ind_bodies))
    | None => ["no container"] end
  | None => ["no key"] end.

Definition l8 := mvp_cv_or (mvp_copy_cvy Σ) (mvp_copy_dv8 Σ).
Definition bld (b : mvp_bshared) (i : nat) : list string :=
  match nth_error (mvp_bkeys b.(bsh_T)) i with
  | Some k => match mvp_container Σ k with
    | Some cmd =>
      ("index_free " ^ b01 (mvp_cmd_index_freeb cmd) ^ " no_beta " ^ b01 (mvp_ctors_allb cmd (mvp_no_betab tg k 0))
        ^ " blead_okb " ^ b01 (mvp_blead_okb Σ tg k cmd) ^ " blead_cvb " ^ b01 (mvp_blead_cvb Σ tg k cmd)
        ^ " blead_cvyb " ^ b01 (mvp_blead_cvyb Σ tg k cmd)) ::
      concat (map (fun bc => map (fun c =>
        let g := mvp_blead tg k 0 (List.rev c.(cstr_args)) in
        c.(cstr_name) ^ " nargs=" ^ string_of_nat #|c.(cstr_args)| ^ " blead=" ^ string_of_nat g
        ^ " d2 " ^ b01 (mvp_lead_ctorb_at_g (mvp_lead_cvic (mvp_copy_cvy Σ) Σ) k.1.1 cmd g bc c)
        ^ " d8 " ^ b01 (mvp_lead_ctorb_at_g (mvp_lead_cvic l8 Σ) k.1.1 cmd g bc c)) bc.(ind_ctors)) cmd.(ind_bodies))
    | None => ["no container"] end
  | None => ["no key"] end.
End D16.
Definition bc16u (P : PT) (i : nat) (u : sort -> sort -> bool) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @bc16 (orcu u) ft ft2 d' tg md2 b i.
Definition bldu (P : PT) (i : nat) (u : sort -> sort -> bool) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @bld (orcu u) d' tg b i.
