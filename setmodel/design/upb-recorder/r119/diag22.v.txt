(* run 119, T5: which condition of the nested raise [mvp_cv_rup] (NestedMvpConvRup.v) fails on the index
   instance of the born fields of entries 15 / 18 (conv_Fix 14, conv_CoFix 14, conv_fix_up 6, conv_cofix_up 6) *)
From MetaRocq.SetModel Require Import NestedMvpInferP NestedMvpLateG NestedMvpBornLeadGx NestedMvpBornLp NestedMvpConvRup.
Section D22.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Context (Σ : global_declarations) (kn tg : kername) (md : mutual_inductive_body).
Let lk := lookup_global Σ.
Let oki := mvp_poly_inst.
Definition c22 := mvp_copy_cvy8 Σ.
Definition infp22 Γ t := mvp_infer_cvp lk oki c22 Γ t.
Definition srt22 (o : option term) : string := match o with Some (tSort s) => string_of_sort s | Some t => "notsort:" ^ string_of_term t | None => "-" end.
Fixpoint rud22 (n : nat) (a : term) (Γ : context) (sa sb : Sort.t) (b : term) : list string :=
  let pre := "RU ru=" ^ b01 (mvp_ru lk oki a Γ sa sb b) ^ " refl=" ^ b01 (mvp_ru_refl lk oki Γ sa sb a b)
     ^ " sa=" ^ string_of_sort sa ^ " sb=" ^ string_of_sort sb ^ " a=" ^ string_of_term a ^ " b=" ^ string_of_term b in
  match n with
  | 0 => [pre ^ " (fuel)"]
  | S n =>
    match a, b with
    | tInd i u args, tInd i' u' args' =>
      match lk i.(inductive_mind) with
      | Some (InductiveDecl mdecl) =>
        match nth_error mdecl.(ind_bodies) i.(inductive_ind) with
        | Some idecl =>
          let mids := map2 (mvp_rup_mid lk oki Γ) args args' in
          (pre ^ " IND ieq=" ^ b01 (i == i') ^ " variance=" ^ b01 (isSome mdecl.(ind_variance))
            ^ " sa_eq=" ^ b01 (sa == subst_instance_sort u idecl.(ind_sort)) ^ "[" ^ string_of_sort (subst_instance_sort u idecl.(ind_sort)) ^ "]"
            ^ " sb_eq=" ^ b01 (sb == subst_instance_sort u' idecl.(ind_sort)) ^ "[" ^ string_of_sort (subst_instance_sort u' idecl.(ind_sort)) ^ "]"
            ^ " movable=" ^ b01 (ind_movable i mdecl idecl)
            ^ " varb=" ^ match mdecl.(ind_variance) with Some v => b01 (mvp_varb v u u') | None => "-" end
            ^ " shape=" ^ b01 (forallb2 mvp_up_shapeb args mids) ^ " upb=" ^ b01 (mvp_upb sa sb)
            ^ " chkA=" ^ b01 (mvp_check_app lk oki Γ (tInd i u args) (tSort sa))
            ^ " chkM=" ^ b01 (mvp_check_app lk oki Γ (tInd i u' mids) (tSort sb))
            ^ " MIDS=" ^ String.concat " ; " (map string_of_term mids))
          :: (fix rargs (j : nat) (l l' : list term) (Δ : context) {struct l} : list string :=
               match l, l', Δ with
               | a0 :: l, a' :: l', d :: Δ =>
                 let m := mvp_rup_mid lk oki Γ a0 a' in
                 (("  ARG " ^ string_of_nat j ^ " body=" ^ b01 (isSome d.(decl_body)) ^ " m_eq=" ^ b01 (m == a')
                    ^ " chk=" ^ b01 (mvp_check_app lk oki Γ m d.(decl_type)) ^ " dtype=" ^ string_of_term d.(decl_type)
                    ^ " inf(a0)=" ^ srt22 (mvp_infer_app lk oki Γ a0) ^ " inf(a')=" ^ srt22 (mvp_infer_app lk oki Γ a')
                    ^ match m with
                      | tUp x y a1 => " UP a1eq=" ^ b01 (a1 == a0) ^ " dtype_eq_sort_y=" ^ b01 (d.(decl_type) == tSort y)
                      | _ => " mid-not-up" end)
                  :: (if m == a' then [] else match m with tUp x y a1 => map (fun s => "  " ^ s) (rud22 n a0 Γ x y a') | _ => [] end))
                 ++ rargs (S j) l l' (subst_telescope [m] 0 Δ)
               | [], [], [] => []
               | _, _, _ => ["  ARGS length mismatch"]
               end) 0 args args' (List.rev (ind_telescope mdecl idecl u'))
        | None => [pre ^ " no body"]
        end
      | _ => [pre ^ " no decl"]
      end
    | _, _ => [pre ^ " not Ind/Ind"]
    end
  end.
Definition rupd22 (Γ : context) (s : Sort.t) (T B : term) : list string :=
  ("CV cvy8=" ^ b01 (c22 Γ s T B) ^ " d8=" ^ b01 (mvp_copy_dv8 Σ Γ s T B) ^ " rupd=" ^ b01 (mvp_cv_rupd lk oki Γ s T B)
     ^ " rup=" ^ b01 (mvp_cv_rup lk oki Γ s T B) ^ " inf(T)=" ^ srt22 (mvp_infer_app lk oki Γ T)
     ^ " upb(sT,s)=" ^ match mvp_infer_app lk oki Γ T with Some (tSort sT) => b01 (mvp_upb sT s) | _ => "-" end)
  :: match mvp_infer_app lk oki Γ T with Some (tSort sT) => rud22 4 T Γ sT s B | _ => [] end
  ++ match mvp_dbn lk oki Γ T with
     | Some (T1, U) => ("DBN T1=" ^ string_of_term T1 ^ " U=" ^ string_of_term U ^ " rup(T1)=" ^ b01 (mvp_cv_rup lk oki Γ s T1 B)
          ^ " inf(T1)=" ^ srt22 (mvp_infer_app lk oki Γ T1))
        :: match mvp_infer_app lk oki Γ T1 with Some (tSort sT) => rud22 4 T1 Γ sT s B | _ => [] end
     | None => ["DBN none"] end.
Fixpoint ldi22 (Γ : context) (n : nat) (ts : list term) (Δ : context) : list string :=
  match ts, Δ with
  | [], [] => []
  | t :: ts, d :: Δ =>
    match d.(decl_body), infp22 Γ d.(decl_type) with
    | None, Some (tSort s) =>
      if mvp_check_cvpi lk oki c22 Γ s t d.(decl_type) then ldi22 Γ (S n) ts (subst_telescope [t] 0 Δ)
      else ("pos " ^ string_of_nat n ^ " ARG=" ^ string_of_term t ^ " s=" ^ string_of_sort s) ::
           match infp22 Γ t with Some T => rupd22 Γ s T d.(decl_type) | None => ["does not infer"] end
    | _, _ => ["pos " ^ string_of_nat n ^ " other"]
    end
  | _, _ => ["length mismatch"]
  end.
Definition ru9 (b : mvp_bshared) (i : nat) : list string :=
  let T := bsh_T b in
  let ik := b.(bsh_sh).(msh_ik) in let keys := b.(bsh_sh).(msh_keys) in let no := #|b.(bsh_sh).(msh_origs)| in
  match nth_error (mvp_bkeys T) i with
  | Some k => match mvp_container Σ k with
    | Some cmd => let kc := mvp_bcaps T k in let C := k.1.1 in
      concat (map (fun bc => concat (map (fun c => let Tc := List.rev c.(cstr_args) in
        alf (fun q d => let r := mvp_bixk_at_n2 true Σ tg md T C cmd k kc Tc q d.(decl_type) in
           match r with
           | Some (_, ind', k', idx) =>
             match mvp_bcontainer Σ ind' with
             | Some (_, bc') =>
               let Γ := mvp_bixk_fctx_n3 true Σ tg md ik keys b.(bsh_mt) no T C cmd k kc Tc q in
               let Δ := mvp_bixk_ixtele T k' bc' in
               if mvp_inst_check_cvpi lk oki c22 Γ idx Δ then [] else
               (c.(cstr_name) ^ " field " ^ string_of_nat q) :: map (fun s => "    " ^ s) (ldi22 Γ 0 idx Δ)
             | None => [] end
           | None => [] end) 0 Tc) bc.(ind_ctors))) cmd.(ind_bodies))
    | None => ["no container"] end
  | None => ["no key"] end.
End D22.
Definition ru9u (P : PT) (i : nat) (u : sort -> sort -> bool) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @ru9 (orcu u) ft ft2 d' tg md2 b i.
