(* run 116: which conjunct of mvp_ru / mvp_cv_rup fails (mirror of NestedMvpConvRup.v, strings only). *)
Section Ru.
Context (lk : kername -> option global_decl) {orc : mvp_orc}.
Definition b01 (x : bool) : string := if x then "1" else "0".
Definition sot (o : option term) : string := match o with Some T => string_of_term T | None => "-" end.
Fixpoint rud (a : term) (Γ : context) (sa sb : Sort.t) (b : term) {struct a} : string :=
  if mvp_ru_refl lk mvp_poly_inst Γ sa sb a b then "REFL" else
  match a with
  | tInd i u args =>
    match b with
    | tInd i' u' args' =>
    match lk i.(inductive_mind) with
    | Some (InductiveDecl mdecl) =>
      match nth_error mdecl.(ind_bodies) i.(inductive_ind), mdecl.(ind_variance) with
      | Some idecl, Some v =>
        let mids := map2 (mvp_rup_mid lk mvp_poly_inst Γ) args args' in
        "IND[" ^ string_of_kername i.(inductive_mind) ^ " i " ^ b01 (i == i')
        ^ " sa " ^ b01 (sa == subst_instance_sort u idecl.(ind_sort))
        ^ " sb " ^ b01 (sb == subst_instance_sort u' idecl.(ind_sort))
        ^ " mov " ^ b01 (ind_movable i mdecl idecl) ^ " var " ^ b01 (mvp_varb v u u')
        ^ " shape " ^ b01 (forallb2 mvp_up_shapeb args mids) ^ " upb " ^ b01 (mvp_upb sa sb)
        ^ " chkA " ^ b01 (mvp_check_app lk mvp_poly_inst Γ (tInd i u args) (tSort sa))
        ^ " chkM " ^ b01 (mvp_check_app lk mvp_poly_inst Γ (tInd i u' mids) (tSort sb))
        ^ " sa=" ^ string_of_sort sa ^ " sb=" ^ string_of_sort sb
        ^ " su=" ^ string_of_sort (subst_instance_sort u idecl.(ind_sort))
        ^ " su'=" ^ string_of_sort (subst_instance_sort u' idecl.(ind_sort))
        ^ " infM=" ^ sot (mvp_infer_app lk mvp_poly_inst Γ (tInd i u' mids))
        ^ (fix go (l l' : list term) (Δ : context) (n : nat) {struct l} : string :=
            match l, l', Δ with
            | [], [], [] => " ARGSOK"
            | a0 :: l, a' :: l', d :: Δ =>
               let m := mvp_rup_mid lk mvp_poly_inst Γ a0 a' in
               " ARG" ^ string_of_nat n ^ "{" ^
               (if m == a' then "same chk " ^ b01 (mvp_check_app lk mvp_poly_inst Γ m d.(decl_type))
                   ^ " inf=" ^ sot (mvp_infer_app lk mvp_poly_inst Γ m) ^ " exp=" ^ string_of_term d.(decl_type)
                else match m with
                  | tUp x y a1 => "up a1 " ^ b01 (a1 == a0) ^ " ty " ^ b01 (d.(decl_type) == tSort y) ^ " y=" ^ string_of_sort y
                      ^ " exp=" ^ string_of_term d.(decl_type) ^ " " ^ rud a0 Γ x y a'
                  | _ => "nomid infa=" ^ sot (mvp_infer_app lk mvp_poly_inst Γ a0) ^ " infa'=" ^ sot (mvp_infer_app lk mvp_poly_inst Γ a')
                      ^ " a'=" ^ string_of_term a' end) ^ "}" ^ go l l' (subst_telescope [m] 0 Δ) (S n)
            | _, _, _ => " ARGSLEN" end) args args' (List.rev (ind_telescope mdecl idecl u')) 0 ^ "]"
      | _, _ => "NOVAR " ^ string_of_kername i.(inductive_mind)
      end
    | _ => "NOLK"
    end
    | _ => "BNOTIND b=" ^ string_of_term b
    end
  | _ => "ANOTIND a=" ^ string_of_term a ^ " b=" ^ string_of_term b
  end.
Definition rupd (Γ : context) (s : Sort.t) (T B : term) : string :=
  match mvp_infer_app lk mvp_poly_inst Γ T with
  | Some (tSort sT) => "RUP upb " ^ b01 (mvp_upb sT s) ^ " sT=" ^ string_of_sort sT ^ " s=" ^ string_of_sort s ^ " " ^ rud T Γ sT s B
  | _ => "RUP noinf"
  end.
End Ru.
