(* run 119: why does the projection arm of [mvp_infer_cvp] fail (entries 15 / 18, conv_quot_lift / conv_quot_ind) *)
From MetaRocq.SetModel Require Import NestedMvpInferP NestedMvpLateG NestedMvpBornLeadGx NestedMvpBornLp.
Section D21.
Context {orc : mvp_orc} (Σ : global_declarations).
Definition c21 := mvp_copy_cvy8 Σ.
Definition infp21 Γ t := mvp_infer_cvp (lookup_global Σ) mvp_poly_inst c21 Γ t.
Fixpoint fpj (t : term) : list term :=
  match t with
  | tProj _ _ _ _ _ => [t]
  | tApp _ _ _ _ _ u v => fpj u ++ fpj v
  | tConstruct _ _ _ args => List.concat (List.map fpj args)
  | tInd _ _ args => List.concat (List.map fpj args)
  | _ => []
  end.
Definition pjd (Γ : context) (t : term) : string :=
  match t with
  | tProj p u args s c =>
    "PROJ npars=" ^ string_of_nat p.(proj_npars) ^ " arg=" ^ string_of_nat p.(proj_arg) ^ " #args=" ^ string_of_nat #|args|
    ^ " args=[" ^ String.concat " ; " (map string_of_term args) ^ "] s=" ^ string_of_sort s ^ " c=" ^ string_of_term c ^
    match lookup_global Σ p.(proj_ind).(inductive_mind) with
    | Some (InductiveDecl mdecl) =>
      match nth_error mdecl.(ind_bodies) p.(proj_ind).(inductive_ind) with
      | Some idecl =>
        " nctors=" ^ string_of_nat #|idecl.(ind_ctors)| ^ " nprojs=" ^ string_of_nat #|idecl.(ind_projs)| ^
        match nth_error idecl.(ind_ctors) 0, nth_error idecl.(ind_projs) p.(proj_arg), infp21 Γ c with
        | Some cdecl, Some pdecl, Some Tc =>
          " Tc=" ^ string_of_term Tc
          ^ " npars_eq=" ^ b01 (mdecl.(ind_npars) == p.(proj_npars))
          ^ " nargs_eq=" ^ b01 (#|args| == mdecl.(ind_npars))
          ^ " sort_eq=" ^ b01 (s == subst_instance_sort u pdecl.(proj_sort)) ^ " (proj_sort=" ^ string_of_sort (subst_instance_sort u pdecl.(proj_sort)) ^ ")"
          ^ " Tc_eq=" ^ b01 (Tc == tInd p.(proj_ind) u args)
          ^ " oki=" ^ b01 (mvp_poly_inst mdecl.(ind_universes) u)
          ^ " tele=" ^ b01 (mvp_inst_loop (infp21 Γ) (mvp_cmp_cv c21 Γ) args (List.rev (ind_telescope mdecl idecl u)))
          ^ " cv=" ^ b01 (c21 Γ (subst_instance_sort u idecl.(ind_sort)) Tc (tInd p.(proj_ind) u args))
          ^ " isort=" ^ string_of_sort (subst_instance_sort u idecl.(ind_sort))
          ^ " pars=" ^ b01 (mvp_inst_loop (infp21 Γ) (mvp_cmp_cv c21 Γ) args (List.rev (subst_instance u mdecl.(ind_params))))
          ^ " partypes=[" ^ String.concat " ; " (map (fun d => string_of_term d.(decl_type)) (List.rev (subst_instance u mdecl.(ind_params)))) ^ "]"
          ^ " arginf=[" ^ String.concat " ; " (map (fun a => sot (infp21 Γ a)) args) ^ "]"
        | None, _, _ => " no ctor 0"
        | _, None, _ => " no proj body"
        | _, _, None => " c does not infer"
        end
      | None => " no body"
      end
    | _ => " no decl"
    end
  | _ => "not a projection"
  end.
Definition pj9 (b : mvp_bshared) (e : nat) : list string :=
  match nth_error (mvp_bkeys b.(bsh_T)) e with
  | Some k => match mvp_container Σ k with
    | Some cmd => let C := k.1.1 in
       concat (map (fun bc => concat (map (fun c =>
         let A := List.rev c.(cstr_args) in
         let g := mvp_lead C A in
         let Γ := cmd.(ind_params) ,,, List.rev (firstn g A) in
         let q := #|A| - g in
         if forallb (mvp_lower_okb q) c.(cstr_indices) then
           map (fun t => c.(cstr_name) ^ " " ^ pjd Γ t) (concat (map (fun t => fpj (mvp_lower q t)) c.(cstr_indices)))
         else []) bc.(ind_ctors))) cmd.(ind_bodies))
    | None => ["no container"] end
  | None => ["no entry"] end.
End D21.
Definition pj9u (P : PT) (i : nat) (u : sort -> sort -> bool) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @pj9 (orcu u) d' b i.
