(* run 116: the index context of a copy (cap code 6) and the capture binders under the dv8 oracle. *)
From MetaRocq.SetModel Require Import NestedMvpILead NestedMvpCvLead.
Section T4.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Context (Σ : global_declarations) (kn tg : kername) (md : mutual_inductive_body).
Fixpoint ixd (cv : context -> Sort.t -> term -> term -> bool) (Δ : context) : list string :=
  match Δ with
  | [] => []
  | d :: Δ' =>
    ixd cv Δ' ++ ["IX " ^ string_of_nat #|Δ'| ^ " sort=" ^ string_of_sort d.(decl_sort)
      ^ " infer_cv=" ^ sot (mvp_infer_cv (lookup_global Σ) mvp_poly_inst cv ([] ,,, Δ') d.(decl_type))
      ^ " infer_cv8=" ^ sot (mvp_infer_cv (lookup_global Σ) mvp_poly_inst (mvp_copy_dv8 Σ) ([] ,,, Δ') d.(decl_type))
      ^ " infer_cva8=" ^ sot (mvp_infer_cva (lookup_global Σ) mvp_poly_inst (mvp_copy_dv8 Σ) ([] ,,, Δ') d.(decl_type))
      ^ " type=" ^ string_of_term d.(decl_type)]
  end.
Definition t4 (md0 : mutual_inductive_body) (b : mvp_bshared) (only : list nat) : list (nat * list string) :=
  let T := bsh_T b in let L := mvp_tab_levels_e Σ md0 md T in let Le := Some L in
  flat_map (fun e : nat * (mvp_key * list nested_binder) =>
    if existsb (Nat.eqb e.1) only then
    let k := e.2.1 in let caps := e.2.2 in
    match mvp_container Σ k with
    | Some cmd => [(e.1,
        flat_map (fun bc => ("BODY ix_wb " ^ b01 (mvp_copy_ix_wb mvp_wx (mvp_copy_cv Σ) Le Σ k bc)
           ^ " ix_cvb " ^ b01 (mvp_copy_ix_cvb (mvp_copy_cv Σ) Le Σ k bc)
           ^ " levels_wb " ^ b01 (forallb (fun d => mvp_levels_wb L d.(decl_type)) (mvp_key_indices k bc))
           ^ " ctx_cv " ^ b01 (mvp_ctx_check_cv (lookup_global Σ) mvp_poly_inst (mvp_copy_cv Σ) [] (mvp_key_indices k bc))
           ^ " ctx_cv8 " ^ b01 (mvp_ctx_check_cv (lookup_global Σ) mvp_poly_inst (mvp_copy_dv8 Σ) [] (mvp_key_indices k bc)))
           :: ixd (mvp_copy_cv Σ) (mvp_key_indices k bc)) cmd.(ind_bodies)
        ++ map (fun x : nat * nested_binder => "CAP8 " ^ string_of_nat x.1 ^ " sort=" ^ string_of_sort x.2.(nb_sort)
              ^ " infer_cva8=" ^ sot (mvp_infer_cva (lookup_global Σ) mvp_poly_inst (mvp_copy_dv8 Σ) [] x.2.(nb_type))
              ^ " cvia8 " ^ b01 (mvp_check_cvia (lookup_global Σ) mvp_poly_inst (mvp_copy_dv8 Σ) [] (Sort.super x.2.(nb_sort))
                                   x.2.(nb_type) (tSort x.2.(nb_sort)))) (idx caps))]
    | None => [] end else []) (idx T).
End T4.
Definition t4u (P : PT) (only : list nat) (u : sort -> sort -> bool) :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @t4 (orcu u) d' md2 md' b only.
