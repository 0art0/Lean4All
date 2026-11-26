(* r131: the A3 side check mvp_np_recheckb (theory definition) on the block md (= md' under APR=1, TOPC=1) *)
From MetaRocq.SetModel Require NestedMvpNonUniformCheck.
Import NestedMvpNonUniformCheck.
Definition b36 (b : bool) : string := if b then "1" else "0".
Fixpoint telfail36 {o : mvp_orc} lk cv (Γ : context) (l : list context_decl) (i : nat) : string :=
  match l with
  | [] => "ok"
  | d :: l' => if mvp_np_declb lk cv Γ d then telfail36 lk cv (Γ ,, d) l' (S i) else ("fail@" ^ string_of_nat i)
  end.
Definition rck36 {o : mvp_orc} (D : global_declarations) (kn : kername) (m : mutual_inductive_body) : list string :=
  let lk := mvp_np_lk D kn m in let cv := mvp_np_cv D kn m in
  ("recheck=" ^ b36 (mvp_np_recheckb D kn m) ^ " npars=" ^ string_of_nat m.(ind_npars) ^ " nparsrec=" ^ string_of_nat m.(ind_npars_rec)
     ^ " nparams=" ^ string_of_nat #|m.(ind_params)|) ::
  flat_map (fun b : one_inductive_body =>
    map (fun c : constructor_body =>
      let Γ := m.(ind_params) ,,, c.(cstr_args) in
      let Δ := lift_context #|c.(cstr_args)| 0 b.(ind_indices) in
      c.(cstr_name) ^ " ok=" ^ b36 (mvp_np_ctorb lk cv m.(ind_params) b c) ^ " nargs=" ^ string_of_nat #|c.(cstr_args)|
        ^ " args=" ^ telfail36 lk cv m.(ind_params) (List.rev c.(cstr_args)) 0
        ^ " idxtel=" ^ telfail36 lk cv Γ (List.rev Δ) 0
        ^ " inst=" ^ b36 (mvp_inst_loop (mvp_infer_cva lk mvp_poly_inst cv Γ) (mvp_cmp_cv cv Γ) c.(cstr_indices) (List.rev Δ)))
    b.(ind_ctors)) m.(ind_bodies).
Definition rck36u (u : sort -> sort -> bool) : list string := @rck36 (orcu u) rest kn md.
(* the same check with the gate oracle mode flags of orc_f (no table) *)
Definition rck36f (_ : unit) : list string := @rck36 orc_f rest kn md.
