From MetaRocq.SetModel Require Import NestedMvpCompileIx NestedMvpILead.
Definition instk {orc : mvp_orc} (Σ : global_declarations) (kn : kername) (md : mutual_inductive_body) (b : one_inductive_body) (c : constructor_body) (g : nat) : bool :=
  let T := List.rev c.(cstr_args) in
  mvp_inst_check_cvi (mvp_ext_lookup Σ kn md) mvp_poly_inst (if mvp_rx then mvp_late_cve mvp_ex Σ kn md else mvp_gate_cv Σ kn md)
    (md.(ind_params) ,,, List.rev (firstn g T))
    (map (mvp_lower (#|T| - g)) c.(cstr_indices)) (List.rev (lift_context g 0 b.(ind_indices))).
Definition d1 {orc : mvp_orc} (Σ : global_declarations) (kn : kername) (md : mutual_inductive_body) (b : one_inductive_body) (c : constructor_body) :=
  let T := List.rev c.(cstr_args) in let g := mvp_first_occ Σ kn T in let gi := mvp_first_occ_ix_from Σ kn 0 T in
  (#|T|, g, gi, forallb (mvp_lower_okb (#|T| - g)) c.(cstr_indices), if forallb (mvp_lower_okb (#|T| - g)) c.(cstr_indices) then instk Σ kn md b c g else false,
   forallb (mvp_lower_okb (#|T| - gi)) c.(cstr_indices), if forallb (mvp_lower_okb (#|T| - gi)) c.(cstr_indices) then instk Σ kn md b c gi else false,
   #|c.(cstr_indices)|).
Definition chkd (P : option PT) := match P with
 | Some (d', tg, md2, ft, ft2, b, md') => match md2.(ind_bodies) with
    | bb :: _ => Some (map (fun i => match nth_error bb.(ind_ctors) i with Some c => Some (c.(cstr_name), @d1 orc_c d' kn md2 bb c) | None => None end) [4;12;14;15;16])
    | [] => None end
 | None => None end.
Time Eval vm_compute in chkd P134.
