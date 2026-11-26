From MetaRocq.SetModel Require Import NestedMvpCompileIx NestedMvpILead NestedMvpBornGxS NestedMvpConvD10 NestedMvpConvRup3 NestedMvpBornOrigCv.
Definition instw {orc : mvp_orc} (cv : context -> Sort.t -> term -> term -> bool) (Σ : global_declarations) (kn : kername) (md : mutual_inductive_body) (b : one_inductive_body) (c : constructor_body) : bool :=
  let T := List.rev c.(cstr_args) in let g := mvp_first_occ Σ kn T in
  mvp_inst_check_cvi (mvp_ext_lookup Σ kn md) mvp_poly_inst cv
    (md.(ind_params) ,,, List.rev (firstn g T))
    (map (mvp_lower (#|T| - g)) c.(cstr_indices)) (List.rev (lift_context g 0 b.(ind_indices))).
Definition d5 {orc : mvp_orc} (Σ : global_declarations) (kn : kername) (md : mutual_inductive_body) (b : one_inductive_body) (c : constructor_body) :=
  let L := mvp_late_cve mvp_ex Σ kn md in
  (instw (mvp_cv_or L (mvp_cv_d10 (mvp_ext_lookup Σ kn md) mvp_poly_inst Σ)) Σ kn md b c,
   instw (mvp_cv_or L (mvp_cv_rupd3 (mvp_ext_lookup Σ kn md) mvp_poly_inst)) Σ kn md b c,
   instw (mvp_late_cv3 Σ kn md) Σ kn md b c).
Definition chke (P : option PT) := match P with
 | Some (d', tg, md2, ft, ft2, b, md') => match md2.(ind_bodies) with
    | bb :: _ => Some (map (fun i => match nth_error bb.(ind_ctors) i with Some c => Some (c.(cstr_name), @d5 orc_c d' kn md2 bb c) | None => None end) [14;15])
    | [] => None end
 | None => None end.
Time Eval vm_compute in chke P134.
