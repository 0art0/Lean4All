From MetaRocq.SetModel Require Import NestedMvpBornOrigCv NestedMvpCompileIx NestedMvpILead.
(* run 135 probe a: D134-1 (indexed check at mvp_late_cv3) and D134-2 (orig_orderb3 diagnosis) *)
Definition ccode3 {orc : mvp_orc} (Σ : global_declarations) (kn : kername) (md : mutual_inductive_body) (b : one_inductive_body) (c : constructor_body) : nat :=
  if #|c.(cstr_args)| <=? mvp_first_occ Σ kn (List.rev c.(cstr_args)) then 2 else
  if mvp_res_inst_cvib (mvp_late_cv3 Σ kn md) Σ kn md b c then 1 else 0.
Definition diag3 {orc : mvp_orc} (Σ : global_declarations) (kn tg : kername) (md : mutual_inductive_body) :=
  (mvp_indexed_cvb (mvp_late_cv3 Σ kn md) Σ kn tg md,
   map (fun b => if is_nil b.(ind_indices) then [] else map (ccode3 Σ kn md b) b.(ind_ctors)) md.(ind_bodies)).
Fixpoint latef {orc : mvp_orc} (cv : context -> Sort.t -> term -> term -> bool) Σ kn target md (Γg : context) g q (T : context) : list nat :=
  match T with
  | [] => []
  | d :: T => (if q <? g then [] else if isSome (mvp_occurrence Σ kn target md g q d.(decl_type)) then []
               else if mvp_late_fieldb_d mvp_dx cv Σ kn md Γg g q d then [] else [q])
              ++ latef cv Σ kn target md Γg g (S q) T end.
Fixpoint leadf {orc : mvp_orc} (cv : context -> Sort.t -> term -> term -> bool) Σ kn target md (Γ : context) g q (T : context) : list nat :=
  match T with
  | [] => []
  | d :: T => (match mvp_occurrence Σ kn target md g q d.(decl_type) with
    | Some ik => if mvp_orig_inst_cvb cv Σ kn md Γ (q - g) ik.2 d.(decl_type) then [] else [q]
    | None => [] end) ++ leadf cv Σ kn target md Γ g (S q) T end.
Definition diag8 {orc : mvp_orc} (Σ : global_declarations) (kn tg : kername) (md : mutual_inductive_body) :=
  (mvp_late_okb_d mvp_dx (mvp_late_cv3 Σ kn md) Σ kn tg md,
   mvp_orig_lead_dvb mvp_dx (mvp_late_cve mvp_ex Σ kn md) (mvp_gate_cv Σ kn md) Σ kn tg md,
   flat_map (fun b => flat_map (fun p => let c := p.2 in let T := List.rev c.(cstr_args) in let g := mvp_first_occ Σ kn T in
     let Γg := md.(ind_params) ,,, List.rev (firstn g T) in
     let l1 := latef (mvp_late_cv3 Σ kn md) Σ kn tg md Γg g 0 T in
     let l2 := (if mvp_dx then leadf (mvp_late_cve mvp_ex Σ kn md) Σ kn tg md Γg g 0 T else leadf (mvp_gate_cv Σ kn md) Σ kn tg md Γg g 0 T) in
     if is_nil l1 then if is_nil l2 then [] else [(p.1, c.(cstr_name), g, l1, l2)] else [(p.1, c.(cstr_name), g, l1, l2)])
     (idx b.(ind_ctors))) md.(ind_bodies)).
Definition chka (P : option PT) := match P with
 | Some (d', tg, md2, ft, ft2, b, md') => Some (@diag3 orc_c d' kn tg md2)
 | None => None end.
Time Eval vm_compute in chka P134.
Definition chkb (P : option PT) := match P with
 | Some (d', tg, md2, ft, ft2, b, md') => Some (@diag8 orc_c d' kn tg md2)
 | None => None end.
Time Eval vm_compute in chkb P134.
