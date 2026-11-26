Definition ctor_code {orc : mvp_orc} (Σ : global_declarations) (kn : kername) (md : mutual_inductive_body) (b : one_inductive_body) (c : constructor_body) : nat :=
  if #|c.(cstr_args)| <=? mvp_first_occ Σ kn (List.rev c.(cstr_args)) then 2 else
  if (if mvp_rx then mvp_res_inst_cvib (mvp_late_cve mvp_ex Σ kn md) Σ kn md b c else mvp_res_inst_cvib (mvp_gate_cv Σ kn md) Σ kn md b c) then 1 else 0.
Definition diag {orc : mvp_orc} (Σ : global_declarations) (kn tg : kername) (md : mutual_inductive_body) :=
  map (fun b => (forallb is_assumption b.(ind_indices), forallb (mvp_cindices_retainedb kn tg #|md.(ind_params)|) b.(ind_ctors),
     is_nil b.(ind_indices), if is_nil b.(ind_indices) then [] else map (ctor_code Σ kn md b) b.(ind_ctors))) md.(ind_bodies).
Definition chkc (P : option PT) := match P with
 | Some (d', tg, md2, ft, ft2, b, md') => Some (@diag orc_c d' kn tg md2)
 | None => None end.
Time Eval vm_compute in chkc P134.
