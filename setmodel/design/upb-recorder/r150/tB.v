Definition b := mvp_bshare_bixk_n3_ix (orc := orc_c) true D kn tg md2.
Definition isall2 (k : mvp_key) := k.1.1.2 == "All2".
Time Eval vm_compute in map (fun k => k.2) (filter isall2 (mvp_bkeys b.(bsh_T))).
Fixpoint hasall2 (t : term) : bool := match t with
  | tInd i _ args => (i.(inductive_mind).2 == "All2") || existsb hasall2 args
  | tProd _ _ _ A B => hasall2 A || hasall2 B
  | tUp _ _ A => hasall2 A
  | tApp _ _ _ _ _ f a => hasall2 f || hasall2 a
  | tLambda _ _ _ _ _ b => hasall2 b
  | _ => false end.
Time Eval vm_compute in concat (map (fun bd => flat_map (fun c => flat_map (fun p => if hasall2 p.2.(decl_type) then [(c.(cstr_name), p.1, p.2.(decl_type))] else []) (idx (List.rev c.(cstr_args)))) bd.(ind_ctors)) md2.(ind_bodies)).
End P.
