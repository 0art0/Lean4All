(* run 115: entry keys and the first failing sub-check of mvp_args_capb_n13 per entry.
   r11 = index of the first arg failing against the uninstantiated parameter (999 = none);
   dgo = i*10+c for the dependent pass (c: 1 is_assumption, 2 dtype_wb, 3 ddeps_okb, 4 arg; 999 = ok, 998 = length);
   tel = mvp_cap_tel_wb. *)
Section Ks.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Context (Σ : global_declarations) (kn tg : kername) (md : mutual_inductive_body).
Fixpoint r11i (ue : option LevelSet.t) mt caps ui (i : nat) (args : list term) (ps : context) : nat :=
  match args, ps with
  | a :: args, p :: ps => if mvp_arg_capb_n13 ue Σ kn tg md mt caps ui a p then r11i ue mt caps ui (S i) args ps else i
  | [], [] => 999
  | _, _ => 998 end.
Fixpoint dgoi (ue : option LevelSet.t) mt caps ui prev safe (i : nat) (args : list term) (ps : context) : nat :=
  match args, ps with
  | [], [] => 999
  | a :: args, p :: ps =>
    let p' := mvp_inst_decl ui prev p in
    if negb (is_assumption p) then i * 10 + 1 else
    if negb (mvp_dtype_wb ue Σ mvp_nx p'.(decl_type)) then i * 10 + 2 else
    if negb (mvp_ddeps_okb safe (subst_instance ui p.(decl_type))) then i * 10 + 3 else
    if negb (mvp_arg_capb_n13 ue Σ kn tg md mt caps ui a p') then i * 10 + 4 else
    dgoi ue mt caps ui (a :: prev) (mvp_dsafe_argb ue Σ ui a p' :: safe) (S i) args ps
  | _, _ => 998 end.
Definition keys8 (md0 : mutual_inductive_body) (b : mvp_bshared) : list (nat * (string * (nat * (nat * (nat * bool))))) :=
  let T := bsh_T b in let Le := Some (mvp_tab_levels_e Σ md0 md T) in
  map (fun e : nat * (mvp_key * list nested_binder) =>
    let k := e.2.1 in let caps := e.2.2 in
    (e.1, (string_of_kername k.1.1,
      match mvp_container Σ k with
      | Some cmd => let ps := List.rev cmd.(ind_params) in
          (#|k.2|, (r11i Le b.(bsh_mt) caps k.1.2 0 k.2 ps, (dgoi Le b.(bsh_mt) caps k.1.2 [] [] 0 k.2 ps, mvp_cap_tel_wb Le Σ mvp_wx caps)))
      | None => (0, (997, (997, false))) end))) (idx T).
End Ks.
Definition keysu (P : PT) (u : sort -> sort -> bool) :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @keys8 (orcu u) d' kn tg md2 md' b.
