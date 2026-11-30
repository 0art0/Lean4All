(* run 114: first failing sub-check of the per-entry copy cap at Le (n12 args). *)
Section Cf.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Context (Σ : global_declarations) (kn tg : kername) (md : mutual_inductive_body).
Definition cfa12 (ue : option LevelSet.t) T k cmd mt caps : nat :=
  if negb (closedu_instance 0 k.1.2) then 1 else
  if negb (mvp_args_capb_n12 ue Σ kn tg md mt caps k cmd) then 2 else
  if negb (mvp_rec_ctors_okb_n3 true Σ tg md T k caps cmd) then 3 else
  if negb (mvp_ctors_allb cmd (mvp_rec_sorts_okb k.1.1 cmd 0)) then 4 else
  if negb (mvp_lead_yb mvp_yx Σ k.1.1 cmd) then 5 else
  if negb (mvp_copy_indices_wb mvp_wx (mvp_copy_cv Σ) ue Σ k cmd) then 6 else
  if mvp_container_capb_atl_g true Σ tg md (mvp_acb_n12 Σ kn tg md) T ue k cmd mt caps then 0 else 7.
Definition cff12 (md0 : mutual_inductive_body) (b : mvp_bshared) : list (nat * (nat * nat)) :=
  let T := bsh_T b in let Le := mvp_tab_levels_e Σ md0 md T in
  flat_map (fun e : nat * (mvp_key * list nested_binder) => match mvp_container Σ e.2.1 with
    | Some cmd => let a := cfa12 None T e.2.1 cmd b.(bsh_mt) e.2.2 in let c := cfa12 (Some Le) T e.2.1 cmd b.(bsh_mt) e.2.2 in
        if (a =? 0) || (c =? 0) then [] else [(e.1, (a, c))]
    | None => [] end) (idx T).
End Cf.
Definition cffu (P : PT) (u : sort -> sort -> bool) :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @cff12 (orcu u) ft ft2 d' kn tg md2 md' b.
