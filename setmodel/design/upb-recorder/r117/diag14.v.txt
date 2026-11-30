(* run 117 diag14: the lead restriction of the cap and the per-key allb with the certified oracle d8 instead of the hard-coded d2 ([mvp_copy_cvy]).  DIAG=d8. *)
Section D8.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Context (Σ : global_declarations) (kn tg : kername) (md : mutual_inductive_body).
Definition cvy8 := mvp_cv_or (mvp_copy_cvy Σ) (mvp_copy_dv8 Σ).
(* entries whose lead restriction fails with oracle d2-or-d8 *)
Definition ld8 (b : mvp_bshared) : list nat :=
  fk (fun k : mvp_key => match mvp_container Σ k with
    | Some cmd => if mvp_lead_yb mvp_yx Σ k.1.1 cmd then true else mvp_copy_lead_cvb cvy8 Σ k.1.1 cmd
    | None => true end) (idx (mvp_bkeys b.(bsh_T))).
(* keys whose allb fails with oracle d2-or-d8 *)
Definition al8 (md0 : mutual_inductive_body) (b : mvp_bshared) : list nat :=
  let T := bsh_T b in let Le := mvp_tab_levels_e Σ md0 md T in
  let lk := lookup_global Σ in let oki := mvp_poly_inst in
  let ik := b.(bsh_sh).(msh_ik) in let keys := b.(bsh_sh).(msh_keys) in let no := #|b.(bsh_sh).(msh_origs)| in
  fk (mvp_born_allb_n3u_k true Σ tg md ik keys b.(bsh_mt) no lk oki cvy8 (Some Le) T) (idx (mvp_bkeys T)).
End D8.
Definition ld8u (P : PT) (u : sort -> sort -> bool) : list nat :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @ld8 (orcu u) d' b.
Definition al8u (P : PT) (u : sort -> sort -> bool) : list nat :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @al8 (orcu u) ft ft2 d' tg md2 md' b.
