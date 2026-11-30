Section F5.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Context (Σ : global_declarations) (kn tg : kername) (md0 md : mutual_inductive_body).
Definition fin5 (b : mvp_bshared) : list (unit -> bool) :=
  let T := bsh_T b in let Lf := fun T => mvp_tab_levels_e Σ md0 md T in
  let lic := mvp_lic_p (mvp_copy_cvy10 Σ) Σ in let lsc := mvp_lsc_p (mvp_copy_cvy10 Σ) Σ in
  [fun _ => mvp_born_allb_n3u true Σ tg md (lookup_global Σ) mvp_poly_inst (mvp_copy_cvy10 Σ) (Some (Lf T)) b;
   fun _ => mvp_born_ctorsb_n3x2 true lic lsc Σ tg md b.(bsh_sh).(msh_keys) T;
   fun _ => mvp_born_keyb_bgb true Σ tg md lic lsc (mvp_xoko_x Σ) b;
   fun _ => mvp_copy_capb_lb_l true Σ kn tg md (acb15 Σ kn tg md) (mvp_copy_dv10 Σ) lic lsc (mvp_xoko_x Σ) (Lf T) b;
   fun _ => mvp_born_okb_gul15b true Σ kn tg md (acb15 Σ kn tg md) Lf b;
   fun _ => mvp_source_okb md; fun _ => mvp_block_okb md; fun _ => mvp_indexed_capb Σ kn tg md;
   fun _ => mvp_orig_orderb3 Σ kn tg md; fun _ => mvp_copy_sorts_okb Σ kn tg md;
   fun _ => mvp_caps_closedb Σ kn tg md; fun _ => mvp_caps_okb Σ kn tg md; fun _ => mvp_deps_gokb true Σ kn tg md;
   fun _ => mvp_born_oldkeyb Σ kn tg md T; fun _ => mvp_born_cps0b md b.(bsh_cps);
   fun _ => mvp_born_keys_chkb2 true Σ tg md b;
   fun _ => mvp_born_tyck_allb true Σ tg md (mvp_tab_levels_e Σ md md T) b;
   fun _ => mvp_born_consb_t Σ md [] T;
   fun _ => mvp_born_keys_icontb Σ b].
End F5.
Definition bprime (Σ : global_declarations) (kn tg : kername) (md : mutual_inductive_body) (b : mvp_bshared) : mvp_bshared :=
  {| bsh_sh := b.(bsh_sh); bsh_T := b.(bsh_T); bsh_cps := b.(bsh_cps);
     bsh_mt := nested_declaration_block tg md.(ind_universes) (mvp_params md) (mvp_originals Σ kn tg md) b.(bsh_cps) |}.
Definition selb (l : list (unit -> bool)) : list bool :=
  map (fun i => match nth_error l i with Some f => f tt | None => false end) [0;2;3;4;15;16;18].
Definition chkb (P : option PT) : list bool := match P with
 | Some (d', tg, md2, ft, ft2, b, md') => selb (@fin5 orc_c ft ft2 d' kn tg md' md2 (bprime d' kn tg md2 b))
 | None => [false] end.
Time Eval vm_compute in chkb P134.
