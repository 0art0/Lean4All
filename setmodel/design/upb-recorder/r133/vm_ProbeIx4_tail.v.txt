From MetaRocq.SetModel Require Import NestedMvpBornLp NestedMvpBornL11 NestedMvpEnvLevels NestedMvpBornUp NestedMvpBornLeadGx2 NestedMvpBornL12 NestedMvpXOracleS NestedMvpBornL15 NestedMvpArgSOpenD15.
Time Definition P133 : option PT := @prep orc_f true tt.
Section F4.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Context (Σ : global_declarations) (kn tg : kername) (md0 md : mutual_inductive_body).
Definition fin4 (b : mvp_bshared) : list bool :=
  let T := bsh_T b in let Lf := fun T => mvp_tab_levels_e Σ md0 md T in
  let lic := mvp_lic_p (mvp_copy_cvy10 Σ) Σ in let lsc := mvp_lsc_p (mvp_copy_cvy10 Σ) Σ in
  [mvp_born_allb_n3u true Σ tg md (lookup_global Σ) mvp_poly_inst (mvp_copy_cvy10 Σ) (Some (Lf T)) b;
   mvp_born_ctorsb_n3x2 true lic lsc Σ tg md b.(bsh_sh).(msh_keys) T;
   mvp_born_keyb_bgb true Σ tg md lic lsc (mvp_xoko_x Σ) b;
   mvp_copy_capb_lb_l true Σ kn tg md (acb15 Σ kn tg md) (mvp_copy_dv10 Σ) lic lsc (mvp_xoko_x Σ) (Lf T) b;
   mvp_born_okb_gul15b true Σ kn tg md (acb15 Σ kn tg md) Lf b].
End F4.
Time Definition chk4 (P : option PT) : list bool := match P with
 | Some (d', tg, md2, ft, ft2, b, md') => @fin4 orc_f ft ft2 d' kn tg md' md2 b
 | None => [false] end.
Time Definition r4 := chk4 P133.
Time Eval vm_compute in r4.
