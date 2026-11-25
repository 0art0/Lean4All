From MetaRocq.SetModel Require Import NestedMvpBornChecks NestedMvpBornLevels NestedMvpBornUp NestedMvpBornNu NestedMvpBornLeadGx2 NestedMvpBornL12 NestedMvpBornL11 NestedMvpBornLp NestedMvpXOracleS NestedMvpEnvLevels NestedMvpInfer.
Section C.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Variables (Σ : global_declarations) (tg : kername) (md md0 : mutual_inductive_body) (b : mvp_bshared).
Definition conj (i : nat) : bool :=
  let T := bsh_T b in let Lf := fun T => mvp_tab_levels_e Σ md0 md T in
  let lic := mvp_lic_p (mvp_copy_cvy10 Σ) Σ in let lsc := mvp_lsc_p (mvp_copy_cvy10 Σ) Σ in
  match i with
  | 0 => Nat.leb 1 (LevelSet.cardinal (Lf T))
  | 1 => mvp_bixk_closedb_n2 true Σ tg md T
  | 2 => mvp_born_allb_n3u true Σ tg md (lookup_global Σ) mvp_poly_inst (mvp_copy_cvy10 Σ) (Some (Lf T)) b
  | 3 => mvp_born_ctorsb_n3x2 true lic lsc Σ tg md b.(bsh_sh).(msh_keys) T
  | 4 => mvp_born_consb_t Σ md b.(bsh_sh).(msh_keys) T
  | 5 => mvp_born_keyb_bgb true Σ tg md lic lsc (mvp_xoko_x Σ) b
  | 6 => mvp_copies_validb_bsh Σ kn tg md b && mvp_origs_validb_bsh kn tg md b
  | 7 => mvp_copy_capb_lb_l true Σ kn tg md (acb15 Σ kn tg md) (mvp_copy_dv10 Σ) lic lsc (mvp_xoko_x Σ) (Lf T) b
  | _ => true end.
End C.
About conj.
