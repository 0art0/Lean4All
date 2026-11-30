Definition U : ContextSet.t := typing_environment.(PCUICEnvironment.universes).
Definition hf : mvp_hxf := mvp_hkcusxwnoplcitbdergyaf_on.
Definition D := rest0.
Definition Σ0 := mk_global_env U D Retroknowledge.empty.
#[local] Existing Instance hf | 0.
#[local] Existing Instance config.prop_checker_flags | 0.
Definition pre := mvp_kkbx_pre D kn md.
Definition md2 := match pre with Some m => m | None => md end.
Definition tg := mvp_target_name D kn.
Definition ftx := born_ftf D kn tg md2.
Definition ft2x := born_ft2r D kn tg md2.
#[local] Existing Instance ftx | 0.
#[local] Existing Instance ft2x | 0.
Definition mn := mvp_np_md md.
Definition Sg0 := mk_global_env U D Retroknowledge.empty.
Time Eval vm_compute in mvp_kkbx_born_okb (orc := orc_c) (hxf := hf) (cf := config.prop_checker_flags) true true born_ftf born_ft2r born_Lff U Retroknowledge.empty D kn md.
Time Eval vm_compute in born_arm_certb (orc := orc_c) (hxf := hf) (cf := config.prop_checker_flags) true born_ftf born_ft2r born_Lff born_tur U Retroknowledge.empty D kn md.
End P.
