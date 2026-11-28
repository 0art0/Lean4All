Definition Sg0 := mk_global_env U D Retroknowledge.empty.
Time Eval vm_compute in mvp_kkbx_born_okb (orc := orc_c) (hxf := hf) (cf := config.prop_checker_flags) true true born_ftf born_ft2r born_Lff U Retroknowledge.empty D kn md.
Time Eval vm_compute in born_arm_certb (orc := orc_c) (hxf := hf) (cf := config.prop_checker_flags) true born_ftf born_ft2r born_Lff born_tur U Retroknowledge.empty D kn md.
End P.
