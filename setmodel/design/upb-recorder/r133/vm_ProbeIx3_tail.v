Time Definition P133 : option PT := @prep orc_f true tt.
Time Definition chkall (P : option PT) : list bool * nat := match P with
 | Some (d', tg, md2, ft, ft2, b, md') =>
   ([true; mvp_origs_validb_bsh kn tg md2 b;
     mvp_bixk_closedb_n2 (orc:=orc_f) (ft:=ft) (ft2:=ft2) true d' tg md2 (bsh_T b);
     mvp_born_consb_t d' md2 b.(bsh_sh).(msh_keys) (bsh_T b);
     mvp_copies_validb_bsh d' kn tg md2 b;
     mvp_origs_validb_bsh kn tg md2 (mvp_bshare_bixk_n3 (orc:=orc_f) (ft:=ft) (ft2:=ft2) true d' kn tg md2)], #|bsh_T b|)
 | None => ([false], 0) end.
Time Definition r_all := chkall P133.
Time Eval vm_compute in r_all.
