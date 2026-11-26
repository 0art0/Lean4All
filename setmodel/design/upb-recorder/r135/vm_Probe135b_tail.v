From MetaRocq.SetModel Require Import NestedMvpBornOrigCv NestedMvpCompileIx NestedMvpShareIx NestedMvpILead. From MetaRocq.SetModel Require Import NestedMvpCapT NestedMvpBornBodiesFinal.
Definition oldkeyb_ix {orc : mvp_orc} (D : global_declarations) kn target md (T : mvp_btab) : list (bool * bool * bool * bool * bool) :=
  let ik := mvp_inner_keys_ix D kn target md in let keys := mvp_keys_k_ix D kn target md ik in
  map (fun k => match mvp_container D k with
    | Some cmd => (existsb (fun k0 => k == k0) (mvp_bkeys T),
        (mvp_base_in D keys k =? mvp_base_in D (mvp_bkeys T) k),
        forallb2 mvp_binder_eqb (mvp_key_caps_k_ix D kn target md ik k) (mvp_bcaps T k),
        mvp_cap_sorts_okb_t mvp_cap_sort_okb_u (mvp_bcaps T k) k.1.2 cmd,
        forallb (fun bc => negb (Sort.is_propositional bc.(ind_sort)@[k.1.2])) cmd.(ind_bodies))
    | None => (true,true,true,true,true) end) keys.
Definition chkb (P : option PT) := match P with
 | Some (d', tg, md2, ft, ft2, b, md') => Some (@mvp_orig_lead_cvb orc_c _ (@mvp_late_cv3 orc_c _ d' kn md2) d' kn tg md2,
     #|bsh_T b|, @oldkeyb_ix orc_c d' kn tg md2 (bsh_T b))
 | None => None end.
Time Eval vm_compute in chkb P134.
