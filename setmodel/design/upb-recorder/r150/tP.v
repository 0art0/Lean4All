From MetaRocq.SetModel Require Import NestedMvpInferAP.
Definition lk2 := mvp_np_lk2 D kn mn.
Definition cv2 := mvp_np_cv2 D kn mn.
Definition isq (c : constructor_body) := c.(cstr_name) == "conv_quot_lift".
Definition qc := concat (map (fun b => filter isq b.(ind_ctors)) mn.(ind_bodies)).
Definition qG (c : constructor_body) := mn.(ind_params) ,,, skipn 5 c.(cstr_args).
Definition qds (c : constructor_body) := match nth_error c.(cstr_args) 4 with Some d => [d] | None => [] end.
Definition inf G t := mvp_infer_cvap lk2 mvp_poly_inst cv2 G t.
Fixpoint minfail (G : context) (t : term) {struct t} : option (context × term) :=
  match inf G t with Some _ => None | None =>
  let r := match t with
    | tApp na sA sB A B f a =>
      match minfail G A with Some x => Some x | None =>
      match minfail (G ,, vass na sA A) B with Some x => Some x | None =>
      match minfail G f with Some x => Some x | None => minfail G a end end end
    | tUp _ _ A => minfail G A
    | tProj _ _ args _ c => match minfail G c with Some x => Some x | None =>
        fold_left (fun acc a => match acc with Some x => Some x | None => minfail G a end) args None end
    | tInd _ _ args | tConstruct _ _ _ args =>
        fold_left (fun acc a => match acc with Some x => Some x | None => minfail G a end) args None
    | _ => None end in
  match r with Some x => Some x | None => Some (G, t) end end.
Definition fx := concat (map (fun c => map (fun d => minfail (qG c) d.(decl_type)) (qds c)) qc).
Definition Sg0 := mk_global_env U D Retroknowledge.empty.
Definition ftr := born_ft2r D kn tg md2.
Definition Lf := born_Lff D kn md md2.
Definition bN := mvp_bshare_bixk_n3_ix (orc := orc_c) (hxf := hf) (ft := ftx) true D kn tg md2.
Definition boN := mvp_bshare_ix_old (orc := orc_c) (hxf := hf) (ft := ftx) Sg0 kn tg md2 true.
Definition ikN := mvp_inner_keys_ix (hxf := hf) D kn tg md2.
Definition cvy := mvp_copy_cvy10 D.
Definition lic := mvp_lic_p cvy D.
Definition lsc := mvp_lsc_p cvy D.
Definition acbN := mvp_acb_n15 D kn tg md2.
Definition xo := mvp_xoko_x D.
Definition b := bN.
Definition T := b.(bsh_T).
Definition perkey := map (fun k => match mvp_container D k with
    | Some cmd => let caps := mvp_bcaps T k in
      let c3 := @mvp_container_capb_atl_n3 orc_c ftx ft2x hf true D tg md2 T None k cmd b.(bsh_mt) caps in
      let ue := if c3 then None else Some (mvp_levels md2 cmd) in
      (cmd.(ind_bodies), [c3; mvp_icontainer_nu cmd; cmd.(ind_npars) =? #|k.2|;
       mvp_order_gb (hxf := hf) lsc ue D tg k.1.1 k cmd; mvp_s2_key_okb D tg mvp_ssw k cmd;
       @mvp_beta_key_okb_n3b orc_c ftx ft2x hf true D tg md2 lic lsc xo T ue k cmd b.(bsh_mt) caps;
       @mvp_container_capb_atl_lb orc_c ftx ft2x hf true D tg md2 acbN (mvp_copy_dv10 D) lic lsc xo T None k cmd b.(bsh_mt) caps;
       @mvp_container_capb_atl_lb orc_c ftx ft2x hf true D tg md2 acbN (mvp_copy_dv10 D) lic lsc xo T (Some (Lf T)) k cmd b.(bsh_mt) caps])
    | None => ([], []) end) (mvp_bkeys T).
Time Eval vm_compute in (map (fun p => (map ind_name p.1, p.2)) perkey, mvp_copies_recb_sh tg md2 #|b.(bsh_sh).(msh_origs)| b.(bsh_cps), mvp_caps_closedb_k (hxf := hf) D kn tg md2 b.(bsh_sh).(msh_ik)).
End P.
