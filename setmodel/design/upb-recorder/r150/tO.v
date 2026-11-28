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
Definition pr := Eval vm_compute in (match fx with [Some (_, tUp s s' _)] => Some (s, s') | _ => None end).
Definition uo150 (a b : sort) : bool := if uo419 a b then true else match pr with Some (s, s') => (a == s) && (b == s') | None => false end.
Definition orc_d : mvp_orc := orcu uo150.
#[local] Existing Instance orc_d | 0.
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
Definition fin (b : mvp_bshared) := [mvp_bixk_closedb_n2 true D tg md2 b.(bsh_T);
      mvp_born_allb_n3u true D tg md2 (lookup_global D) mvp_poly_inst cvy (Some (Lf b.(bsh_T))) b;
      mvp_born_ctorsb_n3x2 true lic lsc D tg md2 b.(bsh_sh).(msh_keys) b.(bsh_T);
      mvp_born_consb_t D md2 b.(bsh_sh).(msh_keys) b.(bsh_T);
      mvp_born_keyb_bgb true D tg md2 lic lsc (mvp_xoko_x D) b;
      mvp_copies_validb_bsh D kn tg md2 b;
      mvp_copy_capb_lb_l true D kn tg md2 acbN (mvp_copy_dv10 D) lic lsc (mvp_xoko_x D) (Lf b.(bsh_T)) b;
      mvp_origs_validb_bsh kn tg md2 b].
Time Eval vm_compute in fin bN.
Time Eval vm_compute in fin boN.
Time Eval vm_compute in map (fun k => match mvp_container D k with Some cmd => NestedMvpBornBodiesFinalU2.mvp_born_key_chkb2 true D tg md2 boN k cmd | None => true end) (mvp_bkeys boN.(bsh_T)).
End P.
