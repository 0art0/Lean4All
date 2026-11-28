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

Time Eval vm_compute in [forallb is_assumption md2.(ind_params);
  mvp_born_origs_itargetb_g tg md2 bN.(bsh_sh).(msh_origs);
  mvp_born_okb_final true D kn tg md2 Lf bN].
Time Eval vm_compute in [mvp_source_okb md2; mvp_block_okb md2; mvp_indexed_capb3 D kn tg md2;
  mvp_born_consb_t D md2 [] bN.(bsh_T)].
Time Eval vm_compute in [mvp_born_okb_final true D kn tg md2 Lf boN; mvp_born_cps0b md2 bN.(bsh_cps)].
Time Eval vm_compute in [NestedMvpBornBodiesFinalU2.mvp_born_keys_icontb D boN;
  NestedMvpBornBodiesFinalU2.mvp_born_keys_chkb2 true D tg md2 boN;
  mvp_born_tyck_allb true D tg md2 (mvp_tab_levels_e D md2 md2 bN.(bsh_T)) boN].
Time Eval vm_compute in [mvp_late_okb_ix D kn tg md2 ikN mvp_dx (mvp_late_cv3 D kn md2);
  mvp_orig_lead_ix D kn tg md2 ikN (mvp_late_cv3 D kn md2);
  mvp_copy_sorts_ix D kn tg md2 ikN; mvp_caps_closed_ix D kn tg md2 ikN;
  mvp_caps_ok_ix D kn tg md2 ikN; mvp_deps_gokb_ix D kn tg md2 ikN true;
  mvp_indexed_cvb_ix D kn tg md2 (mvp_late_cv3 D kn md2); mvp_born_oldkeyb_ix D kn tg md2 bN.(bsh_T)].
End P.
