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
Time Eval vm_compute in [mvp_np_okb md; mvp_np_checkb2 D kn md;
  mvp_np_wfub (arities_env (Sg0, md.(ind_universes)) kn (mvp_np_md md)) (mvp_np_md md);
  mvp_np_sideb (global_ext_constraints (Sg0, md.(ind_universes))) md].
Time Eval vm_compute in mvp_kkbx_stepchk (hxf := hf) (ft := born_ftf D kn tg md2) (ft2 := born_ft2r D kn tg md2) true true Sg0 kn tg md2 (born_Lff D kn md md2).
Definition bbr := mvp_kkbx_bshare (hxf := hf) true born_ftf born_ft2r D kn md2.
Definition mtr := bbr.(bsh_mt).
Time Eval vm_compute in [TauCorr.tau_block_okb tg mtr; closedu_mindb md2; closedu_mindb mtr; no_projsb md2; mvp_monomorphicb md2; mvp_bounded_okb kn md2; mvp_indices_okb kn tg md2; mvp_params_noocb kn tg md2].
Time Eval vm_compute in (let no := #|md2.(ind_bodies)| in mvp_brank_okb D tg no mtr bbr.(bsh_T) (mvp_brank D tg no mtr bbr.(bsh_T))).
End P.
