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
Time Eval vm_compute in map (fun o => match o with Some (G, tUp s s' A) => Some (s, s', inf G A, mvp_upb s s', mvp_upb (mvp_orc := orc_c) s s') | _ => None end) fx.
End P.
