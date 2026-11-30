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
Time Eval vm_compute in concat (map (fun c => map (fun d => option_map (fun x => (#|x.1|, x.2, option_map (fun t => t) (inf x.1 x.2))) (minfail (qG c) d.(decl_type))) (qds c)) qc).
Time Eval vm_compute in concat (map (fun c => map (fun d => match d.(decl_type) with
  | tApp _ _ _ _ _ (tApp _ _ _ _ _ _ x) _ => match x with tApp _ _ _ A B f a => (inf (qG c) f, inf (qG c) a, A, B) | _ => (None, None, x, x) end
  | _ => (None, None, d.(decl_type), d.(decl_type)) end) (qds c)) qc).
End P.
