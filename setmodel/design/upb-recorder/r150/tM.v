From MetaRocq.SetModel Require Import NestedMvpInferAP.
Definition lk2 := mvp_np_lk2 D kn mn.
Definition cv2 := mvp_np_cv2 D kn mn.
Definition isq (c : constructor_body) := c.(cstr_name) == "conv_quot_lift".
Definition qc := concat (map (fun b => filter isq b.(ind_ctors)) mn.(ind_bodies)).
Definition qG (c : constructor_body) := mn.(ind_params) ,,, skipn 5 c.(cstr_args).
Definition qds (c : constructor_body) := match nth_error c.(cstr_args) 4 with Some d => [d] | None => [] end.
Definition oF (F : list (sort * sort)) : mvp_orc := orcu (fun a b => if uo419 a b then true else mem2 F a b).
Definition infF F G t := mvp_infer_cvap (orc := oF F) lk2 mvp_poly_inst (mvp_np_cv2 (orc := oF F) D kn mn) G t.
Fixpoint minF F (G : context) (t : term) {struct t} : option (context × term) :=
  match infF F G t with Some _ => None | None =>
  let r := match t with
    | tApp na sA sB A B f a =>
      match minF F G A with Some x => Some x | None =>
      match minF F (G ,, vass na sA A) B with Some x => Some x | None =>
      match minF F G f with Some x => Some x | None => minF F G a end end end
    | tUp _ _ A => minF F G A
    | tProj _ _ args _ c => match minF F G c with Some x => Some x | None =>
        fold_left (fun acc a => match acc with Some x => Some x | None => minF F G a end) args None end
    | tInd _ _ args | tConstruct _ _ _ args =>
        fold_left (fun acc a => match acc with Some x => Some x | None => minF F G a end) args None
    | _ => None end in
  match r with Some x => Some x | None => Some (G, t) end end.
Definition stepF F : list (sort * sort) * bool :=
  match concat (map (fun c => map (fun d => minF F (qG c) d.(decl_type)) (qds c)) qc) with
  | [Some (G, tUp s s' A)] => (F ++ [(s, s')], true)
  | _ => (F, false) end.
Definition F1 := Eval vm_compute in stepF [].
Definition F2 := Eval vm_compute in stepF F1.1.
Definition F3 := Eval vm_compute in stepF F2.1.
Definition F4 := Eval vm_compute in stepF F3.1.
Definition F5 := Eval vm_compute in stepF F4.1.
Definition F6 := Eval vm_compute in stepF F5.1.
Definition lv (s : sort) : list (Level.t * nat) := match s with sType u => LevelExprSet.elements (Universe.t_set u) | _ => [] end.
Time Eval vm_compute in ([F1.2; F2.2; F3.2; F4.2; F5.2; F6.2], map (fun p => (lv p.1, lv p.2)) F6.1).
Time Eval vm_compute in map (fun o => match o with Some (G, t) => Some (#|G|, t) | None => None end) (concat (map (fun c => map (fun d => minF F6.1 (qG c) d.(decl_type)) (qds c)) qc)).
Time Eval vm_compute in mvp_np_checkb2 (orc := oF F6.1) D kn md.
End P.
