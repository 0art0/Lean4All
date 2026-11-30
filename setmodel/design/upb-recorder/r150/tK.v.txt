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
Definition s28 := mk [(Level.level "Stdlib.MSets.MSetInterface.28", 0)].
Definition s2303 := mk [(Level.level "MetaRocq.Common.Universes.2303", 0)].
Definition uo150 (a b : sort) : bool := if uo419 a b then true else (a == s28) && (b == s2303).
Definition orc_d : mvp_orc := orcu uo150.
Definition inf2 G t := mvp_infer_cvap (orc := orc_d) lk2 mvp_poly_inst (mvp_np_cv2 (orc := orc_d) D kn mn) G t.
Fixpoint minfail2 (G : context) (t : term) {struct t} : option (context × term) :=
  match inf2 G t with Some _ => None | None =>
  let r := match t with
    | tApp na sA sB A B f a =>
      match minfail2 G A with Some x => Some x | None =>
      match minfail2 (G ,, vass na sA A) B with Some x => Some x | None =>
      match minfail2 G f with Some x => Some x | None => minfail2 G a end end end
    | tUp _ _ A => minfail2 G A
    | tProj _ _ args _ c => match minfail2 G c with Some x => Some x | None =>
        fold_left (fun acc a => match acc with Some x => Some x | None => minfail2 G a end) args None end
    | tInd _ _ args | tConstruct _ _ _ args =>
        fold_left (fun acc a => match acc with Some x => Some x | None => minfail2 G a end) args None
    | _ => None end in
  match r with Some x => Some x | None => Some (G, t) end end.
Definition fx2 := concat (map (fun c => map (fun d => minfail2 (qG c) d.(decl_type)) (qds c)) qc).
Time Eval vm_compute in map (fun o => match o with Some (G, tUp s s' A) => Some (s == s28, s' == s2303, match pr with Some (a, b) => [a == s; b == s'; a == s28; b == s2303] | None => [] end) | Some _ => None | None => None end) fx.
Time Eval vm_compute in map (fun o => match o with Some (G, t) => Some (#|G|, t) | None => None end) fx2.
End P.
