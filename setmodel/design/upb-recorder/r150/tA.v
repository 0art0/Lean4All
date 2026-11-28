Fixpoint isredex (t : term) : bool := match t with tApp _ _ _ _ _ f _ => match f with tLambda _ _ _ _ _ _ => true | _ => isredex f end | _ => false end.
Fixpoint rup (u : bool) (t : term) {struct t} : bool :=
  match t with
  | tApp _ _ _ A B f a => (u && isredex t) || rup u f || rup u a
  | tLambda _ _ _ A B b => rup u b
  | tProd _ _ _ A B => rup u A || rup u B
  | tUp _ _ A => rup true A
  | tUpA T _ f => rup true f
  | tInd _ _ args => existsb (rup u) args
  | _ => false end.
Definition scan (m : mutual_inductive_body) :=
  concat (map (fun b => flat_map (fun c => let l := flat_map (fun p => if rup false p.2.(decl_type) then [p.1] else []) (idx (List.rev c.(cstr_args))) in if l is nil then [] else [(c.(cstr_name), l)]) b.(ind_ctors)) m.(ind_bodies)).
Time Eval vm_compute in scan mn.
Time Eval vm_compute in match pre with Some _ => true | None => false end.
Time Eval vm_compute in scan md2.
Definition firstf (m : mutual_inductive_body) := concat (map (fun b => flat_map (fun c => flat_map (fun d => if rup false d.(decl_type) then [d.(decl_type)] else []) (List.rev c.(cstr_args))) b.(ind_ctors)) m.(ind_bodies)).
Time Eval vm_compute in hd_error (firstf md2).
End P.
