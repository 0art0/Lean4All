(* run 114: copies_valid split. *)
Fixpoint ixs {A} (f : A -> bool) (n : nat) (l : list A) : list nat :=
  match l with [] => [] | x :: l => (if f x then [] else [n]) ++ ixs f (S n) l end.
Definition cvdg (P : PT) : list nat * list (nat * list nat) * list (nat * list nat) :=
  let '(d', tg, md2, ft, ft2, b, md') := P in
  let sh := b.(bsh_sh) in
  (ixs (fun x : bool => x) 0 [mvp_caps_okb_sh d' kn tg md2 sh.(msh_ik) sh.(msh_tbl)],
   flat_map (fun p : nat * one_inductive_body => let (i, bd) := p in let l := ixs (mvp_ctor_caps_okb_sh d' kn tg md2 sh.(msh_ik) sh.(msh_tbl)) 0 bd.(ind_ctors) in
      match l with [] => [] | _ => [(i, l)] end) (idx md2.(ind_bodies)),
   flat_map (fun p : nat * nested_body_view => let (i, bv) := p in
      let l := ixs (fun c : _ * nested_constructor_view => nested_constructor_validb kn tg b.(bsh_mt) #|sh.(msh_origs)| (mvp_npars md2) c.2) 0 bv.(nbv_constructors) in
      match l with [] => [] | _ => [(i, l)] end) (idx b.(bsh_cps))).
