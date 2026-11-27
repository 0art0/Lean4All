Module P (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornDen.ModelNestedBornDen Z C.
Import TauCorr BornCorrR BornTau BornDen.
(* field-level diagnostic for keys 6 and 9: failing fields only *)
Section D.
Context (tg : kername) (mt : mutual_inductive_body) (kc : kername) (cmd : mutual_inductive_body)
  (uc : Instance.t) (copies : list nat) (m : nat) (key capTs : list term)
  (xok : list term -> term -> term -> term -> bool) (nok : list term -> term -> term -> bool)
  (lok : list term -> nat -> term -> term -> bool) (rdf : nat -> term -> term)
  (bky : list term -> nat -> term -> option (nat * nat * list term)).
Fixpoint dfields (b k : nat) (fd : list term) q (Tc Tt : context) : list (nat * nat * nat * bool * bool * option (nat * nat * list term) * term * term * term) :=
  match Tc, Tt with
  | c :: Tc, t :: Tt =>
    let f := tau_ifield_certb tg mt kc cmd xpredT uc copies m key capTs xok nok fd q c.(decl_type) t.(decl_type) in
    let l := tau_blink_certb tg mt kc cmd xpredT m lok fd q c.(decl_type) t.(decl_type) in
    let r := if f || l then [] else [(b, k, q, f, l, bky fd q c.(decl_type), c.(decl_type), t.(decl_type), rdf q c.(decl_type))] in
    r ++ dfields b k (tau_fdom tg kc uc key q c.(decl_type) :: fd) (S q) Tc Tt
  | _, _ => []
  end.
End D.
Definition ck (d' : global_declarations) (kn : kername) (md' : mutual_inductive_body) :=
  match mvp_kkbx_pre d' kn md' with
  | Some md2 =>
    let tg := mvp_target_name d' kn in
    let b := mvp_kkbx_bshare (orc := orc_c) true ftf0 (ft2f0 (orc := orc_c)) d' kn md2 in
    let T := bsh_T b in let mt := bsh_mt b in let no := #|md2.(ind_bodies)| in
    let ue := Some (Lff0 d' kn md' md2 T) in
    let R := mvp_brank d' tg no mt T in
    let ftx := ftf0 d' kn tg md2 in
    let ft2x := ft2f0 (orc := orc_c) d' kn tg md2 in
    let rdf := fun k q tc => mvp_born_red_b2 (orc := orc_c) (ft := ftx) (ft2 := ft2x) d' tg true k q tc in
    match mvp_bkeys T with
    | [] => None
    | dk :: _ =>
      let cmdK (k : born_K T) := match mvp_container d' (born_key_of T dk k) with Some c => c | None => md2 end in
      let copK (k : born_K T) := mvp_bcopy_idx d' md2 T (born_key_of T dk k) (cmdK k) in
      let mK (k : born_K T) := #|born_kcapTs T dk k| in
      let rkK (k : born_K T) := mvp_brk R (born_key_of T dk k) in
      let bk := born_bky_k tg mt d' T rdf dk in
      let lok := born_lok tg mt (born_K T) copK mK rkK bk in
      Some (map (fun i =>
        match born_kopt T i with
        | Some kk =>
          let k := born_key_of T dk kk in
          let xo := mvp_beta_xokw (orc := orc_c) ue d' in
          let nk := mvp_nokdb (ft := ftf0 d' kn tg md2) d' tg md2 in
          let cm := cmdK kk in let cp := copK kk in let mm := mK kk in let capTs := born_kcapTs T dk kk in
          let bky' := fun fd q tc => option_map (fun x : born_K T * nat * list term => (proj1_sig x.1.1, x.1.2, x.2)) (bk kk fd q tc) in
          (i, rkK kk, flat_map (fun bb => match nth_error cp bb with
            | Some j => match nth_error cm.(ind_bodies) bb, nth_error mt.(ind_bodies) j with
              | Some bc, Some bt =>
                 let fix go (k0 : nat) (Cc Ct : list constructor_body) := match Cc, Ct with
                   | cc :: Cc, ct :: Ct => dfields tg mt k.1.1 cm k.1.2 cp mm k.2 capTs xo nk (lok kk) (rdf k) bky' bb k0 [] 0
                        (List.rev cc.(cstr_args)) (skipn mm (List.rev ct.(cstr_args))) ++ go (S k0) Cc Ct
                   | _, _ => [] end in go 0 bc.(ind_ctors) bt.(ind_ctors)
              | _, _ => [] end
            | None => [] end) (seq 0 #|cp|))
        | None => (i, 999, [])
        end) [6; 9])
    end
  | None => None
  end.
Time Eval vm_compute in (let r := mkb0 rest0 in ck r.1 kn (mvp_kk_ren r.2 kn md)).
End P.
