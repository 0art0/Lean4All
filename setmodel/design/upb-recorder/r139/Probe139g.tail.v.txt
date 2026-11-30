From MetaRocq.SetModel Require Import SetTheory NestedMvpBornRank ModelNestedBornDen.
From MetaRocq.SetModel Require Import NestedMvpXOracle ModelNestedIndexedRealization.
(* run 139 (D138-1): self-link guard born_gselfb and the per-key born
   certificate (rdok := true) on typing's top, for the All2i keys. *)
Module P (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornDen.ModelNestedBornDen Z C.
Import L TauCorr BornCorrR BornTau BornDen BornRealBwd.
Definition ck (d' : global_declarations) (kn : kername) (md' : mutual_inductive_body) (ks : list nat) :=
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
    let xo := fun _ : mvp_key => mvp_beta_xokw (orc := orc_c) ue d' in
    let nk := fun _ : mvp_key => mvp_nokdb (ft := ftx) d' tg md2 in
    let cmdf (k : mvp_key) := match mvp_container d' k with Some c => c | None => md2 end in
    let copf (k : mvp_key) := mvp_bcopy_idx d' md2 T k (cmdf k) in
    let mf (k : mvp_key) := #|mvp_bcaps T k| in
    match mvp_bkeys T with
    | [] => None
    | dk :: _ =>
      let rkK (k : born_K T) := mvp_brk R (born_key_of T dk k) in
      let rt := fun _ _ _ _ => true in
      Some (#|mvp_bkeys T|, map (fun i => match born_kopt T i with
        | Some kk => (i, born_gselfb tg mt xpredT (born_K T) (fun k => (born_key_of T dk k).1.1) (fun k => cmdf (born_key_of T dk k)) (fun _ => xpredT) (fun k => copf (born_key_of T dk k)) (fun k => mf (born_key_of T dk k)) kk,
                      born_key_okb tg mt d' md2 T xo nk rdf rt dk rkK kk)
        | None => (i, false, false) end) ks)
    end
  | None => None
  end.
Time Eval vm_compute in (let r := mkb0 el_rest_b in ck r.1 el_kn (mvp_kk_ren r.2 el_kn md_t) [39; 40]).
End P.
