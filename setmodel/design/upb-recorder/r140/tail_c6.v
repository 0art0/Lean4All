From MetaRocq.SetModel Require Import NestedMvpXOracle ModelNestedIndexedRealization NestedMvpBornBeta2 NestedMvpIContainer.
From MetaRocq.PCUIC Require Import PCUICReflect.
Module P (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornDen.ModelNestedBornDen Z C.
Import L TauCorr BornCorrR BornTau BornDen.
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
    let xo := fun _ : mvp_key => mvp_beta_xokw (orc := orc_c) ue d' in
    let nk := fun _ : mvp_key => mvp_nokdb (ft := ftx) d' tg md2 in
    match mvp_bkeys T with
    | [] => None
    | dk :: _ =>
      let rkK (k : born_K T) := mvp_brk R (born_key_of T dk k) in
      let ra := born_rdalt tg T xo nk rdf in
      let hit k q tc := mvp_hit_b2 (orc := orc_c) (ft := ftx) (ft2 := ft2x) d' tg (tau_spec k.1.2 k.2 q tc) in
      let ra2 := fun k fd q tc => if ra k fd q tc then true else (hit k q tc == Some (rdf k q tc)) in
      let ra1 := fun k fd q tc => if ra k fd q tc then true else
         if hit k q tc == Some (rdf k q tc) then tau_free tg 100000 (tau_spec k.1.2 k.2 q tc) else false in
      let ra3 := fun k fd q tc => if ra k fd q tc then true else
         (rdf k q tc == mvp_strip_up (tau_spec k.1.2 k.2 q tc)) in
      Some (forallb (fun bd => is_nil bd.(ind_indices)) md2.(ind_bodies),
        map (fun i => match born_kopt T i with
        | Some kk => (i, born_key_okb tg mt d' md2 T xo nk rdf ra2 dk rkK kk, born_key_okb tg mt d' md2 T xo nk rdf ra1 dk rkK kk)
        | None => (i, false, false) end) [5;8;6;9])
    end
  | None => None
  end.
Time Eval vm_compute in (let r := mkb0 rest0 in ck r.1 kn (mvp_kk_ren r.2 kn md)).
End P.
