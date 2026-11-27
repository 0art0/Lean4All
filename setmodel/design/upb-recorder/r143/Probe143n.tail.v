From MetaRocq.SetModel Require Import NestedMvpXOracle ModelNestedIndexedRealization NestedMvpBornBeta2 NestedMvpIContainer NestedMvpNonUniform.
From MetaRocq.PCUIC Require Import PCUICReflect.
From MetaRocq.SetModel Require Import SetTheory NestedMvpBornRank ModelNestedBornDen ModelNestedBornArgs.
Module P (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornArgs.ModelNestedBornArgs Z C.
Import FX FX.BX FX.BX.BF FX.BX.BF.KE FX.BX.BF.KE.KM FX.BX.BF.KE.KM.E.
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
    let nk := fun (_ : mvp_key) (D : list term) (t t' : term) => mvp_nokdb (ft := ftx) d' tg md2 D t t' in
    match mvp_bkeys T with
    | [] => None
    | dk :: _ =>
      let rkK (k : born_K T) := mvp_brk R (born_key_of T dk k) in
      let ra := born_rdalt tg T xo nk rdf in
      let Lv := Lff0 d' kn md' md2 T in
      let kargs := forallb (fun k => match mvp_container d' k with
        | Some cmd => forallb is_assumption cmd.(ind_params) &&
           (if mvp_args_capb_mt (orc := orc_c) None d' tg md2 mt (mvp_bcaps T k) k cmd then true
            else mvp_args_capb_mt (orc := orc_c) (Some Lv) d' tg md2 mt (mvp_bcaps T k) k cmd)
        | None => true end) (mvp_bkeys T) in
      let kf := born_kfactsb typing_environment.(universes) d' kn T in
      let ko := born_keys_okb tg mt d' md2 T xo nk rdf ra dk rkK in
      Some (kf, ko, kargs, kf && ko && kargs)
    end
  | None => None
  end.
Time Eval vm_compute in (let r := mkb0 rest0 in ck r.1 kn (mvp_kk_ren r.2 kn md)).
End P.
