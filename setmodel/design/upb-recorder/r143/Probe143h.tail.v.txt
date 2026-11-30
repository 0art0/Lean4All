From MetaRocq.SetModel Require Import NestedMvpXOracle ModelNestedIndexedRealization NestedMvpBornBeta2 NestedMvpIContainer NestedMvpNonUniform.
From MetaRocq.PCUIC Require Import PCUICReflect.
From MetaRocq.SetModel Require Import SetTheory NestedMvpBornRank ModelNestedBornDen.
Module P (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornDen.ModelNestedBornDen Z C.
Import L TauCorr BornCorrR BornTau BornDen.
Definition nokbeta xk (D : list term) (t t' : term) : bool :=
  match mvp_lam_body #|mvp_args t| (mvp_head t) with
  | Some b => match mvp_strip_up b with
     | tInd ind _ _ => if mvp_is_app t then if forallb (mvp_wfc 0) D then if mvp_beta_okb (mvp_wfc 0) (xk D t) D t then Some t' == mvp_beta ind.(inductive_mind) t else false else false else false
     | _ => false end
  | None => false end.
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
    let nk := fun (_ : mvp_key) (D : list term) (t t' : term) => if mvp_nokdb (ft := ftx) d' tg md2 D t t' then true else nokbeta (mvp_beta_xokw (orc := orc_c) ue d') D t t' in
    match mvp_bkeys T with
    | [] => None
    | dk :: _ =>
      let rkK (k : born_K T) := mvp_brk R (born_key_of T dk k) in
      let ra := born_rdalt tg T xo nk rdf in
      Some (map (fun i => match born_kopt T i with
        | Some kk => (i, born_key_okb tg mt d' md2 T xo nk rdf ra dk rkK kk)
        | None => (i, false) end) (seq 0 #|mvp_bkeys T|))
    end
  | None => None
  end.
Time Eval vm_compute in (let r := mkb0 rest0 in ck r.1 kn (mvp_kk_ren r.2 kn md)).
End P.
