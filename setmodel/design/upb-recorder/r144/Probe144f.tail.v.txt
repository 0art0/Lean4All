From MetaRocq.SetModel Require Import NestedMvpXOracle ModelNestedIndexedRealization NestedMvpBornBeta2 NestedMvpIContainer NestedMvpNonUniform.
From MetaRocq.PCUIC Require Import PCUICReflect.
From MetaRocq.SetModel Require Import SetTheory NestedMvpBornRank ModelNestedBornDen ModelNestedBornArgs ModelNestedBetaInst.
Module P (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornArgs.ModelNestedBornArgs Z C.
Import FX FX.BX FX.BX.BF FX.BX.BF.KE FX.BX.BF.KE.KM FX.BX.BF.KE.KM.E.
Import L TauCorr BornCorrR BornTau BornDen.
Definition P144 : list (sort * sort) := [
 (mk [(Level.level "MetaRocq.Utils.All_Forall.222", 0)], mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)]);
 (mk [(Level.level "MetaRocq.Utils.All_Forall.222", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)]);
 (mk [(Level.level "MetaRocq.Utils.All_Forall.223", 0)], mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)]);
 (mk [(Level.level "MetaRocq.Utils.All_Forall.223", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)])].
Definition uo144 (s s' : sort) : bool := if uo419 s s' then true else existsb (fun p => (p.1 == s) && (p.2 == s')) P144.
Definition orc_d : mvp_orc := orcu uo144.
Definition ck (sel : bool) (oo : mvp_orc) (d' : global_declarations) (kn : kername) (md' : mutual_inductive_body) :=
  match mvp_kkbx_pre d' kn md' with
  | Some md2 =>
    let tg := mvp_target_name d' kn in
    let b := mvp_kkbx_bshare (orc := oo) true ftf0 (ft2f0 (orc := oo)) d' kn md2 in
    let T := bsh_T b in let mt := bsh_mt b in let no := #|md2.(ind_bodies)| in
    let ue := Some (Lff0 d' kn md' md2 T) in
    let R := mvp_brank d' tg no mt T in
    let ftx := ftf0 d' kn tg md2 in
    let ft2x := ft2f0 (orc := oo) d' kn tg md2 in
    let rdf := fun k q tc => mvp_born_red_b2 (orc := oo) (ft := ftx) (ft2 := ft2x) d' tg true k q tc in
    let xo := fun _ : mvp_key => born_xos (orc := oo) sel ue d' in
    let nk := fun (_ : mvp_key) (D : list term) (t t' : term) => mvp_nokdb (ft := ftx) d' tg md2 D t t' in
    match mvp_bkeys T with
    | [] => None
    | dk :: _ =>
      let rkK (k : born_K T) := mvp_brk R (born_key_of T dk k) in
      let ra := born_rdalt tg T xo nk rdf in
      Some (map (fun i => match born_kopt T i with Some k => (i, born_key_okb tg mt d' md2 T xo nk rdf ra dk rkK k) | None => (i, false) end) (seq 0 #|mvp_bkeys T|))
    end
  | None => None
  end.
Time Eval vm_compute in (let r := mkb0 rest0 in ck true orc_c r.1 kn (mvp_kk_ren r.2 kn md)).
End P.
