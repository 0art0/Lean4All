From MetaRocq.SetModel Require Import NestedMvpXOracle ModelNestedIndexedRealization NestedMvpBornBeta2 NestedMvpIContainer NestedMvpNonUniform.
From MetaRocq.PCUIC Require Import PCUICReflect.
From MetaRocq.SetModel Require Import SetTheory NestedMvpBornRank ModelNestedBornDen ModelNestedBornArgs ModelNestedBetaInst NestedMvpArgSOpenZ11 NestedMvpArgSOpenZ12 NestedMvpArgSOpenZ13 NestedMvpArgSOpenZ14 NestedMvpArgSOpenD15.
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
Inductive sk := K (s : nat) (n : nat) (l : list sk).
Fixpoint skx (tg : kername) (t : term) : sk := match t with
 | tRel n => K 0 n []
 | tInd i _ args => K (if i.(inductive_mind) == tg then 1 else 11) i.(inductive_ind) (map (skx tg) args)
 | tApp _ _ _ _ _ f a => K 2 0 [skx tg f; skx tg a]
 | tProd _ _ _ A B => K 3 0 [skx tg A; skx tg B]
 | tLambda _ _ _ A B b => K 4 0 [skx tg A; skx tg b]
 | tUp _ _ A => K 8 0 [skx tg A]
 | tSort _ => K 5 0 []
 | tConst _ _ => K 10 0 []
 | _ => K 9 0 [] end.
Definition ck (sel : bool) (oo : mvp_orc) (d' : global_declarations) (kn : kername) (md' : mutual_inductive_body) :=
  match mvp_kkbx_pre d' kn md' with
  | Some md2 =>
    let tg := mvp_target_name d' kn in
    let b := mvp_kkbx_bshare (orc := oo) true ftf0 (ft2f0 (orc := oo)) d' kn md2 in
    let T := bsh_T b in let mt := bsh_mt b in
    let L := Some (Lff0 d' kn md' md2 T) in
    Some (map (fun k => match mvp_container d' k with
      | Some cmd => let caps := mvp_bcaps T k in
         (#|caps|, mt.(ind_npars), map (fun ap : term * context_decl => let (a, p) := ap in
            if mvp_arg_capb_mt L d' tg md2 mt caps k.1.2 a p then None else Some (skx tg a, skx tg p.(decl_type)))
            (combine k.2 (List.rev cmd.(ind_params))))
      | None => (99, 99, []) end) (firstn 5 (mvp_bkeys T)))
  | None => None
  end.
Time Eval vm_compute in (let r := mkb0 rest0 in ck true orc_c r.1 kn (mvp_kk_ren r.2 kn md)).
End P.
