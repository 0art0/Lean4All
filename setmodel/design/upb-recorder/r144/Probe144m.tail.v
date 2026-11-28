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
Definition ck (sel : bool) (oo : mvp_orc) (d' : global_declarations) (kn : kername) (md' : mutual_inductive_body) :=
  match mvp_kkbx_pre d' kn md' with
  | Some md2 =>
    let tg := mvp_target_name d' kn in
    let b := mvp_kkbx_bshare (orc := oo) true ftf0 (ft2f0 (orc := oo)) d' kn md2 in
    let T := bsh_T b in let mt := bsh_mt b in let no := #|md2.(ind_bodies)| in
    let ue := Some (Lff0 d' kn md' md2 T) in
    let bb (b : bool) := if b then 1 else 0 in
    let L := Some (Lff0 d' kn md' md2 T) in
    Some (map (fun k => match mvp_container d' k with
      | Some cmd => let caps := mvp_bcaps T k in
         (bb (mvp_args_capb_mt None d' tg md2 mt caps k cmd), bb (mvp_args_capb_mt L d' tg md2 mt caps k cmd),
          bb (mvp_args_capb_n15 L d' kn tg md2 mt caps k cmd), bb (mvp_dargs_capb_n15 L d' kn tg md2 mt caps k cmd),
          bb (mvp_cap_tel_wb L d' mvp_wx caps), map (fun ap : term * context_decl => let (a, p) := ap in
            [bb (mvp_arg_capb_mt L d' tg md2 mt caps k.1.2 a p); bb (mvp_arg_capb_n4 L d' tg md2 mt caps k.1.2 a p); bb (mvp_arg_capb_n6 L d' kn tg md2 mt caps k.1.2 a p); bb (mvp_sopenz11_arg_mb L d' kn tg md2 caps k.1.2 a p);
             bb (mvp_sopenz12_arg_mb L d' kn tg md2 mt caps k.1.2 a p); bb (mvp_sopenz13_arg_mb L d' kn tg md2 mt caps k.1.2 a p);
             bb (mvp_sopenz14_arg_mb L d' kn tg md2 mt caps k.1.2 a p);
             bb (tau_free tg (#|caps| + #|md2.(ind_params)|) a); bb (tau_free kn (#|caps| + #|md2.(ind_params)|) a)])
            (combine k.2 (List.rev cmd.(ind_params))))
      | None => (9, 9, 9, 9, 9, []) end) (mvp_bkeys T))
  | None => None
  end.
Time Eval vm_compute in (let r := mkb0 rest0 in ck true orc_c r.1 kn (mvp_kk_ren r.2 kn md)).
End P.
