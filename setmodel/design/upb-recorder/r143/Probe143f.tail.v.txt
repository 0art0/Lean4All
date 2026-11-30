From MetaRocq.SetModel Require Import NestedMvpXOracle ModelNestedIndexedRealization NestedMvpBornBeta2 NestedMvpIContainer NestedMvpNonUniform.
From MetaRocq.PCUIC Require Import PCUICReflect.
From MetaRocq.SetModel Require Import NestedMvpArgSOpenD15 NestedMvpArgUp NestedMvpArgSOpenZ NestedMvpArgSOpenZ11 NestedMvpArgSOpenZ12 NestedMvpArgSOpenZ13 NestedMvpArgSOpenZ14.
Module P (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornDen.ModelNestedBornDen Z C.
Import L TauCorr BornCorrR BornTau BornDen.
Definition kcode x : nat := match x with ik_rec _ _ => 0 | ik_fixed => 1 | _ => 2 end.
(* run 143: the terms of the fixed fields of keys 5 and 8 where the target field differs from the source spec *)
Fixpoint fls (d' : global_declarations) tg ftx ft2x key kc (cmd mt : mutual_inductive_body) m (fd : list term) (q : nat) (Tc Tt : context) {struct Tc} :=
  match Tc, Tt with
  | c :: Tc, t :: Tt =>
     let c1 := classify_ifield kc xpredT (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) q c.(decl_type) in
     let c2 := classify_ifield tg xpredT (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q + m) t.(decl_type) in
     let ts := tau_spec key.1.2 key.2 q c.(decl_type) in
     let r := mvp_born_red_b2 (orc := orc_c) (ft := ftx) (ft2 := ft2x) d' tg true key q c.(decl_type) in
     (if (kcode c1 =? 1) && negb (ts == t.(decl_type)) then [(q, kcode c2, #|fd|, ts, t.(decl_type), r)] else []) ++
     fls d' tg ftx ft2x key kc cmd mt m (mvp_fdom tg kc c.(decl_type) ts :: fd) (S q) Tc Tt
  | _, _ => [] end.
Definition ck (d' : global_declarations) (kn : kername) (md' : mutual_inductive_body) :=
  match mvp_kkbx_pre d' kn md' with
  | Some md2 =>
    let tg := mvp_target_name d' kn in
    let b := mvp_kkbx_bshare (orc := orc_c) true ftf0 (ft2f0 (orc := orc_c)) d' kn md2 in
    let T := bsh_T b in let mt := bsh_mt b in
    let ftx := ftf0 d' kn tg md2 in
    let ft2x := ft2f0 (orc := orc_c) d' kn tg md2 in
    match mvp_bkeys T with
    | [] => None
    | dk :: _ =>
      let lv ue caps ui a p :=
        if mvp_arg_capb_mt (orc := orc_c) ue d' tg md2 mt caps ui a p then 0 else
        if mvp_arg_capb_n4 (orc := orc_c) ue d' tg md2 mt caps ui a p then 1 else
        if mvp_arg_capb_n6 (orc := orc_c) ue d' kn tg md2 mt caps ui a p then 2 else
        if mvp_arg_capb_n11 (orc := orc_c) ue d' kn tg md2 mt caps ui a p then 3 else
        if mvp_arg_capb_n12 (orc := orc_c) ue d' kn tg md2 mt caps ui a p then 4 else
        if mvp_arg_capb_n13 (orc := orc_c) ue d' kn tg md2 mt caps ui a p then 5 else
        if mvp_arg_capb_n14 (orc := orc_c) ue d' kn tg md2 mt caps ui a p then 6 else 9 in
      let one ue k cmd := (map2 (lv ue (mvp_bcaps T k) k.1.2) k.2 (List.rev cmd.(ind_params)),
          mvp_args_capb_n15 (orc := orc_c) ue d' kn tg md2 mt (mvp_bcaps T k) k cmd) in
      Some (map (fun k => match mvp_container d' k with Some cmd =>
          Some (one None k cmd, one (Some (Lff0 d' kn md' md2 T)) k cmd)
          | None => None end) (mvp_bkeys T)) end | None => None end.
Time Eval vm_compute in (let r := mkb0 rest0 in ck r.1 kn (mvp_kk_ren r.2 kn md)).
End P.
