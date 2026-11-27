From MetaRocq.SetModel Require Import NestedMvpXOracle ModelNestedIndexedRealization NestedMvpBornBeta2 NestedMvpIContainer NestedMvpNonUniform.
From MetaRocq.PCUIC Require Import PCUICReflect.
From MetaRocq.SetModel Require Import SetTheory NestedMvpBornRank ModelNestedBornDen ModelNestedBornCert NestedMvpZeta NestedMvpNormGenUpA NestedMvpBornNoInner ModelNestedFieldOkG ModelNestedTau ModelNestedNewInd.
Module P (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornCert.ModelNestedBornCert Z C.
Import FX FX.BX FX.BX.BF FX.BX.BF.KE FX.BX.BF.KE.KM FX.BX.BF.KE.KM.E.
Import L TauCorr BornCorrR BornTau BornDen.
Definition ck (d' : global_declarations) (kn : kername) (md' : mutual_inductive_body) :=
  match mvp_born_pre_env_upa d' kn md', mvp_zeta_block kn md' with
  | Some X, Some md1 =>
    let md := mvp_np_md X in
    let tg := mvp_target_name d' kn in
    let B := mvp_kkbx_bshare (orc := orc_c) true ftf0 (ft2f0 (orc := orc_c)) d' kn md in
    let mt := B.(bsh_mt) in
    let noocc := fun d : context_decl => no_ind_occ kn d.(decl_type) && no_ind_occ tg d.(decl_type) in
    Some [match mvp_kkbx_pre d' kn md' with Some md2 => md2 == md | None => false end;
     mvp_np_okb X; closedu_mindb X; no_projsb X; mvp_monomorphicb X;
     (match X.(ind_variance) with None => true | Some _ => false end);
     tau_nopib tg mt xpredT; mvp_fields_okb_g (mvp_iocc_ix d' kn) kn tg md;
     forallb noocc (mvp_np_gs X);
     forallb (fun bj => negb (Sort.is_propositional bj.(ind_sort)) &&
       forallb (fun c => forallb is_assumption c.(cstr_args)) bj.(ind_ctors) &&
       forallb (fun d => negb (isSome d.(decl_body)) && noocc d) bj.(ind_indices)) X.(ind_bodies);
     mvp_innerd1_ix d' kn tg md (mvp_inner_keys_ix d' kn tg md);
     mvp_closedb (declared_name (mk_global_env typing_environment.(universes) ((kn, InductiveDecl X) :: d') typing_environment.(retroknowledge))) X;
     mvp_nocase_block kn md'; negb (is_nil md'.(ind_bodies)); mvp_monomorphicb md';
     (match md'.(ind_variance) with None => true | Some _ => false end); closedu_mindb md1]
  | _, _ => None
  end.
Time Eval vm_compute in (let r := mkb0 rest0 in ck r.1 kn (mvp_kk_ren r.2 kn md)).
End P.
