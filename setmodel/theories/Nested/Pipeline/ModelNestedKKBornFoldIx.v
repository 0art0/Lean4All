(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool MetaRocq.Utils.utils MetaRocq.Common.config.
Require MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment MetaRocq.PCUIC.PCUICAst.
Require MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.SetModel.Nested.NestedMvpUpInd.
Require MetaRocq.SetModel.Nested.NestedMvpNorm MetaRocq.SetModel.Nested.NestedMvpNormPass.
Require MetaRocq.SetModel.Nested.NestedMvpNormPassOn MetaRocq.SetModel.Nested.NestedMvpZeta.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpNormGen.

Module NestedMvpNormGenUpA.
(** * Run 133 (G1): pushing an arity lift into a lambda, in the UNTRUSTED generator

    After the environment walk of [NestedMvpNormGen] has δβ-unfolded a
    whitelisted constant (e.g. [conv_predicate]), a field type can contain
    an arity lift of a function, [tUpA (Π x1..xk. s) s' (fun x1..xk => b)],
    at a position the certified reducer can reach.  The reducer already
    turns such a node into [fun x1..xk => tUp s s' b'] ([nc_eta], then
    [nc_upab] under the new binder, at each level, then [nc_beta]s under the
    final lift), but the generator of [NestedMvpNormGen] does not emit these
    steps.  This file adds them as a further walk on the reduct of the old
    certificate, followed by a closing environment walk ([mvp_ngen_full])
    that contracts the β redexes left under the lift.

    Like every generator, this file only PRODUCES a candidate table read by
    the certified pass [mvp_norm_block_g]; nothing here is trusted and
    nothing here is proved.  Every certificate is checked with [mvp_nred]
    on the term it was made for, and the old certificate is kept when the
    extended one does not apply.  The old generator and the old pre-pass
    [mvp_born_pre_env] are unchanged; the new pre-pass has a new name. *)
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils.
Import MetaRocq.SetModel.Nested.NestedMvpUpInd MetaRocq.SetModel.Nested.NestedMvpNorm MetaRocq.SetModel.Nested.NestedMvpNormPass MetaRocq.SetModel.Nested.NestedMvpNormPassOn MetaRocq.SetModel.Nested.NestedMvpZeta MetaRocq.SetModel.Nested.Pipeline.NestedMvpNormGen.

(** The push at one arity lift whose arity is [T]: η, then the [nc_upab]
    step under the new binder; the lift that [nc_upab] leaves on the body
    is again an arity lift as long as the codomain is a product, and the
    step is repeated there.  Structural on [T] (one level per product). *)
Fixpoint mvp_upa_push (T : term) : mvp_nc :=
  match T with
  | tProd _ _ _ _ B =>
    nc_seq nc_eta (nc_lam (mvp_nseq nc_upab
      (match B with tProd _ _ _ _ _ => mvp_upa_push B | _ => nc_id end)))
  | _ => nc_id
  end.

(** The walk: an arity lift of a lambda is pushed; elsewhere the walk
    descends along the positions the certificate language can rewrite. *)
Fixpoint mvp_upa_walk (t : term) : mvp_nc :=
  match t with
  | tUpA T _ (tLambda _ _ _ _ _ _) => mvp_upa_push T
  | tApp _ _ _ _ _ f a =>
    mvp_nseq (match mvp_upa_walk f with nc_id => nc_id | c => nc_fun c end)
             (match mvp_upa_walk a with nc_id => nc_id | c => nc_arg c end)
  | tLambda _ _ _ _ _ b => match mvp_upa_walk b with nc_id => nc_id | c => nc_lam c end
  | tProd _ _ _ _ B => match mvp_upa_walk B with nc_id => nc_id | c => nc_cod c end
  | tUp _ _ A => match mvp_upa_walk A with nc_id => nc_id | c => nc_up c end
  | tInd _ _ args =>
    let fix go n args :=
      match args with
      | [] => nc_id
      | a :: args => mvp_nseq (match mvp_upa_walk a with nc_id => nc_id | c => nc_ind n c end) (go (S n) args)
      end in
    go 0 args
  | _ => nc_id
  end.

Section GenUpA.
Context (lk : kername -> option global_decl) {nfl : mvp_nfl} (kn : kername) (ks : list kername).

(** The old certificate, then the push on its reduct, then a closing
    environment walk; checked on the field type, else the old one. *)
Definition mvp_ngen_full_upa (t : term) : mvp_nc :=
  let c0 := mvp_ngen_full lk kn ks t in
  match mvp_nred lk c0 t with
  | Some t1 =>
    match mvp_upa_walk t1 with
    | nc_id => c0
    | c1 =>
      match mvp_nred lk c1 t1 with
      | Some t2 =>
        let c := mvp_nseq c0 (mvp_nseq c1 (mvp_ngen_full lk kn ks t2)) in
        match mvp_nred lk c t with Some _ => c | None => c0 end
      | None => c0
      end
    end
  | None => c0
  end.

(** The table: [mvp_ngen_table_env] with the extended certificates. *)
Definition mvp_ngen_table_env_upa (md : mutual_inductive_body) : list (term × mvp_nc) :=
  flat_map (fun b => flat_map (fun c => flat_map (fun d =>
      if mvp_nonrecb kn d.(decl_type) && mvp_nmentions kn d.(decl_type) then
        match mvp_ngen_full_upa d.(decl_type) with nc_id => [] | cc => [(d.(decl_type), cc)] end
      else []) c.(cstr_args)) b.(ind_ctors)) md.(ind_bodies).
End GenUpA.

(** The pre-pass of the born route with the extended table (twin of
    [mvp_born_pre_env]; same certified pass, other candidate table). *)
Definition mvp_born_pre_env_upa (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) :
  option mutual_inductive_body :=
  match mvp_zeta_block kn md with
  | Some md1 =>
    let lk := mvp_norm_lk rest kn md1 in
    mvp_norm_block_g mvp_nfl_on lk (mvp_ngen_table_env_upa lk (nfl := mvp_nfl_on) kn (mvp_env_consts rest) md1) kn md1
  | None => None
  end.
End NestedMvpNormGenUpA.

(* ---- run 212: host file ModelNestedKKBornFoldIx.v ---- *)
(** * Runs 136–137 (A6, born arm of link L7 under A′ with the G2 share): the fold
    with the born G2 (ix) compile at the replaced steps

    [mvp_mutualize_kkbx] is [mvp_mutualize_kkb] (ModelNestedKKBornFold.v)
    with one change at a replaced step: the renamed source block [md'] is
    first made uniform ([mvp_np_md], A′), then passed through the
    pre-environment pass with the extended table
    ([mvp_born_pre_env_upa]), and the block put at the fresh name is the
    G2 share [mvp_bshare_bixk_n3_ix] of the result.  This is the layout of
    the acceptance probes of runs 133–136 on [convSpec0].
    - [mvp_born_pre_env_upa_ex]: the pass with the extended table is an
      instance of [mvp_born_pre_ex], so the universe and [on_inductive]
      facts come from NestedMvpBornPreG.v (generalised in place, run 137);
    - [mvp_kkbx_born_okb]: the decidable checks of a replaced step: the A′
      side checks ([mvp_np_okbw], [mvp_np_checkb2], [mvp_np_wfub],
      [mvp_np_sideb]) and the premises of [mvp_born_ix_final_bodies_g] and
      of [nested_target_step_born_final_ix] at the pass result;
    - [mvp_kkbx_cert]: the per-step certificate: [mvp_ue_ok] of the level
      table (a Prop) and the model link L6 ([kbx_tau]); the body check is
      NOT a field any more (discharged by [mvp_born_ix_final_bodies_g]);
    - [mvp_kkbx_born_core], [mvp_kkbx_env_step], [mvp_kkbx_env_plain]: the
      fold below the top;
    - [mvp_kkbx_env_model_fold]: the top, kept, renamed, re-checked
      ([mvp_k_keptb_stdp]) and compiled the same A′/ix way: the core is
      generic in the criterion (the A′ re-check [np_on_inductive_b] is
      generic through [MvpNpPos], NestedMvpNpOnInd.v), so it runs at
      [mvp_true_pc] for the top. *)
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICPositivityDefault PCUICWeakeningEnvTyp
  PCUICWfUniverses PCUICGuardSpecification PCUICUnivSubstitutionConv.
From MetaRocq.SafeChecker Require Import PCUICStructuralGuardCorrect.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelSets ModelPCUICLemmas ModelInterp ModelSound
  ModelGlobal ModelInductive ConsistencySpec ModelTypedOccurrences ModelNestedTau ModelNestedNewInd
  SupportedSpec SupportedNestedSpec NestedMvpIContainer NestedMvpCompile NestedMvpTarget NestedMvpInfer
  NestedSupportedTarget NestedMvpBodyCheck NestedMvpConv NestedMvpConvD
  ModelNestedGenv ModelNestedEnv NestedMvpMutualize NestedMvpMutualizeK NestedMvpMutualizePos
  NestedMvpMutualizeKLast NestedMvpMutualizeKCheck NestedMvpMutualizeKKept
  NestedMvpMutualizeKKeptP NestedMvpMutualizeKK NestedMvpMutualizeKKModel
  NestedMvpMutualizeKKEnv NestedMvpShare NestedMvpBorn NestedMvpBornChecks NestedMvpBornBody
  ModelNestedBlockRealization ModelNestedKKBorn NestedMutualDeclarations
  NestedMvpNormPass NestedMvpNormGen NestedMvpBornPreG
  NestedMvpBornBeta2 NestedMvpBornNu NestedMvpBornFinal NestedMvpBornFinalStep
  ModelNestedKKBornFinal NestedMvpBornRank.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpMutualizeKLast.NestedMvpMutualizeKWf MetaRocq.SetModel.Nested.Pipeline.ModelNestedKKBorn.ModelNestedBornStep.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICClosed PCUICTyping
  PCUICGuardSpecification PCUICWfUniverses PCUICWeakeningTyp PCUICPositivityDefault.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax
  NestedMutualChecking NestedStagedTyping
  NestedMvpCompile NestedMvpCvLead NestedMvpTarget NestedMvpInfer NestedMvpIContainer NestedMvpILead
  NestedMvpCtorTyping NestedMvpShare NestedMvpBorn NestedMvpBornChecks NestedMvpBornIxW NestedMvpBornNu
  NestedMvpArgSOpenD15 NestedMvpBornBeta2 NestedMvpBornGxS NestedMvpBornL11
  NestedMvpBornFinal NestedMvpBornArity NestedMvpBornLevels
  NestedMvpBodyCheck NestedMvpBornCtorN2 NestedMvpBornFinalStep NestedMvpBornOrigBx NestedMvpBornCtorAsm NestedMvpBornBodiesFinal NestedMvpBornFieldCkC NestedMvpBornCtorN15
  NestedMvpBornLp NestedMvpBornN2Bridge NestedMvpBornLeadGx2 NestedMvpBornLx NestedMvpBornOld NestedMvpBornTyping NestedMvpBornChecksN3 NestedMvpLateG NestedMvpBornCtor NestedMvpBornBodyFinalU2.
Import MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.NestedMvpBornKey MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornGxS.NestedMvpBornN15 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinal.NestedMvpBornArityN2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinal.NestedMvpBornArityFinal MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinal.NestedMvpBornValidN2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal.NestedMvpBornBodyFinal MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal.NestedMvpBornTyckAll MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorN15.NestedMvpUeMono MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal.NestedMvpEnvLevels MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornN2Bridge.NestedMvpFixLeq MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorN2.NestedMvpFixN2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorN2.NestedMvpBornLeadN2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodyFinalU2.NestedMvpFixLeq2.
From MetaRocq.SetModel Require Import NestedMvpCompileIx NestedMvpShareIx NestedMvpBornBodiesIx NestedMvpBornCopiesG.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesIx.NestedMvpBornArIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesIx.NestedMvpBodyCheckAr MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesIx.NestedMvpBornCopiesIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx.NestedMvpIndexed3.
From MetaRocq.SafeChecker Require Import PCUICStructuralGuardCorrect PCUICStructuralGuard.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelNestedGenv NestedSupportedTarget NestedMvpNonUniform NestedMvpNonUniformCheck2 NestedMvpNpOnInd NestedMvpNpIndSortsB NestedMvpBornBodiesIx NestedMvpBornFinalStepIx.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesIx.NestedMvpBornFinalStepNp.
From MetaRocq.SetModel Require Import NestedMvpOrigIxChecks NestedMvpBornOrigIx NestedMvpShareIx NestedMvpBornBodiesIx NestedMvpBornOrigCv NestedMvpBornBodiesFinalU2.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpOrigIxChecks.NestedMvpOrigIxChecks2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx.NestedMvpBornTwinsIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx.NestedMvpIndexed3 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesIx.NestedMvpBornCopiesIx.
From MetaRocq.SafeChecker Require Import PCUICStructuralGuard.
From MetaRocq.SetModel Require Import ModelNestedKKBornFold NestedMvpNonUniform NestedMvpNonUniformCheck2 NestedMvpNpOnInd NestedMvpNpIndSortsB
  NestedMvpCompileIx NestedMvpShareIx NestedMvpBornFinalStepIx NestedMvpBornBodiesIx NestedMvpBornBodiesFinalU2
  NestedMvpOrigIxChecks NestedMvpBornOrigCv NestedMvpBornBodiesFinal
  NestedMvpZeta NestedMvpNormPassOn.
Import MetaRocq.SetModel.Nested.NestedMvpCtorTyping.NestedMvpZetaTypingG.
Import ModelNestedKKBornFoldIx.NestedMvpNormGenUpA MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesIx.NestedMvpBornCopiesIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx.NestedMvpIndexed3 MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx.NestedMvpBornTwinsIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal.NestedMvpBornTyckAll MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal.NestedMvpEnvLevels.
Set Default Goal Selector "!".
Import PCUICEnvironment.

(** The A′ pass with the extended table is an instance of
    [mvp_born_pre_ex] (NestedMvpBornPreG.v). *)
Lemma mvp_born_pre_env_upa_ex rest kn md0 md : mvp_born_pre_env_upa rest kn md0 = Some md -> mvp_born_pre_ex rest kn md0 md.
Proof.
  rw /mvp_born_pre_env_upa. destruct (mvp_zeta_block kn md0) as [md1|] eqn:hz; [|discriminate].
  intros hn. eexists md1, _. split; [exact hz|exact hn].
Qed.


(** ** The fold *)
Section KKBXFoldDef.
Context {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab}.
Context (sb : bool)
  (ftf : global_declarations -> kername -> kername -> mutual_inductive_body -> mvp_ftab)
  (ft2f : global_declarations -> kername -> kername -> mutual_inductive_body -> mvp_ftab2)
  (cs : list kername).

(** The pre-environment pass of a replaced step, after the non-uniform
    parameters are made indices ([mvp_np_md], A′) and with the extended
    candidate table ([mvp_born_pre_env_upa]). *)
Definition mvp_kkbx_pre (d' : global_declarations) (kn : kername) (md' : mutual_inductive_body) :
  option mutual_inductive_body :=
  mvp_born_pre_env_upa d' kn (mvp_np_md md').

(** The born data of the pre-environment block [md2] over [d'], under the
    tables of the step. *)
Definition mvp_kkbx_bshare (d' : global_declarations) (kn : kername) (md2 : mutual_inductive_body) : mvp_bshared :=
  let tg := mvp_target_name d' kn in
  mvp_bshare_bixk_n3_ix (ft := ftf d' kn tg md2) (ft2 := ft2f d' kn tg md2) sb d' kn tg md2.

(** The block of a replaced step.  When the pre-environment pass fails the
    plain compile is kept (the check of the fold refuses that step). *)
Definition mvp_kkbx_block (d' : global_declarations) (kn : kername) (md' : mutual_inductive_body)
  : mutual_inductive_body :=
  match mvp_kkbx_pre d' kn md' with
  | Some md2 => (mvp_kkbx_bshare d' kn md2).(bsh_mt)
  | None => mvp_compile d' kn (mvp_target_name d' kn) md'
  end.

Definition mvp_kkbx_fstep (d' : global_declarations) (ρ : list (kername × kername))
  (kn : kername) (md : mutual_inductive_body) : global_declarations × list (kername × kername) :=
  let md' := mvp_kk_ren ρ kn md in
  if mvp_k_replb cs kn md then
    let tg := mvp_target_name d' kn in
    ((kn, InductiveDecl md') :: (tg, InductiveDecl (mvp_kkbx_block d' kn md')) :: d', (kn, tg) :: ρ)
  else ((kn, InductiveDecl md') :: d', ρ).

Fixpoint mvp_mutualize_kkbx (decls : global_declarations)
  : global_declarations × list (kername × kername) :=
  match decls with
  | [] => ([], [])
  | (kn, ConstantDecl cb) :: rest =>
    let r := mvp_mutualize_kkbx rest in ((kn, ConstantDecl cb) :: r.1, r.2)
  | (kn, InductiveDecl md) :: rest =>
    let r := mvp_mutualize_kkbx rest in mvp_kkbx_fstep r.1 r.2 kn md
  end.

Lemma mvp_kkbx_fstep_repl d' ρ kn md :
  mvp_k_replb cs kn md ->
  mvp_kkbx_fstep d' ρ kn md =
  ((kn, InductiveDecl (mvp_kk_ren ρ kn md)) ::
   (mvp_target_name d' kn, InductiveDecl (mvp_kkbx_block d' kn (mvp_kk_ren ρ kn md))) :: d',
   (kn, mvp_target_name d' kn) :: ρ).
Proof. intros h. by rw /mvp_kkbx_fstep h. Qed.

Lemma mvp_kkbx_fstep_kept d' ρ kn md :
  mvp_k_replb cs kn md = false ->
  mvp_kkbx_fstep d' ρ kn md = ((kn, InductiveDecl (mvp_kk_ren ρ kn md)) :: d', ρ).
Proof. intros h. by rw /mvp_kkbx_fstep h. Qed.

(** The alias domain is the list of replaced names, as for the plain fold. *)
Lemma mvp_kkbx_dom decls : map fst (mvp_mutualize_kkbx decls).2 = mvp_k_repl cs decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn; [reflexivity|exact IH|].
  rw /mvp_kkbx_fstep. case: mvp_k_replb => /=; by rw IH.
Qed.

End KKBXFoldDef.

(** ** The decidable checks of a replaced step *)
Section KKBXBornOk.
Context {orc : mvp_orc} {hxf : mvp_hxf} {cf : checker_flags}.
Context (sb : bool) (wd : bool).

(** The premises of [mvp_born_ix_final_bodies_g] and of
    [nested_target_step_born_final_ix] at the pass result [md2]. *)
Definition mvp_kkbx_stepchk {ft : mvp_ftab} {ft2 : mvp_ftab2} (Σ0 : global_env) (kn tg : kername)
  (md2 : mutual_inductive_body) (Lf : mvp_btab -> LevelSet.t) : bool :=
  let D := Σ0.(declarations) in
  let b := mvp_bshare_bixk_n3_ix (orc := orc) sb D kn tg md2 in
  let bo := mvp_bshare_ix_old (orc := orc) Σ0 kn tg md2 sb in
  let ik := mvp_inner_keys_ix D kn tg md2 in
  forallb is_assumption md2.(ind_params) &&
  mvp_born_origs_itargetb_g tg md2 b.(bsh_sh).(msh_origs) &&
  mvp_born_okb_final sb D kn tg md2 Lf b &&
  mvp_source_okb md2 && mvp_block_okb md2 && mvp_indexed_capb3 D kn tg md2 &&
  mvp_born_consb_t D md2 [] b.(bsh_T) &&
  mvp_born_okb_final sb D kn tg md2 Lf bo &&
  mvp_born_cps0b md2 b.(bsh_cps) &&
  NestedMvpBornBodiesFinalU2.mvp_born_keys_icontb D bo &&
  NestedMvpBornBodiesFinalU2.mvp_born_keys_chkb2 sb D tg md2 bo &&
  mvp_born_tyck_allb sb D tg md2 (mvp_tab_levels_e D md2 md2 b.(bsh_T)) bo &&
  mvp_late_okb_ix D kn tg md2 ik mvp_dx (mvp_late_cv3 D kn md2) &&
  mvp_orig_lead_ix D kn tg md2 ik (mvp_late_cv3 D kn md2) &&
  mvp_copy_sorts_ix D kn tg md2 ik &&
  mvp_caps_closed_ix D kn tg md2 ik &&
  mvp_caps_ok_ix D kn tg md2 ik && mvp_deps_gokb_ix D kn tg md2 ik wd &&
  mvp_indexed_cvb_ix D kn tg md2 (mvp_late_cv3 D kn md2) &&
  mvp_born_oldkeyb_ix D kn tg md2 b.(bsh_T).

End KKBXBornOk.

Module ModelNestedKKBornFoldIx (Import Z : IZFU) (Import C : ChoiceOp Z).
Module Import BX := ModelNestedKKBornFold.ModelNestedKKBornFold Z C.
Import BX.BF BX.BF.KE BX.BF.KE.KM BX.BF.KE.KM.E BX.BF.KE.KM.E.TauGenv BX.BF.KE.KM.E.L.

(** *** The internal acceptance of a replaced step (run 138: defined in the
    functor, so that it can also check, on the emitted block, the
    syntactic conditions of the τ correspondence (R137-L6 §4): [tau_block_okb],
    universe closedness, no projections, a monomorphic pass result, the
    source-transfer conditions and the acyclicity of the born links
    ([mvp_brank_okb]).  These conjuncts are not used yet by
    [mvp_kkbx_born_core]; they are premises of link L6. *)
Section KKBXBornOk.
Context {orc : mvp_orc} {hxf : mvp_hxf} {cf : checker_flags}.
Context (sb : bool) (wd : bool)
  (ftf : global_declarations -> kername -> kername -> mutual_inductive_body -> mvp_ftab)
  (ft2f : global_declarations -> kername -> kername -> mutual_inductive_body -> mvp_ftab2)
  (Lff : global_declarations -> kername -> mutual_inductive_body -> mutual_inductive_body -> mvp_btab -> LevelSet.t).

Definition mvp_kkbx_born_xokb (d' : global_declarations) (kn : kername) (md2 : mutual_inductive_body) : bool :=
  let tg := mvp_target_name d' kn in
  let b := mvp_kkbx_bshare (orc := orc) sb ftf ft2f d' kn md2 in
  let mt := b.(bsh_mt) in
  let T := b.(bsh_T) in
  let no := #|md2.(ind_bodies)| in
  if TauCorr.tau_block_okb tg mt then
  if closedu_mindb md2 then if closedu_mindb mt then if no_projsb md2 then
  if mvp_monomorphicb md2 then if mvp_bounded_okb kn md2 then
  if mvp_indices_okb kn tg md2 then if mvp_params_noocb kn tg md2 then
    mvp_brank_okb d' tg no mt T (mvp_brank d' tg no mt T)
  else false else false else false else false else false else false else false else false.

Definition mvp_kkbx_born_okb (univs : ContextSet.t) (retro : Retroknowledge.t)
  (d' : global_declarations) (kn : kername) (md' : mutual_inductive_body) : bool :=
  let Σ0 := mk_global_env univs d' retro in
  mvp_np_okbw md' && mvp_np_checkb2 d' kn md' &&
  mvp_np_wfub (arities_env (Σ0, md'.(ind_universes)) kn (mvp_np_md md')) (mvp_np_md md') &&
  mvp_np_sideb (global_ext_constraints (Σ0, md'.(ind_universes))) md' &&
  match mvp_kkbx_pre d' kn md' with
  | Some md2 =>
    let tg := mvp_target_name d' kn in
    mvp_kkbx_stepchk (ft := ftf d' kn tg md2) (ft2 := ft2f d' kn tg md2) sb wd Σ0 kn tg md2 (Lff d' kn md' md2) &&
    mvp_kkbx_born_xokb d' kn md2
  | None => false
  end.
End KKBXBornOk.

Section KKBXFold.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf} {cf : checker_flags}.
Context (sb : bool) (wd : bool)
  (ftf : global_declarations -> kername -> kername -> mutual_inductive_body -> mvp_ftab)
  (ft2f : global_declarations -> kername -> kername -> mutual_inductive_body -> mvp_ftab2)
  (Lff : global_declarations -> kername -> mutual_inductive_body -> mutual_inductive_body -> mvp_btab -> LevelSet.t)
  (cs : list kername).
Local Abbreviation mkb := (mvp_mutualize_kkbx (orc := orc) sb ftf ft2f cs).
Local Abbreviation blk := (mvp_kkbx_block (orc := orc) sb ftf ft2f).
Local Abbreviation bokb := (mvp_kkbx_born_okb (orc := orc) sb wd ftf ft2f Lff).

#[local] Instance mvp_kkbxd_pst : PositivityStable := PCUICWeakeningEnvTyp.comparison_positivity_stable.
#[local] Instance mvp_kkbxd_true_pst : @PositivityStable mvp_true_pc.
Proof. constructor; intros; exact tt. Qed.
#[local] Instance mvp_kkbxd_true_npos : MvpNpPos mvp_true_pc := fun _ _ _ _ => tt.

(** Run 169: the alias of a born step.  The model [g'] of the step
    interprets the bodies of [kn] below [nb] as the τ-images of the
    translated block [mt] at [tg] in a genv [gt] agreeing with [g'] off
    [kn] (used to keep the translated blocks in the environment). *)
Definition born_alias (g' : genv) (kn tg : kername) (mt : mutual_inductive_body) (nb : nat) : Type :=
  ∑ (gt : genv) (caps : nat -> nat), ModelSets.Box (genv_agree (fun c => negb (kn == c)) g' gt) ×
    (forall j u v a, j < nb -> g'.(g_ind) (mkInd kn j) u v a = tau_ind gt tg mt caps j u v a).

(** *** The per-step certificate of a replaced step *)
Record mvp_kkbx_cert (univs : ContextSet.t) (retro : Retroknowledge.t) (d' : global_declarations)
  (kn : kername) (md' : mutual_inductive_body) : Type := {
  kbx_md2 : mutual_inductive_body;
  kbx_pre : mvp_kkbx_pre d' kn md' = Some kbx_md2;
  (** the level table covers the levels of the emitted block (a Prop, as
      [hue] of the born step) *)
  kbx_ue :
    let tg := mvp_target_name d' kn in
    mvp_ue_ok (Some (Lff d' kn md' kbx_md2
      (mvp_kkbx_bshare (orc := orc) sb ftf ft2f d' kn kbx_md2).(bsh_T)))
      (global_ext_levels (mk_global_env univs d' retro, kbx_md2.(ind_universes)));
  (** link L6 (with the A′ and pre-environment passes) *)
  kbx_tau : forall g : genv,
    let tg := mvp_target_name d' kn in
    let mt := blk d' kn md' in
    realized_env_model (mk_global_env univs d' retro) g ->
    realized_env_model (mk_global_env univs ((tg, InductiveDecl mt) :: d') retro) (block_step g tg mt) ->
    ∑ g' : genv, realized_env_model
      (mk_global_env univs ((kn, InductiveDecl md') :: (tg, InductiveDecl mt) :: d') retro) g' ×
      born_alias g' kn tg mt #|md'.(ind_bodies)| }.

(** The A′ on_inductive, the pass, the born G2 step with its bodies, then
    the certificate. *)
(** Run 236: the joint fold component.  A born step's alias together
    with the g_ind agreement of the step off the born and target names and
    the born group of the step (scope: the born name and the names of the
    step's source environment [Σr]). *)
Definition born_aliasg (g0 g' : genv) (kn tg : kername) (mt : mutual_inductive_body) (nb : nat)
  (Σr : global_env) : Type :=
  born_alias g' kn tg mt nb ×
  ModelSets.Box (gind_agree (fun c => negb (kn == c) && negb (tg == c)) g0 g') ×
  born_group (fun c => (kn == c) || declared_name Σr c) g'.

(** The certificate with the joint component: the old certificate and
    the stronger L6 field. *)
Record mvp_kkbx_certg (univs : ContextSet.t) (retro : Retroknowledge.t) (d' : global_declarations)
  (kn : kername) (md' : mutual_inductive_body) : Type := {
  kbg_cert : mvp_kkbx_cert univs retro d' kn md';
  kbg_tau : forall g : genv,
    let tg := mvp_target_name d' kn in
    let mt := blk d' kn md' in
    realized_env_model (mk_global_env univs d' retro) g ->
    realized_env_model (mk_global_env univs ((tg, InductiveDecl mt) :: d') retro) (block_step g tg mt) ->
    ∑ g' : genv, realized_env_model
      (mk_global_env univs ((kn, InductiveDecl md') :: (tg, InductiveDecl mt) :: d') retro) g' ×
      born_aliasg g g' kn tg mt #|md'.(ind_bodies)| (mk_global_env univs d' retro) }.

(** The core, generic in what the L6 field returns besides the model
    (run 236; [mvp_kkbx_born_core] and [mvp_kkbx_born_coreg] are its
    instances). *)
Lemma mvp_kkbx_born_core_gen {pcd : PositivityCriterion} {pstd : PositivityStable} {hnposd : MvpNpPos pcd} {hpxs : mvp_px_sound hxf} univs retro d' kn md' (g : genv)
  {hup : mvp_up_sound univs.2} (A : genv -> genv -> Type) :
  let Σ0 := mk_global_env univs d' retro in
  let tg := mvp_target_name d' kn in
  let mt := blk d' kn md' in
  wf (positivity_criterion := pcuic_positivity_criterion) Σ0 ->
  wf (positivity_criterion := pcd) (mk_global_env univs ((kn, InductiveDecl md') :: d') retro) ->
  realized_env_model Σ0 g ->
  bokb univs retro d' kn md' ->
  mvp_kkbx_cert univs retro d' kn md' ->
  (forall g : genv, realized_env_model Σ0 g ->
    realized_env_model (mk_global_env univs ((tg, InductiveDecl mt) :: d') retro) (block_step g tg mt) ->
    ∑ g' : genv, realized_env_model
      (mk_global_env univs ((kn, InductiveDecl md') :: (tg, InductiveDecl mt) :: d') retro) g' × A g g') ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs ((tg, InductiveDecl mt) :: d') retro) ×
  ∑ g' : genv, realized_env_model
    (mk_global_env univs ((kn, InductiveDecl md') :: (tg, InductiveDecl mt) :: d') retro) g' ×
    A g g'.
Proof.
  intros Σ0 tg mt w wk Rg hok [md2 hpre hue _] htau.
  have [fkn [hud onI]] : fresh_global kn d' × on_udecl univs md'.(ind_universes) ×
    on_inductive (pc := pcd) (lift_typing typing) (Σ0, md'.(ind_universes)) kn md'.
  { destruct wk as [hu hd]. cbn in hd. depelim hd. destruct o as [f ud hud' on]. split; [exact f|]. split; [exact hud'|exact on]. }
  move: hok htau. rw /mvp_kkbx_born_okb /mt /mvp_kkbx_block hpre. fold Σ0 tg.
  move=> /andP [/andP [/andP [/andP [hnp hchk] hwu] hside] /andP [hck _]] htau.
  have wd0 : wf (positivity_criterion := pcd) Σ0.
  { destruct wk as [hu hd]. cbn in hd. depelim hd. split; [exact hu|exact hd]. }
  have onIn := np_on_inductive_b (orc := orc) (cf := cf) (gc := structural_guard_checker) (pc := pcd) (pst := pstd) (hnpos := hnposd) (gcc := structural_guard_checker_correct)
    Σ0 kn md' hnp (hup := hup) wd0 hud fkn onI hchk hwu hside.
  have eun := mvp_np_md_universes md'.
  have wn : wf (positivity_criterion := pcd)
    (mk_global_env univs ((kn, InductiveDecl (mvp_np_md md')) :: d') retro).
  { have wd1 := wd0. destruct wd1 as [hu hd]. split; [exact hu|]. cbn. constructor; [exact hd|].
    constructor; [exact fkn| |]; cbn; rw eun; [exact hud|exact onIn]. }
  have hpx := mvp_born_pre_env_upa_ex d' kn (mvp_np_md md') md2 hpre.
  have onI2 := mvp_born_pre_oi_g (gcc := structural_guard_checker_correct) (pcd := pcd)
    (pstd := pstd) univs retro d' kn (mvp_np_md md') md2 wn hpx.
  have hu2 : md2.(ind_universes) = (mvp_np_md md').(ind_universes)
    := mvp_born_pre_univ_g d' kn (mvp_np_md md') md2 hpx.
  rw eun in hu2, onI2. rw -hu2 in onI2, hud.
  move: hck. rw /mvp_kkbx_stepchk. cbn zeta.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [hpa hit] hfin] hsrc] hblk] hidx] hcs0] hok] hc0] hic] hk2] hty] hlate] hlead] hsorts] hccl] hcaps] hdeps] hidxi] hokk].
  have ftg : fresh_global tg d' := mvp_target_name_fresh d' kn.
  have ne : kn <> tg by (intros e'; exact (mvp_target_name_neq d' kn (eq_sym e'))).
  have hbod := mvp_born_ix_final_bodies_g (ft := ftf d' kn tg md2) (ft2 := ft2f d' kn tg md2)
    (gc := structural_guard_checker) (pc := mvp_triv_pc) (pst := mvp_triv_pst) (gcc := structural_guard_checker_correct)
    Σ0 kn tg md2 sb (Lff d' kn md' md2) hcs0 w mvp_triv_accepts hud fkn ftg ne onI2 hsrc hblk hpa hidx hue hok hc0 hic hk2 hty
    (wd := wd) hlate hlead hsorts hccl hcaps hdeps hidxi hokk.
  destruct (nested_target_step_born_final_ix (ft := ftf d' kn tg md2) (ft2 := ft2f d' kn tg md2) orc (pc := mvp_triv_pc)
    sb (Lff d' kn md' md2) univs retro d' kn md2 w mvp_triv_accepts hud fkn onI2 hpa hit hfin (hbod hup hpxs))
    as [wft [onT [[hsup hpl] hsh]]].
  split; [exact wft|].
  exact (htau g Rg (G.realized_cons_block univs retro tg (bsh_mt (mvp_bshare_bixk_n3_ix (ft := ftf d' kn tg md2) (ft2 := ft2f d' kn tg md2) sb d' kn tg md2)) d' g w ftg Rg hud onT hsup hpl)).
Qed.

Lemma mvp_kkbx_born_core {pcd : PositivityCriterion} {pstd : PositivityStable} {hnposd : MvpNpPos pcd} {hpxs : mvp_px_sound hxf} univs retro d' kn md' (g : genv)
  {hup : mvp_up_sound univs.2} :
  let Σ0 := mk_global_env univs d' retro in
  let tg := mvp_target_name d' kn in
  let mt := blk d' kn md' in
  wf (positivity_criterion := pcuic_positivity_criterion) Σ0 ->
  wf (positivity_criterion := pcd) (mk_global_env univs ((kn, InductiveDecl md') :: d') retro) ->
  realized_env_model Σ0 g ->
  bokb univs retro d' kn md' ->
  mvp_kkbx_cert univs retro d' kn md' ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs ((tg, InductiveDecl mt) :: d') retro) ×
  ∑ g' : genv, realized_env_model
    (mk_global_env univs ((kn, InductiveDecl md') :: (tg, InductiveDecl mt) :: d') retro) g' ×
    born_alias g' kn tg mt #|md'.(ind_bodies)|.
Proof.
  intros Σ0 tg mt w wk Rg hok c.
  exact (mvp_kkbx_born_core_gen (pcd := pcd) (pstd := pstd) (hnposd := hnposd) (hpxs := hpxs) univs retro d' kn md' g (hup := hup)
    (fun _ g' => born_alias g' kn tg mt #|md'.(ind_bodies)|) w wk Rg hok c (kbx_tau _ _ _ _ _ c)).
Qed.

(** Run 236: the core with the joint component. *)
Lemma mvp_kkbx_born_coreg {pcd : PositivityCriterion} {pstd : PositivityStable} {hnposd : MvpNpPos pcd} {hpxs : mvp_px_sound hxf} univs retro d' kn md' (g : genv)
  {hup : mvp_up_sound univs.2} :
  let Σ0 := mk_global_env univs d' retro in
  let tg := mvp_target_name d' kn in
  let mt := blk d' kn md' in
  wf (positivity_criterion := pcuic_positivity_criterion) Σ0 ->
  wf (positivity_criterion := pcd) (mk_global_env univs ((kn, InductiveDecl md') :: d') retro) ->
  realized_env_model Σ0 g ->
  bokb univs retro d' kn md' ->
  mvp_kkbx_certg univs retro d' kn md' ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs ((tg, InductiveDecl mt) :: d') retro) ×
  ∑ g' : genv, realized_env_model
    (mk_global_env univs ((kn, InductiveDecl md') :: (tg, InductiveDecl mt) :: d') retro) g' ×
    born_aliasg g g' kn tg mt #|md'.(ind_bodies)| Σ0.
Proof.
  intros Σ0 tg mt w wk Rg hok c.
  exact (mvp_kkbx_born_core_gen (pcd := pcd) (pstd := pstd) (hnposd := hnposd) (hpxs := hpxs) univs retro d' kn md' g (hup := hup)
    (fun g0 g' => born_aliasg g0 g' kn tg mt #|md'.(ind_bodies)| Σ0) w wk Rg hok (kbg_cert _ _ _ _ _ c) (kbg_tau _ _ _ _ _ c)).
Qed.

(** *** The decidable check of the fold *)
Definition mvp_kkbx_stepb univs retro (rest : global_declarations) (x : kername × global_decl) : bool :=
  let d' := (mkb rest).1 in
  let ρ := (mkb rest).2 in
  mvp_kk_freshb x.1 d' &&
  match x.2 with
  | ConstantDecl _ => true
  | InductiveDecl md =>
    let kn := x.1 in
    let md' := mvp_kk_ren ρ kn md in
    let tg := mvp_target_name d' kn in
    if mvp_k_replb cs kn md then bokb univs retro d' kn md'
    else
      mvp_s2_keys_okb d' kn tg md' &&
      mvp_closedb (declared_name (mk_global_env ContextSet.empty ((kn, InductiveDecl md') :: d') Retroknowledge.empty)) md' &&
      mvp_tbl_fok d' tg md' kn && mvp_nested_cap_okb d' kn md'
  end.

Fixpoint mvp_kkbx_envb univs retro (pre base : global_declarations) : bool :=
  match pre with
  | [] => true
  | x :: pre' => mvp_kkbx_stepb univs retro (pre' ++ base) x && mvp_kkbx_envb univs retro pre' base
  end.

(** The certificates of the replaced steps of [pre]. *)
Definition mvp_kkbx_step_certT univs retro (rest : global_declarations) (x : kername × global_decl) : Type :=
  match x.2 with
  | InductiveDecl md =>
    if mvp_k_replb cs x.1 md
    then mvp_kkbx_cert univs retro (mkb rest).1 x.1 (mvp_kk_ren (mkb rest).2 x.1 md)
    else unit
  | ConstantDecl _ => unit
  end.

Fixpoint mvp_kkbx_certs univs retro (pre base : global_declarations) : Type :=
  match pre with
  | [] => unit
  | x :: pre' => mvp_kkbx_step_certT univs retro (pre' ++ base) x × mvp_kkbx_certs univs retro pre' base
  end.

Definition mvp_kkbx_fixP (rest : global_declarations) (x : kername × global_decl) : Prop :=
  match x.2 with InductiveDecl md => mvp_k_nestsb (map fst (mkb rest).2) x.1 md = false | _ => True end.


Lemma mvp_kkbx_model_const univs retro d' kn cb (g : genv) :
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs ((kn, ConstantDecl cb) :: d') retro) ->
  (cb.(cst_quot) = None -> cb.(cst_body) <> None) ->
  realized_env_model (mk_global_env univs d' retro) g ->
  realized_env_model (mk_global_env univs ((kn, ConstantDecl cb) :: d') retro)
    (mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)).
Proof.
  intros [hu hdecls] haf0 IH.
  have er := rm_prim_free _ _ IH. cbn in er. subst retro.
  cbn in hdecls. inversion hdecls as [|? ? ? hrest hd]; subst.
  have wfr : wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs d' Retroknowledge.empty)
    by (split; [exact hu|exact hrest]).
  pose proof (kn_fresh _ _ _ _ _ _ hd) as hfresh. pose proof (on_udecl_udecl _ _ _ _ _ _ hd) as hud.
  pose proof (on_global_decl_d _ _ _ _ _ _ hd) as hon. cbn in hud, hon.
  apply (G.realized_cons_const univs Retroknowledge.empty kn cb d' _ _ wfr eq_refl hfresh IH).
  unfold on_constant_decl in hon. destruct hon as [hon [hquot]]. destruct hon as [hbody' [s [hty _]]].
  cbn in hbody', hty.
  destruct (realized_sound_in _ _ (cst_universes cb) _ IH wfr eq_refl) as [snd _].
  destruct (snd [] _ _ hty) as [hwty [_ hhd]].
  have noq : cst_quot cb = None.
  { destruct (cst_quot cb) as [k|] eqn:hk; [|reflexivity].
    destruct (quot_decl_info _ _ _ _ hquot hk) as [_ [hs _]]. cbn in hs. discriminate. }
  destruct (cst_body cb) as [b|] eqn:hb; cbn in hbody'; [|elim (haf0 noq); reflexivity].
  destruct (snd [] _ _ hbody') as [hwb [hsem]].
  split; [exact hud|]. split; [exact hwty|]. split; [intros b' e; rw hb in e; injection e as <-; exact hwb|].
  split; [intros k hk; rw noq in hk; discriminate|].
  split; [constructor; intros hk; rw noq in hk; discriminate|].
  constructor. intros v hv. unfold const_val. rw hb. exact (hsem v (fun _ => ∅) hv ttS).
Qed.

(** *** One step below the top *)
Lemma mvp_kkbx_env_step univs retro rest x {hup : mvp_up_sound univs.2} {hpxs : mvp_px_sound hxf} :
  mvp_kkbx_fixP rest x ->
  mvp_kkbx_stepb univs retro rest x ->
  mvp_kkbx_step_certT univs retro rest x ->
  mvp_kk_axP x ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs (x :: rest) retro) ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs (mkb rest).1 retro) ->
  extends (mk_global_env univs rest retro) (mk_global_env univs (mkb rest).1 retro) ->
  forall g : genv, realized_env_model (mk_global_env univs (mkb rest).1 retro) g ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs (mkb (x :: rest)).1 retro) ×
  extends (mk_global_env univs (x :: rest) retro) (mk_global_env univs (mkb (x :: rest)).1 retro) ×
  ∑ g' : genv, realized_env_model (mk_global_env univs (mkb (x :: rest)).1 retro) g'.
Proof.
  destruct x as [kn [cb|md]]; intros hfix hst hcert hax wfs wf0 ext g IH;
    move: hst; rw /mvp_kkbx_stepb; cbn [fst snd]; move=> /andP [/mvp_kk_freshb_spec fkn hst].
  - have [w e] := mvp_kk_wf_weaken_ext univs retro rest (mkb rest).1 kn _ wfs wf0 ext fkn.
    split; [exact w|]. split; [exact e|].
    eexists. exact (mvp_kkbx_model_const univs retro _ kn cb g w hax IH).
  - have md'e : mvp_kk_ren (mkb rest).2 kn md = md
      by rw /mvp_kk_ren (hfix : mvp_k_nestsb (map fst (mkb rest).2) kn md = false).
    have [wk ek] := mvp_kk_wf_weaken_ext univs retro rest (mkb rest).1 kn _ wfs wf0 ext fkn.
    move: hst hcert. rw /mvp_kkbx_step_certT. cbn [fst snd mvp_mutualize_kkbx].
    case hr: (mvp_k_replb cs kn md).
    + rw (mvp_kkbx_fstep_repl (orc := orc) sb ftf ft2f cs _ _ kn md hr) md'e. cbn [fst].
      set d' := (mkb rest).1. set tg := mvp_target_name d' kn. set mt := blk d' kn md.
      intros hok c.
      have [wft [g' [Rg' _]]] := mvp_kkbx_born_core (pcd := pcuic_positivity_criterion) (pstd := mvp_kkbxd_pst) (hnposd := mvp_np_pos_pcuic) (hpxs := hpxs) (hup := hup)
        univs retro d' kn md g wf0 wk IH hok c.
      have ne : tg <> kn := mvp_target_name_neq d' kn.
      have fkn2 : fresh_global kn ((tg, InductiveDecl mt) :: d') by constructor; [exact ne|exact fkn].
      have ext2 := mvp_kk_ext_cons_fresh univs retro rest d' (tg, InductiveDecl mt) ext.
      have [w2 e2] := mvp_kk_wf_weaken_ext univs retro rest ((tg, InductiveDecl mt) :: d') kn _ wfs wft ext2 fkn2.
      split; [exact w2|]. split; [exact e2|]. exists g'. exact Rg'.
    + rw (mvp_kkbx_fstep_kept (orc := orc) sb ftf ft2f cs _ _ kn md hr) md'e. cbn [fst].
      move=> /andP [/andP [/andP [hs2 clo] htbl] hck] _.
      split; [exact wk|]. split; [exact ek|].
      have wk' := wk. destruct wk' as [hu hd]. cbn in hd. depelim hd. destruct o as [_ ud hud onI].
      eexists.
      exact (nested_tau_cons_checked_gen_c (pc := pcuic_positivity_criterion) (pst := mvp_kkbxd_pst) (hup := hup) (hpxs := hpxs)
        univs retro (mkb rest).1 kn md g hs2 wf0 (fun _ _ _ h => h) fkn IH hud onI clo htbl hck).
Qed.

(** *** The fold below the top *)
Lemma mvp_kkbx_env_plain univs retro base (g0 : genv) {hup : mvp_up_sound univs.2} {hpxs : mvp_px_sound hxf}
  (R : list kername) :
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs (mkb base).1 retro) ->
  extends (mk_global_env univs base retro) (mk_global_env univs (mkb base).1 retro) ->
  realized_env_model (mk_global_env univs (mkb base).1 retro) g0 ->
  forall pre,
  incl (mvp_k_repl cs (pre ++ base)) R -> forallb (mvp_kk_plainb R) pre ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs (pre ++ base) retro) ->
  axiom_free (mk_global_env univs (pre ++ base) retro) ->
  mvp_kkbx_envb univs retro pre base ->
  mvp_kkbx_certs univs retro pre base ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs (mkb (pre ++ base)).1 retro) ×
  extends (mk_global_env univs (pre ++ base) retro) (mk_global_env univs (mkb (pre ++ base)).1 retro) ×
  ∑ g : genv, realized_env_model (mk_global_env univs (mkb (pre ++ base)).1 retro) g.
Proof.
  intros wfb extb Rb. induction pre as [|x pre IHp]; cbn [app]; intros inc hpl wfs haf hb hc.
  - split; [exact wfb|]. split; [exact extb|]. exists g0; exact Rb.
  - move: hpl hb hc; cbn [forallb mvp_kkbx_envb mvp_kkbx_certs]; move=> /andP [hpx hpl] /andP [hst hb] [cx hc].
    have inc' : incl (mvp_k_repl cs (pre ++ base)) R
      := fun k hk => inc k (mvp_k_repl_app cs [x] (pre ++ base) k hk).
    have [haf' hax] := mvp_kk_axf_tail univs retro x (pre ++ base) haf.
    have hfix : mvp_kkbx_fixP (pre ++ base) x.
    { destruct x as [kn [cb|md]]; [exact I|]. cbn [mvp_kkbx_fixP fst snd]. move: hpx. rw /mvp_kk_plainb /=. case hn: mvp_k_nestsb => //= _.
      refine (mvp_kk_nestsb_mono _ _ kn md _ hn). intros k. rw mvp_kkbx_dom. exact (inc' k). }
    have [w [e [g Rg]]] := IHp inc' hpl (mvp_kk_wf_tail univs retro x _ wfs) haf' hb hc.
    exact (mvp_kkbx_env_step univs retro (pre ++ base) x hfix hst cx hax wfs w e g Rg).
Qed.

(** *** The whole fold: the born top

    As in [mvp_kkb_env_model_fold]: below the newest declaration no block
    nests through a replaced name; the replaced blocks are compiled the born
    way through the A'/ix step ([mvp_kkbx_born_core]); the newest block is
    kept, renamed, re-checked ([mvp_k_keptb_stdp], positivity only at
    [mvp_true_pc]) and compiled the born way at the fresh name.  The only
    non-decidable per-step premises are the L6 fields [kbx_tau] of the
    certificates. *)
Theorem mvp_kkbx_env_model_fold univs retro base (g0 : genv) kn md pre
  {hup : mvp_up_sound univs.2} {hpxs : mvp_px_sound hxf} :
  let decls := (kn, InductiveDecl md) :: pre ++ base in
  let r := mkb (pre ++ base) in
  let d' := r.1 in
  let md' := mvp_kk_ren r.2 kn md in
  let tg := mvp_target_name d' kn in
  let mt := blk d' kn md' in
  let top := (kn, InductiveDecl md') :: (tg, InductiveDecl mt) :: d' in
  mvp_kk_lastb cs decls ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs (mkb base).1 retro) ->
  extends (mk_global_env univs base retro) (mk_global_env univs (mkb base).1 retro) ->
  realized_env_model (mk_global_env univs (mkb base).1 retro) g0 ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs decls retro) ->
  axiom_free (mk_global_env univs decls retro) ->
  mvp_kkbx_envb univs retro pre base ->
  mvp_kkbx_certs univs retro pre base ->
  mvp_kk_freshb kn d' ->
  mvp_k_keptb_stdp (mk_global_env univs d' retro) kn md' ->
  bokb univs retro d' kn md' ->
  mvp_kkbx_cert univs retro d' kn md' ->
  wf (positivity_criterion := mvp_true_pc) (mk_global_env univs top retro) ×
  ∑ g : genv, realized_env_model (mk_global_env univs top retro) g.
Proof.
  intros decls r d' md' tg mt top hl wfb extb Rb wfs haf hb hc hfr hk hok c.
  move: hl; rw /decls /mvp_kk_lastb; cbn [tl]; rw forallb_app => /andP [hpl _].
  have inc : incl (mvp_k_repl cs (pre ++ base)) (mvp_k_repl cs ((kn, InductiveDecl md) :: pre ++ base))
    := fun k hk' => mvp_k_repl_app cs [(kn, InductiveDecl md)] (pre ++ base) k hk'.
  have [haf' hax] := mvp_kk_axf_tail univs retro (kn, InductiveDecl md) (pre ++ base) haf.
  have [w [e [g Rg]]] := mvp_kkbx_env_plain univs retro base g0 _ wfb extb Rb pre inc hpl
    (mvp_kk_wf_tail univs retro _ _ wfs) haf' hb hc.
  have fkn := mvp_kk_freshb_spec _ _ hfr.
  have wfs' : wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs ((kn, InductiveDecl md) :: pre ++ base) retro) := wfs.
  destruct wfs' as [hu hd]. depelim hd. destruct o as [_ ud hud on].
  have wT : wf (positivity_criterion := mvp_true_pc) (mk_global_env univs ((kn, InductiveDecl md') :: d') retro)
    := mvp_kk_wf_kept_chk_g (hup := hup) univs retro (pre ++ base) d' r.2 kn md w fkn hud on hk.
  have [wft [g' [Rg' _]]] := mvp_kkbx_born_core (pcd := mvp_true_pc) (pstd := mvp_kkbxd_true_pst) (hnposd := mvp_kkbxd_true_npos) (hpxs := hpxs) (hup := hup)
    univs retro d' kn md' g w wT Rg hok c.
  have ne : kn <> tg by (intros e'; exact (mvp_target_name_neq d' kn (eq_sym e'))).
  split.
  - exact (mvp_kkb_top_wf (pc := mvp_true_pc) (pst := mvp_kkbxd_true_pst) univs retro d' kn _ tg _ ne wT
      (wf_production_transfer mvp_true_pc_accepts _ wft)).
  - exists g'. exact Rg'.
Qed.

End KKBXFold.
End ModelNestedKKBornFoldIx.
