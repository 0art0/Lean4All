(* Distributed under the terms of the MIT license. *)
(** * Run 123 (born arm of link L7): the fold with the born compile at the
    replaced steps

    [mvp_mutualize_kkb] is [mvp_mutualize_kk] (NestedMvpMutualizeKK.v) with
    one change: at a replaced step the block put at the fresh name is the
    one the born compiler emits ([mvp_bshare_bixk_n3]) for the
    pre-environment block [md2 = mvp_born_pre_env d' kn md'] of the
    (renamed) source block [md'], under the tables of that step
    ([ftf], [ft2f]: on the real environment the tables
    [mvp_ngen_copy_ft_wln_ks_k], [mvp_ngen_copy_ft2nfr4_ks_k] of the
    acceptance test).  The kept steps and the constants are those of the
    plain fold.

    - [mvp_kkb_block], [mvp_kkb_fstep], [mvp_mutualize_kkb],
      [mvp_kkb_dom]: the fold;
    - [mvp_kkb_born_okb]: the decidable checks of a born step (the
      pre-environment pass succeeds, the parameters of [md2] are
      assumptions, [mvp_born_origs_itargetb], the final acceptance
      [mvp_born_okb_final] on the emitted block);
    - [mvp_kkb_stepb], [mvp_kkb_envb]: the decidable check of the fold
      (freshness; kept blocks: the checks of [mvp_kk_stepb]; replaced
      blocks: [mvp_kkb_born_okb]);
    - [mvp_kkb_cert]: the per-step certificate of a born step.  Its two
      proof fields are the links that are NOT proved:
        [kbc_bodies]  the body check of the emitted block (link L2/L3,
                      [mvp_born_final_bodies]);
        [kbc_tau]     the model of the source block over its born target
                      (link L6, copy = container, composed with the
                      pre-environment pass): from a model of the rest and
                      the plain mutual model of the emitted block, a model
                      of [kn :: tg :: rest];
    - [mvp_kkb_born_core]: the born step (NestedMvpBornFinalStep.v, at
      [md2] and the trivial criterion through [mvp_born_pre_oi_g]) followed
      by [kbc_tau];
    - [mvp_kkb_env_step], [mvp_kkb_env_plain]: the fold below the top, by
      induction, with the invariant of the plain fold (well-formedness at
      the pcuic criterion, [extends], a realized model);
    - [mvp_kkb_env_model_fold]: the top (kept, renamed by the aliases,
      re-checked by [mvp_k_keptb_stdp], then compiled the born way).

    The certificates are arguments of the theorems, of the named type
    [mvp_kkb_certs] / [mvp_kkb_cert]: nothing here is an axiom and the
    theorems say nothing when no certificate is given.  Nothing is wired
    into the gate; the plain fold is unchanged.

    Two oracles (as in NestedMvpBornFinalStep.v): the fold and its born
    blocks are built under [orc0] (data; the instance [orc] of Section
    KKBFoldDef), every check of [mvp_kkb_stepb] / [mvp_kkb_born_okb] runs
    under the ambient [orc], the only one assumed sound ([mvp_up_sound]). *)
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
  ModelNestedKKBornFinal.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpMutualizeKLast.NestedMvpMutualizeKWf MetaRocq.SetModel.Nested.Pipeline.ModelNestedKKBorn.ModelNestedBornStep.
Set Default Goal Selector "!".

(** ** The fold *)

Section KKBFoldDef.
Context {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab}.
Context (sb : bool)
  (ftf : global_declarations -> kername -> kername -> mutual_inductive_body -> mvp_ftab)
  (ft2f : global_declarations -> kername -> kername -> mutual_inductive_body -> mvp_ftab2)
  (cs : list kername).

(** The born data of the pre-environment block [md2] over [d'], under the
    tables of the step. *)
Definition mvp_kkb_bshare (d' : global_declarations) (kn : kername) (md2 : mutual_inductive_body) : mvp_bshared :=
  let tg := mvp_target_name d' kn in
  mvp_bshare_bixk_n3 (ft := ftf d' kn tg md2) (ft2 := ft2f d' kn tg md2) sb d' kn tg md2.

(** The block of a replaced step.  When the pre-environment pass fails the
    plain compile is kept (the check of the fold refuses that step). *)
Definition mvp_kkb_block (d' : global_declarations) (kn : kername) (md' : mutual_inductive_body)
  : mutual_inductive_body :=
  match mvp_born_pre_env d' kn md' with
  | Some md2 => (mvp_kkb_bshare d' kn md2).(bsh_mt)
  | None => mvp_compile d' kn (mvp_target_name d' kn) md'
  end.

Definition mvp_kkb_fstep (d' : global_declarations) (ρ : list (kername × kername))
  (kn : kername) (md : mutual_inductive_body) : global_declarations × list (kername × kername) :=
  let md' := mvp_kk_ren ρ kn md in
  if mvp_k_replb cs kn md then
    let tg := mvp_target_name d' kn in
    ((kn, InductiveDecl md') :: (tg, InductiveDecl (mvp_kkb_block d' kn md')) :: d', (kn, tg) :: ρ)
  else ((kn, InductiveDecl md') :: d', ρ).

Fixpoint mvp_mutualize_kkb (decls : global_declarations)
  : global_declarations × list (kername × kername) :=
  match decls with
  | [] => ([], [])
  | (kn, ConstantDecl cb) :: rest =>
    let r := mvp_mutualize_kkb rest in ((kn, ConstantDecl cb) :: r.1, r.2)
  | (kn, InductiveDecl md) :: rest =>
    let r := mvp_mutualize_kkb rest in mvp_kkb_fstep r.1 r.2 kn md
  end.

Lemma mvp_kkb_fstep_repl d' ρ kn md :
  mvp_k_replb cs kn md ->
  mvp_kkb_fstep d' ρ kn md =
  ((kn, InductiveDecl (mvp_kk_ren ρ kn md)) ::
   (mvp_target_name d' kn, InductiveDecl (mvp_kkb_block d' kn (mvp_kk_ren ρ kn md))) :: d',
   (kn, mvp_target_name d' kn) :: ρ).
Proof. intros h. by rw /mvp_kkb_fstep h. Qed.

Lemma mvp_kkb_fstep_kept d' ρ kn md :
  mvp_k_replb cs kn md = false ->
  mvp_kkb_fstep d' ρ kn md = ((kn, InductiveDecl (mvp_kk_ren ρ kn md)) :: d', ρ).
Proof. intros h. by rw /mvp_kkb_fstep h. Qed.

(** The alias domain is the list of replaced names, as for the plain fold. *)
Lemma mvp_kkb_dom decls : map fst (mvp_mutualize_kkb decls).2 = mvp_k_repl cs decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn; [reflexivity|exact IH|].
  rw /mvp_kkb_fstep. case: mvp_k_replb => /=; by rw IH.
Qed.

End KKBFoldDef.

(** ** The decidable checks of a born step *)

Section KKBBornOk.
(* [orc0] first: instance resolution must pick [orc] for the checks. *)
Context (orc0 : mvp_orc).
Context {orc : mvp_orc} {hxf : mvp_hxf} {cf : checker_flags}.
Context (sb : bool)
  (ftf : global_declarations -> kername -> kername -> mutual_inductive_body -> mvp_ftab)
  (ft2f : global_declarations -> kername -> kername -> mutual_inductive_body -> mvp_ftab2)
  (Lff : global_declarations -> kername -> mutual_inductive_body -> mutual_inductive_body -> mvp_btab -> LevelSet.t).

Definition mvp_kkb_born_okb (d' : global_declarations) (kn : kername) (md' : mutual_inductive_body) : bool :=
  match mvp_born_pre_env d' kn md' with
  | Some md2 =>
    let tg := mvp_target_name d' kn in
    forallb is_assumption md2.(ind_params) &&
    mvp_born_origs_itargetb d' kn tg md2 &&
    mvp_born_okb_final (ft := ftf d' kn tg md2) (ft2 := ft2f d' kn tg md2) sb d' kn tg md2
      (Lff d' kn md' md2) (mvp_kkb_bshare (orc := orc0) sb ftf ft2f d' kn md2)
  | None => false
  end.

End KKBBornOk.

(** The re-check of a renamed kept block, over any well-formed [d']
    ([mvp_kk_wf_kept_chk], whose proof does not use the fold). *)
Section KeptChkG.
Context {orc : mvp_orc} {cf : checker_flags}.
#[local] Instance mvp_kkb_pst : PositivityStable := PCUICWeakeningEnvTyp.comparison_positivity_stable.

Lemma mvp_kk_wf_kept_chk_g univs retro (rest d' : global_declarations) (ρ : list (kername × kername)) kn md
  {hup : mvp_up_sound univs.2} :
  let md' := mvp_kk_ren ρ kn md in
  let Σ0 := mk_global_env univs d' retro in
  wf (positivity_criterion := pcuic_positivity_criterion) Σ0 ->
  fresh_global kn d' -> on_udecl univs md.(ind_universes) ->
  on_inductive (pc := pcuic_positivity_criterion) (lift_typing typing)
    (mk_global_env univs rest retro, md.(ind_universes)) kn md ->
  mvp_k_keptb_stdp Σ0 kn md' ->
  wf (positivity_criterion := mvp_true_pc) (mk_global_env univs ((kn, InductiveDecl md') :: d') retro).
Proof.
  intros md' Σ0 wfr f hud onS hk.
  have [ρ' e] : ∑ ρ', md' = mvp_rename_mib (mvp_rho ρ') md.
  { rw /md' /mvp_kk_ren. case: mvp_k_nestsb; [by exists ρ|exists []; by rw mvp_rename_mib_nil]. }
  clearbody md'. subst md'.
  have hupΣ : mvp_up_sound (global_constraints Σ0) := hup.
  have hlka := mvp_ext_lookup_spec (Σ0, (mvp_rename_mib (mvp_rho ρ') md).(ind_universes)) kn (mvp_rename_mib (mvp_rho ρ') md).
  have wfa := @mvp_k_wfa _ _ structural_guard_checker_correct _ Σ0 kn (mvp_rename_mib (mvp_rho ρ') md) wfr _ _ (fun _ => eq_refl) hupΣ _ _
    (mvp_k_cvp_sound (pst := mvp_kkb_pst) (gcc := structural_guard_checker_correct) (Σ0, (mvp_rename_mib (mvp_rho ρ') md).(ind_universes)) wfr _ (fun _ => eq_refl) (hup := hupΣ) _) _ (fun _ h => h) hk f hud.
  have hs : forall i b, nth_error (mvp_rename_mib (mvp_rho ρ') md).(ind_bodies) i = Some b -> mvp_k_sorts_ok Σ0 (mvp_rename_mib (mvp_rho ρ') md) b
    := fun i b hi => mvp_k_sorts_ok_of_source (mk_global_env univs rest retro, md.(ind_universes)) (Σ0, (mvp_rename_mib (mvp_rho ρ') md).(ind_universes)) kn md _ eq_refl onS i b hi
         (mvp_k_keptb_nsp (cf := cf) _ _ _ _ _ _ _ _ _ hk hi).
  have onI := @mvp_k_on_inductive _ _ structural_guard_checker_correct _ Σ0 kn (mvp_rename_mib (mvp_rho ρ') md) wfr _ _ (fun _ => eq_refl) hlka hupΣ _ _
    (mvp_k_cvp_sound (pst := mvp_kkb_pst) (gcc := structural_guard_checker_correct) (Σ0, (mvp_rename_mib (mvp_rho ρ') md).(ind_universes)) wfr _ (fun _ => eq_refl) (hup := hupΣ) _) _ (fun _ h => h) (fun _ h => h) wfa
    (mvp_k_cvp_sound (pst := mvp_kkb_pst) (gcc := structural_guard_checker_correct) (arities_env (Σ0, (mvp_rename_mib (mvp_rho ρ') md).(ind_universes)) kn (mvp_rename_mib (mvp_rho ρ') md)) wfa _ hlka (hup := hupΣ) _) hk hs.
  have [hu hd] : wf (positivity_criterion := mvp_true_pc) Σ0
    := wf_production_transfer mvp_true_pc_accepts _ wfr.
  split; [exact hu|]. constructor; [exact hd|]. constructor; [exact f|exact hud|exact onI].
Qed.
End KeptChkG.

Module ModelNestedKKBornFold (Import Z : IZFU) (Import C : ChoiceOp Z).
Module Import BF := ModelNestedKKBornFinal.ModelNestedKKBornFinal Z C.
Import BF.KE BF.KE.KM BF.KE.KM.E BF.KE.KM.E.TauGenv BF.KE.KM.E.L.

Section KKBFold.
(* [orc0] first: instance resolution must pick [orc] for the checks. *)
Context (orc0 : mvp_orc).
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf} {cf : checker_flags}.
Context (sb : bool)
  (ftf : global_declarations -> kername -> kername -> mutual_inductive_body -> mvp_ftab)
  (ft2f : global_declarations -> kername -> kername -> mutual_inductive_body -> mvp_ftab2)
  (Lff : global_declarations -> kername -> mutual_inductive_body -> mutual_inductive_body -> mvp_btab -> LevelSet.t)
  (cs : list kername).
Local Abbreviation mkb := (mvp_mutualize_kkb (orc := orc0) sb ftf ft2f cs).
Local Abbreviation blk := (mvp_kkb_block (orc := orc0) sb ftf ft2f).
Local Abbreviation bokb := (mvp_kkb_born_okb orc0 sb ftf ft2f Lff).

#[local] Instance mvp_kkbd_pst : PositivityStable := PCUICWeakeningEnvTyp.comparison_positivity_stable.
#[local] Instance mvp_kkbd_true_pst : @PositivityStable mvp_true_pc.
Proof. constructor; intros; exact tt. Qed.

(** *** The per-step certificate of a born step

    [d'] is the image of the declarations below, [md'] the (renamed) source
    block.  The two proof fields are the open links. *)
Record mvp_kkb_cert (univs : ContextSet.t) (retro : Retroknowledge.t) (d' : global_declarations)
  (kn : kername) (md' : mutual_inductive_body) : Type := {
  kbc_md2 : mutual_inductive_body;
  kbc_pre : mvp_born_pre_env d' kn md' = Some kbc_md2;
  (** link L2/L3: the body check of the emitted block *)
  kbc_bodies :
    let tg := mvp_target_name d' kn in
    mvp_born_final_bodies (ft := ftf d' kn tg kbc_md2) (ft2 := ft2f d' kn tg kbc_md2) orc0 sb
      (mk_global_env univs d' retro) kn tg kbc_md2;
  (** link L6 (with the pre-environment pass): the source block over its
      born target *)
  kbc_tau : forall g : genv,
    let tg := mvp_target_name d' kn in
    let mt := blk d' kn md' in
    realized_env_model (mk_global_env univs d' retro) g ->
    realized_env_model (mk_global_env univs ((tg, InductiveDecl mt) :: d') retro) (block_step g tg mt) ->
    ∑ g' : genv, realized_env_model
      (mk_global_env univs ((kn, InductiveDecl md') :: (tg, InductiveDecl mt) :: d') retro) g' }.

(** The born step at the pre-environment block, then the certificate. *)
Lemma mvp_kkb_born_core {pcd : PositivityCriterion} {pstd : PositivityStable} univs retro d' kn md' (g : genv) :
  let Σ0 := mk_global_env univs d' retro in
  let tg := mvp_target_name d' kn in
  let mt := blk d' kn md' in
  wf (positivity_criterion := pcuic_positivity_criterion) Σ0 ->
  wf (positivity_criterion := pcd) (mk_global_env univs ((kn, InductiveDecl md') :: d') retro) ->
  realized_env_model Σ0 g ->
  bokb d' kn md' ->
  mvp_kkb_cert univs retro d' kn md' ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs ((tg, InductiveDecl mt) :: d') retro) ×
  ∑ g' : genv, realized_env_model
    (mk_global_env univs ((kn, InductiveDecl md') :: (tg, InductiveDecl mt) :: d') retro) g'.
Proof.
  intros Σ0 tg mt w wk Rg hok [md2 hpre hbod htau].
  have onI2 := mvp_born_pre_oi_g (gcc := structural_guard_checker_correct) (pcd := pcd) (pstd := pstd)
    univs retro d' kn md' md2 wk (mvp_born_pre_env_ex _ _ _ _ hpre).
  have hu2 := mvp_born_pre_univ_g d' kn md' md2 (mvp_born_pre_env_ex _ _ _ _ hpre).
  have [fkn hud] : fresh_global kn d' × on_udecl univs md'.(ind_universes).
  { destruct wk as [hu hd]. cbn in hd. depelim hd. destruct o as [f ud hud' on]. split; [exact f|exact hud']. }
  move: hok htau. rw /mvp_kkb_born_okb /mt /mvp_kkb_block hpre. fold tg.
  move=> /andP [/andP [hpa ho] hok] htau.
  rw -hu2 in onI2, hud.
  have [wft [Rt _]] := mvp_kkb_step_final (ft := ftf d' kn tg md2) (ft2 := ft2f d' kn tg md2) orc0 sb (Lff d' kn md' md2)
    (pc := mvp_triv_pc) (pst := mvp_triv_pst) univs retro d' kn md2 g w mvp_triv_accepts Rg hud fkn onI2 hpa ho hok hbod.
  split; [exact wft|]. exact (htau g Rg Rt).
Qed.

(** *** The decidable check of the fold *)

Definition mvp_kkb_stepb (rest : global_declarations) (x : kername × global_decl) : bool :=
  let d' := (mkb rest).1 in
  let ρ := (mkb rest).2 in
  mvp_kk_freshb x.1 d' &&
  match x.2 with
  | ConstantDecl _ => true
  | InductiveDecl md =>
    let kn := x.1 in
    let md' := mvp_kk_ren ρ kn md in
    let tg := mvp_target_name d' kn in
    if mvp_k_replb cs kn md then bokb d' kn md'
    else
      mvp_s2_keys_okb d' kn tg md' &&
      mvp_closedb (declared_name (mk_global_env ContextSet.empty ((kn, InductiveDecl md') :: d') Retroknowledge.empty)) md' &&
      mvp_tbl_fok d' tg md' kn && mvp_nested_cap_okb d' kn md'
  end.

Fixpoint mvp_kkb_envb (pre base : global_declarations) : bool :=
  match pre with
  | [] => true
  | x :: pre' => mvp_kkb_stepb (pre' ++ base) x && mvp_kkb_envb pre' base
  end.

(** The certificates of the replaced steps of [pre]. *)
Definition mvp_kkb_step_certT univs retro (rest : global_declarations) (x : kername × global_decl) : Type :=
  match x.2 with
  | InductiveDecl md =>
    if mvp_k_replb cs x.1 md
    then mvp_kkb_cert univs retro (mkb rest).1 x.1 (mvp_kk_ren (mkb rest).2 x.1 md)
    else unit
  | ConstantDecl _ => unit
  end.

Fixpoint mvp_kkb_certs univs retro (pre base : global_declarations) : Type :=
  match pre with
  | [] => unit
  | x :: pre' => mvp_kkb_step_certT univs retro (pre' ++ base) x × mvp_kkb_certs univs retro pre' base
  end.

Definition mvp_kkb_fixP (rest : global_declarations) (x : kername × global_decl) : Prop :=
  match x.2 with InductiveDecl md => mvp_k_nestsb (map fst (mkb rest).2) x.1 md = false | _ => True end.

(** A constant over any well-formed image ([mvp_kk_model_const]). *)
Lemma mvp_kkb_model_const univs retro d' kn cb (g : genv) :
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
Lemma mvp_kkb_env_step univs retro rest x {hup : mvp_up_sound univs.2} {hpxs : mvp_px_sound hxf} :
  mvp_kkb_fixP rest x ->
  mvp_kkb_stepb rest x ->
  mvp_kkb_step_certT univs retro rest x ->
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
    move: hst; rw /mvp_kkb_stepb; cbn [fst snd]; move=> /andP [/mvp_kk_freshb_spec fkn hst].
  - have [w e] := mvp_kk_wf_weaken_ext univs retro rest (mkb rest).1 kn _ wfs wf0 ext fkn.
    split; [exact w|]. split; [exact e|].
    eexists. exact (mvp_kkb_model_const univs retro _ kn cb g w hax IH).
  - have md'e : mvp_kk_ren (mkb rest).2 kn md = md
      by rw /mvp_kk_ren (hfix : mvp_k_nestsb (map fst (mkb rest).2) kn md = false).
    have [wk ek] := mvp_kk_wf_weaken_ext univs retro rest (mkb rest).1 kn _ wfs wf0 ext fkn.
    move: hst hcert. rw /mvp_kkb_step_certT. cbn [fst snd mvp_mutualize_kkb].
    case hr: (mvp_k_replb cs kn md).
    + rw (mvp_kkb_fstep_repl (orc := orc0) sb ftf ft2f cs _ _ kn md hr) md'e. cbn [fst].
      set d' := (mkb rest).1. set tg := mvp_target_name d' kn. set mt := blk d' kn md.
      intros hok c.
      have [wft [g' Rg']] := mvp_kkb_born_core (pcd := pcuic_positivity_criterion) (pstd := mvp_kkbd_pst)
        univs retro d' kn md g wf0 wk IH hok c.
      have ne : tg <> kn := mvp_target_name_neq d' kn.
      have fkn2 : fresh_global kn ((tg, InductiveDecl mt) :: d') by constructor; [exact ne|exact fkn].
      have ext2 := mvp_kk_ext_cons_fresh univs retro rest d' (tg, InductiveDecl mt) ext.
      have [w2 e2] := mvp_kk_wf_weaken_ext univs retro rest ((tg, InductiveDecl mt) :: d') kn _ wfs wft ext2 fkn2.
      split; [exact w2|]. split; [exact e2|]. exists g'. exact Rg'.
    + rw (mvp_kkb_fstep_kept (orc := orc0) sb ftf ft2f cs _ _ kn md hr) md'e. cbn [fst].
      move=> /andP [/andP [/andP [hs2 clo] htbl] hck] _.
      split; [exact wk|]. split; [exact ek|].
      have wk' := wk. destruct wk' as [hu hd]. cbn in hd. depelim hd. destruct o as [_ ud hud onI].
      eexists.
      exact (nested_tau_cons_checked_gen_c (pc := pcuic_positivity_criterion) (pst := mvp_kkbd_pst) (hup := hup) (hpxs := hpxs)
        univs retro (mkb rest).1 kn md g hs2 wf0 (fun _ _ _ h => h) fkn IH hud onI clo htbl hck).
Qed.

(** *** The fold below the top *)
Lemma mvp_kkb_env_plain univs retro base (g0 : genv) {hup : mvp_up_sound univs.2} {hpxs : mvp_px_sound hxf}
  (R : list kername) :
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs (mkb base).1 retro) ->
  extends (mk_global_env univs base retro) (mk_global_env univs (mkb base).1 retro) ->
  realized_env_model (mk_global_env univs (mkb base).1 retro) g0 ->
  forall pre,
  incl (mvp_k_repl cs (pre ++ base)) R -> forallb (mvp_kk_plainb R) pre ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs (pre ++ base) retro) ->
  axiom_free (mk_global_env univs (pre ++ base) retro) ->
  mvp_kkb_envb pre base ->
  mvp_kkb_certs univs retro pre base ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs (mkb (pre ++ base)).1 retro) ×
  extends (mk_global_env univs (pre ++ base) retro) (mk_global_env univs (mkb (pre ++ base)).1 retro) ×
  ∑ g : genv, realized_env_model (mk_global_env univs (mkb (pre ++ base)).1 retro) g.
Proof.
  intros wfb extb Rb. induction pre as [|x pre IHp]; cbn [app]; intros inc hpl wfs haf hb hc.
  - split; [exact wfb|]. split; [exact extb|]. exists g0; exact Rb.
  - move: hpl hb hc; cbn [forallb mvp_kkb_envb mvp_kkb_certs]; move=> /andP [hpx hpl] /andP [hst hb] [cx hc].
    have inc' : incl (mvp_k_repl cs (pre ++ base)) R
      := fun k hk => inc k (mvp_k_repl_app cs [x] (pre ++ base) k hk).
    have [haf' hax] := mvp_kk_axf_tail univs retro x (pre ++ base) haf.
    have hfix : mvp_kkb_fixP (pre ++ base) x.
    { destruct x as [kn [cb|md]]; [exact I|]. cbn [mvp_kkb_fixP fst snd]. move: hpx. rw /mvp_kk_plainb /=. case hn: mvp_k_nestsb => //= _.
      refine (mvp_kk_nestsb_mono _ _ kn md _ hn). intros k. rw mvp_kkb_dom. exact (inc' k). }
    have [w [e [g Rg]]] := IHp inc' hpl (mvp_kk_wf_tail univs retro x _ wfs) haf' hb hc.
    exact (mvp_kkb_env_step univs retro (pre ++ base) x hfix hst cx hax wfs w e g Rg).
Qed.

(** *** The whole fold: the born top

    Below the newest declaration no block nests through a replaced name
    ([mvp_kk_lastb]) and the replaced blocks are compiled the born way.
    The newest block is kept by the fold, renamed by the aliases,
    re-checked ([mvp_k_keptb_stdp]) and compiled the born way at the fresh
    name. *)
Theorem mvp_kkb_env_model_fold univs retro base (g0 : genv) kn md pre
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
  mvp_kkb_envb pre base ->
  mvp_kkb_certs univs retro pre base ->
  mvp_kk_freshb kn d' ->
  mvp_k_keptb_stdp (mk_global_env univs d' retro) kn md' ->
  bokb d' kn md' ->
  mvp_kkb_cert univs retro d' kn md' ->
  wf (positivity_criterion := mvp_true_pc) (mk_global_env univs top retro) ×
  ∑ g : genv, realized_env_model (mk_global_env univs top retro) g.
Proof.
  intros decls r d' md' tg mt top hl wfb extb Rb wfs haf hb hc hfr hk hok c.
  move: hl; rw /decls /mvp_kk_lastb; cbn [tl]; rw forallb_app => /andP [hpl _].
  have inc : incl (mvp_k_repl cs (pre ++ base)) (mvp_k_repl cs ((kn, InductiveDecl md) :: pre ++ base))
    := fun k hk' => mvp_k_repl_app cs [(kn, InductiveDecl md)] (pre ++ base) k hk'.
  have [haf' hax] := mvp_kk_axf_tail univs retro (kn, InductiveDecl md) (pre ++ base) haf.
  have [w [e [g Rg]]] := mvp_kkb_env_plain univs retro base g0 _ wfb extb Rb pre inc hpl
    (mvp_kk_wf_tail univs retro _ _ wfs) haf' hb hc.
  have fkn := mvp_kk_freshb_spec _ _ hfr.
  have wfs' : wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs ((kn, InductiveDecl md) :: pre ++ base) retro) := wfs.
  destruct wfs' as [hu hd]. depelim hd. destruct o as [_ ud hud on].
  have wT : wf (positivity_criterion := mvp_true_pc) (mk_global_env univs ((kn, InductiveDecl md') :: d') retro)
    := mvp_kk_wf_kept_chk_g (hup := hup) univs retro (pre ++ base) d' r.2 kn md w fkn hud on hk.
  have [wft [g' Rg']] := mvp_kkb_born_core (pcd := mvp_true_pc) (pstd := mvp_kkbd_true_pst)
    univs retro d' kn md' g w wT Rg hok c.
  have ne : kn <> tg by (intros e'; exact (mvp_target_name_neq d' kn (eq_sym e'))).
  split.
  - exact (mvp_kkb_top_wf (pc := mvp_true_pc) (pst := mvp_kkbd_true_pst) univs retro d' kn _ tg _ ne wT
      (wf_production_transfer mvp_true_pc_accepts _ wft)).
  - exists g'. exact Rg'.
Qed.

End KKBFold.

End ModelNestedKKBornFold.
