From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.SetModel Require Import SetTheory SetLogic.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import FreshNameInvariance.
From MetaRocq.PCUIC Require PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import NestedFixedPoint ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive ModelTelescope ModelRealizedEnvironment.
From MetaRocq.SetModel Require Import NestedMutualDeclarations ModelNestedGenv SupportedNestedSpec NestedMutualSyntax.
From MetaRocq.SetModel Require Import NestedMvpInfer NestedMvpIContainer NestedMvpCompile NestedMvpTarget NestedMvpNonUniform.
From MetaRocq.SetModel Require Import NestedMvpNpCapSyn NestedMvpNpCapSynIx NestedMvpShare NestedMvpShareIx NestedMvpBorn.
From MetaRocq.SetModel Require Import NestedMvpCompileIx NestedMvpIContainerIx NestedMvpOrigIxChecks NestedMvpShareIx NestedMvpBornNoInner.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx.NestedMvpBornTwinsIx.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelGenericBlockRealization ModelNestedTauNewIndG ModelNestedNewInd ModelNestedIndexedRealization.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedTauNewIndG.ModelNestedFieldOkG.
From MetaRocq.SetModel Require Import ModelNestedTau ModelNestedTauCopy ModelNestedTauGenv ModelNestedTauCorr NestedMvpXOracle ModelNestedTauNp.
From MetaRocq.SetModel Require Import ModelNestedBornBlock.
From MetaRocq.SetModel Require Import ModelNestedBornNp ModelNestedBornKbxNp ModelNestedBornKbxTau ModelNestedKKBornFoldIx NestedMvpBornBeta2 ModelNestedBornBlock NestedMvpBornChecks NestedMvpBornIxK NestedMvpNormGen.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKbxNp.ModelNestedBornKbx MetaRocq.SetModel.Nested.Pipeline.ModelNestedKKBornFoldIx.NestedMvpNormGenUpA MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornBlock.NestedMvpBornInstIx.
From MetaRocq.SetModel Require Import ModelNestedEnvCons NestedMvpNorm NestedMvpNormPass ModelNestedNormBlock NestedMvpNormPassOn NestedMvpZeta NestedMvpZetaTyping ModelNestedZetaBlock ModelNestedEnv.
From MetaRocq.SetModel Require Import ModelNestedBornOrc ModelNestedBornKargs ModelNestedBetaInst.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKargs.ModelNestedBornCaps.
From MetaRocq.SetModel Require Import NestedMvpArgSOpenZ14 NestedMvpArgSOpenD15.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
From MetaRocq.PCUIC Require PCUICWeakeningEnvTyp.

From MetaRocq.SetModel Require Import ModelRecursive.

(** * Run 144 (R144-kargs section 6, step 2): the tau family as a block family.

    [born_xtau] reads the target family [tg] of the born step genv through its
    tau image, as a [vfam] (the shape [arities_rec_sound] interprets an
    arities block with).  It is instance invariant, and its fibres under the
    block bound are the tau images themselves once these are below the bound. *)

Module ModelNestedBornAr (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornKargs.ModelNestedBornKargs Z C.
Import FX.BX.BF.KE.KM.E.
Import TauGenv.

Definition born_xtau (g0 : genv) (tg : kername) (mt : mutual_inductive_body) (caps : nat -> nat) : vfam :=
  fun w j args x => x ∈ tau_ind (block_step g0 tg mt) tg mt caps j [] w args.

Lemma inst_agree_nil w w' : vagree w w' -> inst_agree [] [] w w'.
Proof. intros [hm _]. split; [exact hm|intros [|i]; reflexivity]. Qed.

Lemma born_xtau_inv g0 tg mt caps : genv_ok g0 -> tau_nopib tg mt xpredT = true ->
  vfam_inv (born_xtau g0 tg mt caps).
Proof.
  intros hg nopi w w' va j args x hx. unfold born_xtau in *.
  exact (transpS (fun A => x ∈ A) (tau_ind_agree g0 tg mt caps hg nopi j [] [] w w' args (inst_agree_nil w w' va)) hx).
Qed.

Lemma born_xtau_fib g0 tg mt caps w j args :
  (forall x, x ∈ tau_ind (block_step g0 tg mt) tg mt caps j [] w args -> x ∈ bbnd mt w j) ->
  fib (bbnd mt w) (born_xtau g0 tg mt caps w) j args ≡ tau_ind (block_step g0 tg mt) tg mt caps j [] w args.
Proof.
  intros hb. apply ZFext; intros x hx.
  - exact (sndS (fstS (ZFincomp _ _ _) hx)).
  - apply (sndS (ZFincomp _ _ _)). split; [exact (hb x hx)|exact hx].
Qed.

Lemma inst_agree_siv_nil v : inst_agree [] [] (subst_instance_valuation [] v) v.
Proof. split; [intros s; reflexivity|intros [|i]; reflexivity]. Qed.

(** Size side condition of [arities_rec_sound] for the tau family, at the
    monomorphic instance (only fitting parameters are asked for). *)
Lemma born_xtau_small {cf : checker_flags} Σt g0 tg mt caps
  (modeled : realized_env_model Σt (block_step g0 tg mt)) (hg : genv_ok g0)
  (shape : iblock_shape mt xpredT) (declared : declared_minductive Σt tg mt)
  φ (instance : consistent_instance_ext (Σt,φ) mt.(ind_universes) [])
  v (valid : satisfies v (global_ext_constraints (Σt,φ)))
  (nopi : tau_nopib tg mt xpredT = true) {Σ0 : global_env} (wellformed : wf Σ0) (heq0 : Σ0.(universes) = Σt.(universes))
  j body args :
  nth_error mt.(ind_bodies) j = Some body ->
  pars_fit (block_step g0 tg mt) mt (subst_instance_valuation [] v) args ->
  fib (bbnd mt (subst_instance_valuation [] v)) (born_xtau g0 tg mt caps (subst_instance_valuation [] v)) j args
    ∈ 𝕍 (lvl (subst_instance_valuation [] v) body.(ind_sort)).
Proof.
  intros eb fit.
  pose proof (hl := pars_fit_len _ _ _ _ fit).
  pose proof (fit' := pars_fit_firstn _ _ _ _ fit).
  assert (len : #|firstn mt.(ind_npars) args| = mt.(ind_npars)) by (rw length_firstn; lia).
  pose proof (sm := TauSource.tau_img_small Σt (block_step g0 tg mt) modeled tg mt xpredT shape declared φ []
     instance v valid caps nopi wellformed heq0 (firstn mt.(ind_npars) args) (skipn mt.(ind_npars) args) j body
     len eq_refl eb fit').
  assert (e : tau_ind (block_step g0 tg mt) tg mt caps j [] (subst_instance_valuation [] v) args
     ≡ Tau.tau_img (block_step g0 tg mt) tg mt xpredT caps [] v (firstn mt.(ind_npars) args) j (skipn mt.(ind_npars) args)).
  { exact (tau_ind_agree g0 tg mt caps hg nopi j [] [] _ v args (inst_agree_siv_nil v)). }
  apply (ZFuniv_trans _ _ (𝒫 (tau_ind (block_step g0 tg mt) tg mt caps j [] (subst_instance_valuation [] v) args))).
  - apply (sndS (ZFinpower _ _)). intros x hx. exact (sndS (fstS (ZFincomp _ _ _) hx)).
  - apply ZFuniv_power. exact (transpS (fun S => S ∈ 𝕍 _) (sym e) sm).
Qed.

(** Away from [tg] the arities stage genv and the born step genv agree. *)
Lemma born_gAr_step_agree g0 tg mt X :
  genv_agree (fun c => negb (c == tg)) (gV (block_base g0 tg (arities_decl mt)) tg mt X) (block_step g0 tg mt).
Proof.
  unfold gV, block_base, block_step, ind_of, ctor_of, branch_of; cbn.
  split; [intros; reflexivity|]. split; [|split].
  - intros ind u v args hP. cbn [g_ind g_ctor g_branch]. destruct (ind.(inductive_mind) == tg); [discriminate hP|reflexivity].
  - intros ind k u v args hP. cbn [g_ind g_ctor g_branch]. destruct (ind.(inductive_mind) == tg); [discriminate hP|reflexivity].
  - intros ind k u v pv cv hP. cbn [g_ind g_ctor g_branch]. destruct (ind.(inductive_mind) == tg); [discriminate hP|reflexivity].
Qed.

Lemma born_pars_fit_gAr g0 tg mt X w args :
  tclosed (fun c => negb (c == tg)) 0 (ptel mt) = true ->
  pars_fit (gV (block_base g0 tg (arities_decl mt)) tg mt X) mt w args -> pars_fit (block_step g0 tg mt) mt w args.
Proof.
  intros hc [hl ht]. split; [exact hl|].
  exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_tclosed _ _ _ w 0 _ (born_gAr_step_agree g0 tg mt X) hc)
           (fun i => ltac:(reflexivity)) ht).
Qed.

(** The size premise of [arities_rec_sound] for the tau family of a
    monomorphic born target whose parameters do not mention [tg]. *)
Lemma born_xtau_small_ar {cf : checker_flags} univs retro rest g0 tg mt caps
  (modeled : realized_env_model (mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro) (block_step g0 tg mt))
  (hg : genv_ok g0) (shape : iblock_shape mt xpredT)
  (mono : mt.(ind_universes) = Monomorphic_ctx)
  (pclosed : tclosed (fun c => negb (c == tg)) 0 (ptel mt) = true)
  (nopi : tau_nopib tg mt xpredT = true) {Σ0 : global_env} (wellformed : wf Σ0) (heq0 : Σ0.(universes) = univs) φ :
  forall u v j idecl args,
     consistent_instance_ext (mk_global_env univs ((tg, InductiveDecl (arities_decl mt)) :: rest) retro, φ)
       mt.(ind_universes) u ->
     satisfies v (global_ext_constraints
       (mk_global_env univs ((tg, InductiveDecl (arities_decl mt)) :: rest) retro, φ)) ->
     nth_error mt.(ind_bodies) j = Some idecl -> Sort.is_propositional idecl.(ind_sort) = false ->
     pars_fit (gV (block_base g0 tg (arities_decl mt)) tg mt (born_xtau g0 tg mt caps)) mt (subst_instance_valuation u v) args ->
     fib (bbnd mt (subst_instance_valuation u v)) (born_xtau g0 tg mt caps (subst_instance_valuation u v)) j args ∈
       𝕍 (lvl (subst_instance_valuation u v) idecl.(ind_sort)).
Proof.
  intros u v j idecl args ci valid eb _ fit.
  assert (u0 : u = []).
  { unfold consistent_instance_ext, consistent_instance in ci. rw mono in ci. destruct u; [reflexivity|discriminate ci]. }
  subst u.
  assert (declared : declared_minductive (mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro) tg mt).
  { left. reflexivity. }
  assert (instance : consistent_instance_ext (mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro, φ) mt.(ind_universes) []).
  { unfold consistent_instance_ext, consistent_instance. rw mono. reflexivity. }
  exact (born_xtau_small _ g0 tg mt caps modeled hg shape declared φ instance v valid nopi wellformed heq0 j idecl args eb
           (born_pars_fit_gAr g0 tg mt _ _ args pclosed fit)).
Qed.

(** The arities stage of the born target over a realized model of the
    environment before it (R144-kargs section 6, step 3). *)
Lemma born_ar_stage {cf : checker_flags} univs retro rest g0 tg mt :
  wf (mk_global_env univs rest retro) -> fresh_global tg rest ->
  realized_env_model (mk_global_env univs rest retro) g0 ->
  on_udecl univs mt.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest retro, mt.(ind_universes)) tg mt ->
  supported_decl tg (arities_decl mt) ->
  realized_env_model (mk_global_env univs ((tg, InductiveDecl (arities_decl mt)) :: rest) retro)
    (block_step g0 tg (arities_decl mt)).
Proof.
  intros wfr hfresh IH hud hoi hsup.
  refine (G.realized_cons_decl univs retro tg (InductiveDecl (arities_decl mt)) rest g0 _ wfr eq_refl hfresh IH _).
  split; [exact hsup|].
  exact (@G.block_ok_arities g0 cf _ _ _ _ _ univs retro tg mt rest wfr IH hud hoi).
Qed.

(** Every typing in the arities environment of the born target is sound in
    the arities stage genv whose target family is read through tau
    (R144-kargs section 6, steps 2-3 assembled). *)
Lemma born_ar_sound {cf : checker_flags} univs retro rest g0 tg mt caps φ
  (wfr : wf (mk_global_env univs rest retro)) (ftg : fresh_global tg rest)
  (modeled0 : realized_env_model (mk_global_env univs rest retro) g0)
  (modeled : realized_env_model (mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro) (block_step g0 tg mt))
  (hud : on_udecl univs mt.(ind_universes))
  (hoi : on_inductive (lift_typing typing) (mk_global_env univs rest retro, mt.(ind_universes)) tg mt)
  (hsup : supported_decl tg (arities_decl mt))
  (hg : genv_ok g0) (shape : iblock_shape mt xpredT)
  (mono : mt.(ind_universes) = Monomorphic_ctx)
  (pclosed : tclosed (fun c => negb (c == tg)) 0 (ptel mt) = true)
  (nopi : tau_nopib tg mt xpredT = true) :
  forall Γ t T,
    (mk_global_env univs ((tg, InductiveDecl (arities_decl mt)) :: rest) retro, φ) ;;; Γ |- t : T ->
    Pty (mk_global_env univs ((tg, InductiveDecl (arities_decl mt)) :: rest) retro, φ)
      (gV (block_base g0 tg (arities_decl mt)) tg mt (born_xtau g0 tg mt caps)) Γ t T.
Proof.
  exact (fst (@G.arities_rec_sound g0 cf _ _ _ _ _ univs retro tg mt rest φ (born_xtau g0 tg mt caps)
    wfr ftg modeled0 (born_ar_stage univs retro rest g0 tg mt wfr ftg modeled0 hud hoi hsup)
    (born_xtau_inv g0 tg mt caps hg nopi)
    (fix_blocks_of_checks _ _ (kernel_fix_checks_ok _))
    (born_xtau_small_ar univs retro rest g0 tg mt caps modeled hg shape mono pclosed nopi wfr eq_refl φ))).
Qed.

(** Step 4: the arities stage genv and the born target genv agree on every
    term whose target inductives carry the empty instance and that has no
    constructor, case or projection of the target. *)
Definition born_tgi (tg : kername) (ind : inductive) (u : Instance.t) : bool :=
  if ind.(inductive_mind) == tg then match u with [] => true | _ => false end else true.

Lemma born_tau_ind_bnd g0 tg mt caps v j args x
  (hnp : forall j b, nth_error mt.(ind_bodies) j = Some b -> Sort.is_propositional b.(ind_sort) = false) :
  x ∈ tau_ind (block_step g0 tg mt) tg mt caps j [] v args -> x ∈ bbnd mt (subst_instance_valuation [] v) j.
Proof.
  unfold tau_ind, Tau.tau_img, bbnd. destruct (nth_error mt.(ind_bodies) j) as [b|] eqn:e; intros hx.
  - pose proof (hnp _ _ e) as hp. destruct (Sort.is_propositional (ind_sort b)); [discriminate hp|].
    exact (fstS (fstS (ZFincomp _ _ _) hx)).
  - destruct (ZFinempty x hx).
Qed.

Lemma born_ar_target_agree g0 tg mt caps (hg : genv_ok g0) (nopi : tau_nopib tg mt xpredT = true)
  (hnp : forall j b, nth_error mt.(ind_bodies) j = Some b -> Sort.is_propositional b.(ind_sort) = false) :
  genv_agree2 (born_tgi tg) (fun c => negb (c == tg))
    (gV (block_base g0 tg (arities_decl mt)) tg mt (born_xtau g0 tg mt caps))
    (tau_target_genv_at (block_step g0 tg mt) tg mt caps).
Proof.
  split; [intros; reflexivity|]. split; [|split].
  - intros ind u v args hP. unfold born_tgi in hP. cbn [g_ind gV block_base tau_target_genv_at block_step].
    destruct (ind.(inductive_mind) == tg) eqn:hm.
    + destruct u; [|discriminate hP].
      pose proof (e := tau_ind_agree g0 tg mt caps hg nopi (inductive_ind ind) [] [] _ v args (inst_agree_siv_nil v)).
      apply ZFext; intros x hx.
      * exact (transpS (fun S => x ∈ S) e (sndS (fstS (ZFincomp _ _ _) hx))).
      * apply (sndS (ZFincomp _ _ _)). split.
        -- exact (born_tau_ind_bnd g0 tg mt caps v _ args x hnp hx).
        -- exact (transpS (fun S => x ∈ S) (sym e) hx).
    + unfold ind_of. cbn. rw hm. reflexivity.
  - intros ind k u v args hP. cbn [g_ctor gV block_base tau_target_genv_at block_step]. unfold ctor_of.
    destruct (ind.(inductive_mind) == tg); [discriminate hP|reflexivity].
  - intros ind k u v pv cv hP. cbn [g_branch gV block_base tau_target_genv_at block_step]. unfold branch_of.
    destruct (ind.(inductive_mind) == tg); [discriminate hP|reflexivity].
Qed.

(** Step 4': membership of an argument typed in the arities environment of
    the target block, read in the born target genv.  The argument may mention
    the target inductives (with the empty instance) but no constructor, case
    or projection of it; its type and context are free of the target. *)
Lemma born_aopen_mem {cf : checker_flags} univs retro rest g0 tg mt caps φ
  (wfr : wf (mk_global_env univs rest retro)) (ftg : fresh_global tg rest)
  (modeled0 : realized_env_model (mk_global_env univs rest retro) g0)
  (modeled : realized_env_model (mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro) (block_step g0 tg mt))
  (hud : on_udecl univs mt.(ind_universes))
  (hoi : on_inductive (lift_typing typing) (mk_global_env univs rest retro, mt.(ind_universes)) tg mt)
  (hsup : supported_decl tg (arities_decl mt))
  (hg : genv_ok g0) (shape : iblock_shape mt xpredT)
  (mono : mt.(ind_universes) = Monomorphic_ctx)
  (pclosed : tclosed (fun c => negb (c == tg)) 0 (ptel mt) = true)
  (nopi : tau_nopib tg mt xpredT = true)
  (hnp : forall j b, nth_error mt.(ind_bodies) j = Some b -> Sort.is_propositional b.(ind_sort) = false)
  Γ a T v γ
  (ht : (mk_global_env univs ((tg, InductiveDecl (arities_decl mt)) :: rest) retro, φ) ;;; Γ |- a : T)
  (ha : wfm2 (born_tgi tg) (fun c => negb (c == tg)) #|Γ| a = true)
  (hT : wfm (fun c => negb (c == tg)) #|Γ| T = true)
  (hΓ : tclosed (fun c => negb (c == tg)) 0 (List.rev Γ) = true)
  (valid : satisfies v (global_ext_constraints
     (mk_global_env univs ((tg, InductiveDecl (arities_decl mt)) :: rest) retro, φ)))
  (hs : sat_ctx (block_step g0 tg mt) v γ Γ) :
  interp (tau_target_genv_at (block_step g0 tg mt) tg mt caps) v γ a ∈ interp (block_step g0 tg mt) v γ T.
Proof.
  pose proof (hst := born_gAr_step_agree g0 tg mt (born_xtau g0 tg mt caps)).
  pose proof (hs' := sat_ctx_genv _ _ _ v γ Γ (genv_agree_sym _ _ _ hst) hΓ hs).
  destruct (born_ar_sound univs retro rest g0 tg mt caps φ wfr ftg modeled0 modeled hud hoi hsup hg shape
    mono pclosed nopi Γ a T ht) as [_ hb].
  destruct hb as [hm _].
  pose proof (hmem := hm v γ valid hs').
  destruct (interp_genv2_box _ _ v a _ _ (born_ar_target_agree g0 tg mt caps hg nopi hnp)) as [ea].
  refine (transpS (fun Y => _ ∈ Y) (interp_genv _ _ v #|Γ| T γ _ hT hst) _).
  exact (transpS (fun x => x ∈ _) (ea #|Γ| γ ha) hmem).
Qed.

(** Step 5': the arities-typed key argument arm and its membership in the
    capture environment of a key (instance [] of the target). *)
Definition born_aopen_arg {cf : checker_flags} univs retro rest tg mt m capTs φ ui a (p : context_decl) : Prop :=
  exists Γ1, TauSource.tau_open_data tg mt m capTs ui p Γ1 /\ closedu 0 a /\
    wfm2 (born_tgi tg) (fun c => negb (c == tg)) #|mt.(ind_params) ,,, Γ1| a = true /\
    wfm (fun c => negb (c == tg)) #|mt.(ind_params) ,,, Γ1| (subst_instance ui p.(decl_type)) = true /\
    tclosed (fun c => negb (c == tg)) 0 (List.rev (mt.(ind_params) ,,, Γ1)) = true /\
    ∥ (mk_global_env univs ((tg, InductiveDecl (arities_decl mt)) :: rest) retro, φ) ;;;
        mt.(ind_params) ,,, Γ1 |- a : subst_instance ui p.(decl_type) ∥.

Lemma born_aopen_cap_mem {cf : checker_flags} univs retro rest g0 tg mt caps φ
  (wfr : wf (mk_global_env univs rest retro)) (ftg : fresh_global tg rest)
  (modeled0 : realized_env_model (mk_global_env univs rest retro) g0)
  (modeled : realized_env_model (mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro) (block_step g0 tg mt))
  (hud : on_udecl univs mt.(ind_universes))
  (hoi : on_inductive (lift_typing typing) (mk_global_env univs rest retro, mt.(ind_universes)) tg mt)
  (hsup : supported_decl tg (arities_decl mt))
  (hg : genv_ok g0) (shape : iblock_shape mt xpredT)
  (mono : mt.(ind_universes) = Monomorphic_ctx)
  (pclosed : tclosed (fun c => negb (c == tg)) 0 (ptel mt) = true)
  (nopi : tau_nopib tg mt xpredT = true)
  (hnp : forall j b, nth_error mt.(ind_bodies) j = Some b -> Sort.is_propositional b.(ind_sort) = false)
  (instt : consistent_instance_ext (mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro, φ) mt.(ind_universes) [])
  v (valid : satisfies v (global_ext_constraints (mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro, φ)))
  m capTs Bs cs (ctl : #|capTs| = m) (csl : #|cs| = m) (Bsl : #|Bs| = mt.(ind_npars))
  (fit : pars_fit (block_step g0 tg mt) mt (subst_instance_valuation [] v) Bs)
  (capfree : forallb (TauCorr.tau_free tg 0) capTs = true)
  (csfit : forall p B, nth_error capTs p = Some B ->
     nth p cs ∅ ∈ interp (block_step g0 tg mt) (subst_instance_valuation [] v) junk B)
  ui a p γ :
  born_aopen_arg univs retro rest tg mt m capTs φ ui a p ->
  interp (tau_target_genv_at (block_step g0 tg mt) tg mt caps) (subst_instance_valuation [] v)
    (TauCorr.tau_cap_env (block_step g0 tg mt) mt v [] m Bs cs) a
  ∈ interp (block_step g0 tg mt) (subst_instance_valuation ui v) γ p.(decl_type).
Proof.
  intros (Γ1 & hdat & cu & ha & hT & hΓ & [ht]).
  refine (@TauSource.tau_open_mem_g cf _ _ tg mt caps shape modeled φ [] instt v m capTs Bs cs ctl csl Bsl fit
    capfree csfit ui a p γ Γ1 hdat _).
  intros hs.
  pose proof (hm := born_aopen_mem univs retro rest g0 tg mt caps φ wfr ftg modeled0 modeled hud hoi hsup hg shape
    mono pclosed nopi hnp _ a _ v _ ht ha hT hΓ valid hs).
  refine (transpS (fun x => x ∈ _) _ hm).
  have e := interp_subst_instance (tau_target_genv_at (block_step g0 tg mt) tg mt caps) v [] a
    (TauCorr.tau_cap_env (block_step g0 tg mt) mt v [] m Bs cs)
    (tau_target_genv_at_ok _ tg mt caps (rm_ok _ _ modeled) nopi).
  rw (PCUICUnivSubst.closedu_subst_instance [] a cu) in e. exact e.
Qed.

End ModelNestedBornAr.
