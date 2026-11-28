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
From MetaRocq.SetModel Require Import NestedMvpCompileIx NestedMvpIContainerIx NestedMvpOrigIxChecks NestedMvpBornTwinsIx NestedMvpBornNoInner.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelGenericBlockRealization ModelNestedFieldOkG ModelNestedNewInd ModelNestedIndexedRealization.
From MetaRocq.SetModel Require Import ModelNestedTau ModelNestedTauCopy ModelNestedTauGenv ModelNestedTauCorr NestedMvpXOracle ModelNestedTauNp.
From MetaRocq.SetModel Require Import ModelNestedBornBlock.
From MetaRocq.SetModel Require Import ModelNestedBornNp ModelNestedBornKbx ModelNestedBornKbxNp ModelNestedBornKbxTau ModelNestedKKBornFoldIx NestedMvpNormGenUpA NestedMvpBornBeta2 NestedMvpBornInstIx NestedMvpBornChecks NestedMvpBornIxK NestedMvpNormGen.
From MetaRocq.SetModel Require Import ModelNestedEnvCons NestedMvpNorm NestedMvpNormPass ModelNestedNormBlock NestedMvpNormPassOn NestedMvpZeta NestedMvpZetaTyping ModelNestedZetaBlock ModelNestedEnv.
From MetaRocq.SetModel Require Import ModelNestedBornOrc ModelNestedBornCaps ModelNestedBornArgs ModelNestedBetaInst ModelNestedBornCert.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard.
From MetaRocq.SetModel Require NestedMvpNorm.
From MetaRocq.SetModel Require Import ConsistencySpec.
From MetaRocq.SetModel Require Import NestedMvpBornRank NestedMvpMutualizeK NestedMvpMutualizeKK NestedMvpMutualizeKLast NestedMvpMutualizeKKEnv.
From MetaRocq.SetModel Require Import NestedMvpMutualizeKKeptP NestedMvpMutualizePos ModelNestedGenv ModelNestedKKBorn ModelNestedBornWf.
From MetaRocq.SetModel Require Import NestedMvpBornKb NestedMvpNormGenWl NestedMvpEnvLevels NestedMvpBornNuU ModelNestedBornEnv.
From MetaRocq.SetModel Require Import NestedMvpNormGenRu.
From MetaRocq.SetModel Require Import ModelNestedBornGate.
Set Default Goal Selector "!".

(** * Run 151 (T2): the multi-block born fold

    [mvp_env_okb_nbf ncs Σ] walks the declarations: constants are
    skipped (as in [mvp_env_okb_n]); an inductive block passes the run 23
    step check [mvp_block_okb_nx] (the inductive step of [mvp_env_okb_n])
    or the born step [born_fold_stepb]: a scope check of the block in the
    environment up to it, then the born step [born_step_b]
    (ModelNestedBornEnv.v) at the tables of [born_arm_gb] or of
    [born_arm_gr]; the base is checked recursively.  The model is built
    by induction, each step over the model of its base: the old step by
    [nested_env_step_n], the born step by [born_step_model] (a model of
    the born top [(kn, md) :: (tg, mt) :: base]) restricted to
    [(kn, md) :: base] ([realized_env_model_restr]; the scope of the base
    comes from its model, the scope of the block from the scope check).

    The run 150 wrapper is frozen as [mvp_env_okb_nb_r150]; the wrapper
    [mvp_env_okb_nb] tries the fold lazily after it ([mvp_env_okb_nb_of_r150],
    [mvp_env_okb_nb_of_f]) and [checked_consistency_gen_nb] keeps the shape
    of [checked_consistency_gen_n].  New content only. *)

Module ModelNestedBornFold (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornGate.ModelNestedBornGate Z C.
Import FX FX.BX FX.BX.BF FX.BX.BF.KE FX.BX.BF.KE.KM FX.BX.BF.KE.KM.E FX.BX.BF.KE.KM.E.L.

(** A model of an environment is a model of a sub-environment with the
    same universes, provided the sub-environment is closed in scope
    (the only fields that read the declared names covariantly). *)
Lemma realized_env_model_restr {cf : checker_flags} univs retro (ds db : global_declarations) (g : genv) :
  (forall x, In x ds -> In x db) ->
  (forall c cb, declared_constant (mk_global_env univs ds retro) c cb ->
    wfm (declared_name (mk_global_env univs ds retro)) 0 cb.(cst_type) /\
    forall b, cb.(cst_body) = Some b -> wfm (declared_name (mk_global_env univs ds retro)) 0 b) ->
  (forall ind mdecl idecl, declared_inductive (mk_global_env univs ds retro) ind mdecl idecl ->
    ind_closed (declared_name (mk_global_env univs ds retro)) mdecl idecl ×
    tclosed (declared_name (mk_global_env univs ds retro)) #|mdecl.(ind_params)| (List.rev idecl.(ind_indices))) ->
  realized_env_model (mk_global_env univs db retro) g ->
  realized_env_model (mk_global_env univs ds retro) g.
Proof.
  intros hin hw hc R.
  have hdc : forall c cb, declared_constant (mk_global_env univs ds retro) c cb ->
    declared_constant (mk_global_env univs db retro) c cb by (intros c cb; apply hin).
  have hdm : forall c m, declared_minductive (mk_global_env univs ds retro) c m ->
    declared_minductive (mk_global_env univs db retro) c m by (intros c m; apply hin).
  have hdi : forall i m b, declared_inductive (mk_global_env univs ds retro) i m b ->
    declared_inductive (mk_global_env univs db retro) i m b by (intros i m b [h1 h2]; split; [exact (hdm _ _ h1)|exact h2]).
  constructor.
  - exact (rm_ok _ _ R).
  - exact hw.
  - intros ? ? ? ? ? ? h. exact (rm_type _ _ R _ _ _ _ _ _ (hdc _ _ h)).
  - intros ? ? ? ? ? ? h. exact (rm_body _ _ R _ _ _ _ _ _ (hdc _ _ h)).
  - intros ? ? ? ? ? h. exact (rm_quot _ _ R _ _ _ _ _ (hdc _ _ h)).
  - intros ? ? ? h. exact (rm_quot_ty _ _ R _ _ _ (hdc _ _ h)).
  - intros ? ? ? ? h. exact (rm_quot_lift _ _ R _ _ _ _ (hdc _ _ h)).
  - intros ? ? ? ? ? ? ? h. exact (rm_ind _ _ R _ _ _ _ _ _ _ (hdi _ _ _ h)).
  - intros ? ? ? ? ? ? ? ? h. exact (rm_sub _ _ R _ _ _ _ _ _ _ _ (hdi _ _ _ h)).
  - intros ? ? ? ? ? ? h. exact (rm_empty _ _ R _ _ _ _ _ _ (hdi _ _ _ h)).
  - intros ? ? ? ? ? ? ? h. exact (rm_noctors _ _ R _ _ _ _ _ _ _ (hdi _ _ _ h)).
  - intros ? ? ? ? ? ? ? h. exact (rm_ctor _ _ R _ _ _ _ _ _ _ (hdi _ _ _ h)).
  - intros ? ? ? ? ? ? ? ? h. exact (rm_branch _ _ R _ _ _ _ _ _ _ _ (hdi _ _ _ h)).
  - intros ? ? ? h. exact (fst (hc _ _ _ h)).
  - intros ? ? h. exact (rm_udecl _ _ R _ _ (hdm _ _ h)).
  - intros ? ? ? ? ? ? ? h. exact (rm_small _ _ R _ _ _ _ _ _ _ (hdi _ _ _ h)).
  - intros ? ? ? ? ? ? h. exact (rm_single_ctors _ _ R _ _ _ _ _ _ (hdi _ _ _ h)).
  - intros ? ? ? ? ? ? ? ? h. exact (rm_single_args _ _ R _ _ _ _ _ _ _ _ (hdi _ _ _ h)).
  - intros ? ? ? h. exact (rm_irr _ _ R _ _ _ (hdi _ _ _ h)).
  - intros ? ? ? h. exact (rm_proj_rec _ _ R _ _ _ (hdi _ _ _ h)).
  - intros ? ? ? ? ? ? ? h. exact (rm_field_prop _ _ R _ _ _ _ _ _ _ (hdi _ _ _ h)).
  - intros ? ? ? h h'. exact (rm_uniq _ _ R _ _ _ (hdm _ _ h) (hdm _ _ h')).
  - exact (rm_prim_free _ _ R).
  - intros ? ? ? ? ? ? h. exact (rm_rec _ _ R _ _ _ _ _ _ (hdm _ _ h)).
  - intros ? ? ? ? ? ? ? ? ? ? ? ? h. exact (rm_recarg _ _ R _ _ _ _ _ _ _ _ _ _ _ _ (hdi _ _ _ h)).
  - intros ? ? ? h. exact (snd (hc _ _ _ h)).
  - intros ? ? ? ? ? ? ? ? h. exact (rm_cidx _ _ R _ _ _ _ _ _ _ _ (hdi _ _ _ h)).
  - intros ? ? ? ? ? ? ? ? ? h. exact (rm_var _ _ R _ _ _ _ _ _ _ _ _ (hdi _ _ _ h)).
Qed.

(** The scope check of a block in the environment up to it. *)
Definition born_scopeb univs retro (base : global_declarations) kn md : bool :=
  mvp_closedb (declared_name (mk_global_env univs ((kn, InductiveDecl md) :: base) retro)) md.

(** The born top restricted to the block over its base. *)
Lemma born_top_restr {cf : checker_flags} univs retro base kn md tg mt (g g0 : genv) :
  born_scopeb univs retro base kn md ->
  realized_env_model (mk_global_env univs base retro) g0 ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl md) :: (tg, InductiveDecl mt) :: base) retro) g ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl md) :: base) retro) g.
Proof.
  intros hs Rb R. set (S := mk_global_env univs ((kn, InductiveDecl md) :: base) retro).
  have himp : forall c, declared_name (mk_global_env univs base retro) c -> declared_name S c.
  { intros c h. rewrite /declared_name /=. rewrite /declared_name in h. by rewrite h orb_true_r. }
  apply (realized_env_model_restr univs retro ((kn, InductiveDecl md) :: base)
    ((kn, InductiveDecl md) :: (tg, InductiveDecl mt) :: base) g); [| | |exact R].
  - intros x [->|h]; [left; reflexivity|right; right; exact h].
  - intros c cb [e|h]; [discriminate e|].
    have [h1 h2] := rm_wfm _ _ Rb c cb h.
    split; [exact (wfm_impl _ _ _ _ himp h1)|intros b hb; exact (wfm_impl _ _ _ _ himp (h2 b hb))].
  - intros ind mdecl idecl [hm hn]. destruct hm as [e|hm].
    + injection e as e1 e2. subst mdecl.
      split; [exact (mvp_closedb_spec _ _ _ _ hs hn)|exact (mvp_closedb_indices _ _ _ _ hs hn)].
    + have hdi : declared_inductive (mk_global_env univs base retro) ind mdecl idecl by split.
      split; [exact (ind_closed_impl _ _ _ _ himp (rm_closed _ _ Rb _ _ _ hdi))|
              exact (tclosed_impl _ _ _ _ himp (rm_idxcl _ _ Rb _ _ _ hdi))].
Qed.

Section Fold.
Context {cf : checker_flags} {orc : mvp_orc}.

(** The born step at the two table choices of the wrapper. *)
Definition born_fold_stepb univs retro (base : global_declarations) kn md : bool :=
  if born_scopeb univs retro base kn md then
  if born_step_b (orc := orc) (hxf := mvp_hkcusxwnoplcitbdergyaf_on) (cf := cf) true true
       born_ftf born_ft2f born_Lff born_tu univs retro base kn md then true else
     born_step_b (orc := orc) (hxf := mvp_hkcusxwnoplcitbdergyaf_on) (cf := cf) true true
       born_ftf born_ft2r born_Lff born_tur univs retro base kn md
  else false.

Fixpoint mvp_env_okb_nbf_d (ncs : list (term × NestedMvpNorm.mvp_nc)) univs retro (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => mvp_env_okb_nbf_d ncs univs retro rest
  | (kn, InductiveDecl md) :: rest =>
    (if mvp_block_okb_nx ncs rest kn md then true else born_fold_stepb univs retro rest kn md) &&
    mvp_env_okb_nbf_d ncs univs retro rest
  end.

Definition mvp_env_okb_nbf (ncs : list (term × NestedMvpNorm.mvp_nc)) (Σ : global_env) : bool :=
  mvp_env_okb_nbf_d ncs Σ.(universes) Σ.(retroknowledge) Σ.(declarations).

(** The old gate is an instance of the fold. *)
Lemma mvp_env_okb_nbf_d_of_n ncs univs retro decls :
  mvp_env_okb_n ncs decls = true -> mvp_env_okb_nbf_d ncs univs retro decls = true.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn [mvp_env_okb_nbf_d]; [done|exact IH|].
  rewrite mvp_env_okb_n_ind => /andP [-> h]. exact (IH h).
Qed.

Theorem mvp_env_okb_nbf_model ncs univs retro decls {hup : mvp_up_sound univs.2} :
  retro = Retroknowledge.empty ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs decls retro) ->
  axiom_free (mk_global_env univs decls retro) ->
  mvp_env_okb_nbf_d ncs univs retro decls = true ->
  ∑ g : genv, realized_env_model (mk_global_env univs decls retro) g.
Proof.
  intros hretro. induction decls as [|[kn d] rest IH]; intros wfs haf hok.
  - exists (genv_checked_n ncs []). destruct wfs as [[hu] hd].
    exact (nested_env_model_n ncs univs retro [] (hup := hup) hretro hu hd haf eq_refl).
  - have wfr := mvp_kk_wf_tail univs retro _ _ wfs.
    have [hafr hax] := mvp_kk_axf_tail univs retro _ _ haf.
    destruct d as [cb|md]; cbn [mvp_env_okb_nbf_d] in hok.
    + have [g R] := IH wfr hafr hok.
      exists (mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)).
      exact (mvp_kkbx_model_const univs retro rest kn cb g wfs hax R).
    + move/andP: hok => [hblk hok]. have [g R] := IH wfr hafr hok.
      case hn: (mvp_block_okb_nx ncs rest kn md) in hblk.
      * subst retro. destruct wfs as [[hu] hd]. cbn in hd. depelim hd.
        exists (genv_step_nx ncs g rest kn md).
        exact (nested_env_step_n ncs univs rest kn md g (hup := hup) hu hd o R hn).
      * rewrite /born_fold_stepb in hblk.
        case hs: (born_scopeb univs retro rest kn md) in hblk; [|discriminate].
        case hb: (born_step_b _ _ _ _ _ _ _ _ _ _ _) in hblk.
        { have [_ [g' R']] := born_step_model (hpxs := mvp_px_sound_hkcusxwnoplcitbdergyaf) (ft := mvp_ft_nil)
            true true born_ftf born_ft2f born_Lff born_tu univs retro (hup := hup) kn md rest g wfs R hb.
          exists g'. exact (born_top_restr univs retro rest kn md _ _ g' g hs R R'). }
        { have [_ [g' R']] := born_step_model (hpxs := mvp_px_sound_hkcusxwnoplcitbdergyaf) (ft := mvp_ft_nil)
            true true born_ftf born_ft2r born_Lff born_tur univs retro (hup := hup) kn md rest g wfs R hblk.
          exists g'. exact (born_top_restr univs retro rest kn md _ _ g' g hs R R'). }
Qed.

(** Reading lemmas for the tests: the fold over a prefix of [n]
    declarations ([mvp_env_okb_nbf_seg]) and the born step at either table
    choice, without evaluating the other one. *)
Fixpoint mvp_env_okb_nbf_seg (ncs : list (term × NestedMvpNorm.mvp_nc)) univs retro (n : nat) (decls : global_declarations) : bool :=
  match n, decls with
  | 0, _ | _, [] => true
  | S n, (_, ConstantDecl _) :: rest => mvp_env_okb_nbf_seg ncs univs retro n rest
  | S n, (kn, InductiveDecl md) :: rest =>
    (if mvp_block_okb_nx ncs rest kn md then true else born_fold_stepb univs retro rest kn md) &&
    mvp_env_okb_nbf_seg ncs univs retro n rest
  end.

Lemma mvp_env_okb_nbf_d_seg ncs univs retro n decls :
  mvp_env_okb_nbf_seg ncs univs retro n decls = true ->
  mvp_env_okb_nbf_d ncs univs retro (skipn n decls) = true ->
  mvp_env_okb_nbf_d ncs univs retro decls = true.
Proof.
  revert decls. induction n as [|n IH]; intros [|[kn [cb|md]] rest] h1 h2; try exact h2.
  - exact (IH rest h1 h2).
  - cbn [mvp_env_okb_nbf_seg] in h1. cbn [mvp_env_okb_nbf_d]. move/andP: h1 => [-> h1].
    exact (IH rest h1 h2).
Qed.

Lemma born_fold_stepb_of_f univs retro base kn md :
  born_scopeb univs retro base kn md = true ->
  born_step_b (orc := orc) (hxf := mvp_hkcusxwnoplcitbdergyaf_on) (cf := cf) true true
    born_ftf born_ft2f born_Lff born_tu univs retro base kn md = true ->
  born_fold_stepb univs retro base kn md = true.
Proof. rewrite /born_fold_stepb => -> ->. reflexivity. Qed.

Lemma born_fold_stepb_of_r univs retro base kn md :
  born_scopeb univs retro base kn md = true ->
  born_step_b (orc := orc) (hxf := mvp_hkcusxwnoplcitbdergyaf_on) (cf := cf) true true
    born_ftf born_ft2r born_Lff born_tur univs retro base kn md = true ->
  born_fold_stepb univs retro base kn md = true.
Proof. rewrite /born_fold_stepb => -> ->. by case: born_step_b. Qed.

Lemma born_step_b_of {hxf : mvp_hxf} sb wd ftf ft2f Lff tu univs retro base kn md :
  mvp_kkbx_born_okb (orc := orc) (hxf := hxf) (cf := cf) sb wd ftf ft2f Lff univs retro base kn md = true ->
  born_arm_certb (orc := orc) (hxf := hxf) (cf := cf) sb ftf ft2f Lff tu univs retro base kn md = true ->
  born_step_b (orc := orc) (hxf := hxf) (cf := cf) sb wd ftf ft2f Lff tu univs retro base kn md = true.
Proof. rewrite /born_step_b => -> ->. reflexivity. Qed.

Lemma mvp_env_okb_nbf_d_born ncs univs retro kn md rest :
  born_fold_stepb univs retro rest kn md = true ->
  mvp_env_okb_nbf_d ncs univs retro rest = true ->
  mvp_env_okb_nbf_d ncs univs retro ((kn, InductiveDecl md) :: rest) = true.
Proof. cbn [mvp_env_okb_nbf_d] => -> ->. by case: mvp_block_okb_nx. Qed.

(** Run 151: the wrapper gate with the born fold, lazily. *)
Definition mvp_env_okb_nb (ncs : list (term × NestedMvpNorm.mvp_nc)) (Σ : global_env) : bool :=
  if mvp_env_okb_nb_r150 ncs Σ then true else mvp_env_okb_nbf ncs Σ.

Lemma mvp_env_okb_nb_of_r150 ncs Σ : mvp_env_okb_nb_r150 ncs Σ = true -> mvp_env_okb_nb ncs Σ = true.
Proof. by rewrite /mvp_env_okb_nb => ->. Qed.

Lemma mvp_env_okb_nb_of_r147 ncs Σ : mvp_env_okb_nb_r147 ncs Σ = true -> mvp_env_okb_nb ncs Σ = true.
Proof. move=> h. exact (mvp_env_okb_nb_of_r150 ncs Σ (mvp_env_okb_nb_r150_of_r147 ncs Σ h)). Qed.

Lemma mvp_env_okb_nb_of_n ncs Σ : mvp_env_okb_n ncs Σ.(declarations) = true -> mvp_env_okb_nb ncs Σ = true.
Proof. move=> h. exact (mvp_env_okb_nb_of_r150 ncs Σ (mvp_env_okb_nb_r150_of_n ncs Σ h)). Qed.

Lemma mvp_env_okb_nb_of_f ncs Σ : mvp_env_okb_nbf ncs Σ = true -> mvp_env_okb_nb ncs Σ = true.
Proof. rewrite /mvp_env_okb_nb => ->. by case: mvp_env_okb_nb_r150. Qed.

Theorem checked_consistency_gen_nb (ncs : list (term × NestedMvpNorm.mvp_nc)) (Σ : global_env_ext) na s t
  {hup : mvp_up_sound (global_constraints Σ.1)} :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ ->
  axiom_free Σ.1 -> mvp_env_okb_nb ncs Σ.1 = true ->
  Sort.is_propositional s = true ->
  @typing cf structural_guard_checker Σ [] t (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False.
Proof.
  intros hretro hwf haf hok hs ht. move: hok. rewrite /mvp_env_okb_nb.
  case h150: mvp_env_okb_nb_r150 => /= hf.
  - exact (checked_consistency_gen_nb_r150 ncs Σ na s t (hup := hup) hretro hwf haf h150 hs ht).
  - destruct Σ as [[univs decls retro] φ]; cbn in *.
    have [g R] := mvp_env_okb_nbf_model ncs univs retro decls (hup := hup) hretro (fst hwf) haf hf.
    exact (realized_consistency (mk_global_env univs decls retro, φ) _ R na s t hwf hs ht).
Qed.

End Fold.

Definition checked_prop_consistency_nb {orc : mvp_orc} ncs Σ {hup : mvp_up_sound (global_constraints Σ.1)}
  na t hretro hwf haf hok ht :=
  checked_consistency_gen_nb (cf := prop_checker_flags) (orc := orc) ncs Σ (hup := hup) na sProp t hretro hwf haf hok eq_refl ht.
Definition checked_sprop_consistency_nb {orc : mvp_orc} ncs Σ {hup : mvp_up_sound (global_constraints Σ.1)}
  na t hretro hwf haf hok ht :=
  checked_consistency_gen_nb (cf := sprop_checker_flags) (orc := orc) ncs Σ (hup := hup) na sSProp t hretro hwf haf hok eq_refl ht.

End ModelNestedBornFold.
