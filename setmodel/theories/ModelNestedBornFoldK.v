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
From MetaRocq.SetModel Require Import NestedMvpNormGenRu NestedMvpNormGenS.
From MetaRocq.SetModel Require Import ModelNestedBornGate.
From MetaRocq.SetModel Require Import ModelNestedBornFold.
Set Default Goal Selector "!".

(** * Run 169: the born fold keeping the translated tops

    design/R169-keep-translated.md §2.1.  [mvp_env_okb_nbk] is a third,
    additive arm after the run 151 wrapper [mvp_env_okb_nb] (unchanged):
    [mvp_env_okb_nbx Σ := if mvp_env_okb_nb Σ then true else mvp_env_okb_nbk Σ],
    and [checked_consistency_gen_nbx] keeps the shape of
    [checked_consistency_gen_nb].  New content only. *)
Module ModelNestedBornFoldK (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornFold.ModelNestedBornFold Z C.
Import FX FX.BX FX.BX.BF FX.BX.BF.KE FX.BX.BF.KE.KM FX.BX.BF.KE.KM.E FX.BX.BF.KE.KM.E.L.

Section FoldK.
Context {cf : checker_flags} {orc : mvp_orc}.

(** * Run 169: the fold keeping the translated tops (design/R169-keep-translated.md §2.1)
    [mvp_env_okb_nbk_d] walks the declarations as [mvp_env_okb_nbf_d],
    but over the extended list [e]: after a born step at [(kn, md)] on
    [e] the list becomes [(kn, md) :: (tg, mt) :: e], so later blocks are
    checked against the translated blocks.  Each declaration name is
    checked fresh in [e] and in scope of the original declarations up to
    it ([born_const_scopeb], [born_scopeb]).  The model of [e] is built by
    induction ([mvp_env_okb_nbk_inv]) and restricted once to the original
    declarations ([mvp_env_okb_nbk_model]). *)
Definition born_fold_topk_r201 univs retro (base : global_declarations) kn md : option global_declarations :=
  if born_step_b (orc := orc) (hxf := mvp_hkcusxwnoplcitbdergyaf_on) (cf := cf) true true
       born_ftf born_ft2f born_Lff born_tu univs retro base kn md
  then Some ((kn, InductiveDecl md) :: (mvp_target_name base kn,
         InductiveDecl (mvp_kkbx_block (orc := orc) (hxf := mvp_hkcusxwnoplcitbdergyaf_on) true born_ftf born_ft2f base kn md)) :: base)
  else if born_step_b (orc := orc) (hxf := mvp_hkcusxwnoplcitbdergyaf_on) (cf := cf) true true
       born_ftf born_ft2r born_Lff born_tur univs retro base kn md
  then Some ((kn, InductiveDecl md) :: (mvp_target_name base kn,
         InductiveDecl (mvp_kkbx_block (orc := orc) (hxf := mvp_hkcusxwnoplcitbdergyaf_on) true born_ftf born_ft2r base kn md)) :: base)
  else None.

(** * Run 202: a third table choice, lazily after the run 169 two
    ([born_fold_topk_r201], frozen): the copy table [born_ft2s] =
    [born_ft2r] with the untrusted entries of [NestedMvpNormGenS.v] in
    front (second-level copy fields of the ix born table reduced to plain
    recursive fields (class D) or to [sigT] containers through
    [is_relevant]/[is_irrelevant]/[lift_typing] (class B), gate 25). *)
Definition born_ft2s (d' : global_declarations) (kn tg : kername) (md2 : mutual_inductive_body) : mvp_ftab2 :=
  mvp_ft2_s (hxf := mvp_hkcusxwnoplcitbdergyaf_on) (ft := born_ftf d' kn tg md2) (ft2 := born_ft2r (orc := orc) d' kn tg md2)
    (orc := orc) true 12 (mvp_gens_okh ["sigT"])
    ["is_relevant"; "is_irrelevant"; "lift_typing0"; "lift_typing"; "lift_typing1"] d' kn tg md2.
Definition born_tus (d : global_declarations) (kn : kername) (md : mutual_inductive_body) : mvp_btab :=
  let tg := mvp_target_name d kn in
  mvp_btabu (hxf := mvp_hkcusxwnoplcitbdergyaf_on) true d kn tg md
    (ft := born_ftf d kn tg md) (ft2 := born_ft2s d kn tg md) (orc := orc).

Definition born_fold_topk univs retro (base : global_declarations) kn md : option global_declarations :=
  match born_fold_topk_r201 univs retro base kn md with
  | Some e => Some e
  | None =>
    if born_step_b (orc := orc) (hxf := mvp_hkcusxwnoplcitbdergyaf_on) (cf := cf) true true
         born_ftf born_ft2s born_Lff born_tus univs retro base kn md
    then Some ((kn, InductiveDecl md) :: (mvp_target_name base kn,
           InductiveDecl (mvp_kkbx_block (orc := orc) (hxf := mvp_hkcusxwnoplcitbdergyaf_on) true born_ftf born_ft2s base kn md)) :: base)
    else None
  end.

Definition born_const_scopeb univs retro (rest : global_declarations) kn cb : bool :=
  let P := declared_name (mk_global_env univs ((kn, ConstantDecl cb) :: rest) retro) in
  if wfm P 0 cb.(cst_type) then
    match cb.(cst_body) with Some b => wfm P 0 b | None => true end
  else false.

Fixpoint mvp_env_okb_nbk_d (ncs : list (term × NestedMvpNorm.mvp_nc)) univs retro (decls : global_declarations) :
  option global_declarations :=
  match decls with
  | [] => Some []
  | (kn, d) :: rest =>
    match mvp_env_okb_nbk_d ncs univs retro rest with
    | None => None
    | Some e =>
      if declared_name (mk_global_env univs e retro) kn then None else
      match d with
      | ConstantDecl cb =>
        if born_const_scopeb univs retro rest kn cb then Some ((kn, ConstantDecl cb) :: e) else None
      | InductiveDecl md =>
        if born_scopeb univs retro rest kn md then
          if mvp_block_okb_nx ncs e kn md then Some ((kn, InductiveDecl md) :: e)
          else born_fold_topk univs retro e kn md
        else None
      end
    end
  end.

Definition mvp_env_okb_nbk (ncs : list (term × NestedMvpNorm.mvp_nc)) (Σ : global_env) : bool :=
  match mvp_env_okb_nbk_d ncs Σ.(universes) Σ.(retroknowledge) Σ.(declarations) with
  | Some _ => true
  | None => false
  end.

(** The scope premises of [realized_env_model_restr] for [ds]. *)
Definition born_restr_ok univs retro (ds : global_declarations) : Type :=
  (forall c cb, declared_constant (mk_global_env univs ds retro) c cb ->
    wfm (declared_name (mk_global_env univs ds retro)) 0 cb.(cst_type) /\
    forall b, cb.(cst_body) = Some b -> wfm (declared_name (mk_global_env univs ds retro)) 0 b) ×
  (forall ind mdecl idecl, declared_inductive (mk_global_env univs ds retro) ind mdecl idecl ->
    ind_closed (declared_name (mk_global_env univs ds retro)) mdecl idecl ×
    tclosed (declared_name (mk_global_env univs ds retro)) #|mdecl.(ind_params)| (List.rev idecl.(ind_indices))).

Lemma born_fresh_of_declared_name univs retro e kn :
  declared_name (mk_global_env univs e retro) kn = false -> fresh_global kn e.
Proof.
  intros h. apply Forall_forall. intros [c d] hin ec. cbn in ec. subst c.
  have h' := declared_name_In (mk_global_env univs e retro) kn d hin. by rw h in h'.
Qed.

Lemma born_wf_cons_ext univs retro rest e kn d :
  fresh_global kn e ->
  extends (mk_global_env univs rest retro) (mk_global_env univs e retro) ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs ((kn, d) :: rest) retro) ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs e retro) ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs ((kn, d) :: e) retro).
Proof.
  intros fe ext [hu hd] wfe. depelim hd. destruct o as [f ud hud on].
  have wfd : wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs rest retro) := (hu, hd).
  pose proof (@weakening_on_global_decl pcuic_positivity_criterion PCUICWeakeningEnvTyp.comparison_positivity_stable _ _
    (lift_typing typing) _ _ _ kn d
    (weaken_env_prop_typing (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct))
    (weaken_arities_prop_typing (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)) wfd wfe ext on) as on'.
  destruct wfe as [hu' hd']. split; [exact hu'|]. constructor; [exact hd'|].
  constructor; [exact fe|exact hud|exact on'].
Qed.

Lemma born_restr_ok_cons univs retro rest kn d :
  born_restr_ok univs retro rest ->
  match d with
  | ConstantDecl cb => born_const_scopeb univs retro rest kn cb = true
  | InductiveDecl md => born_scopeb univs retro rest kn md = true
  end ->
  born_restr_ok univs retro ((kn, d) :: rest).
Proof.
  intros [hc hi] hs. set (S := mk_global_env univs ((kn, d) :: rest) retro).
  have himp : forall c, declared_name (mk_global_env univs rest retro) c -> declared_name S c.
  { intros c h. rw /declared_name /=. rw /declared_name in h. by rw h orb_true_r. }
  split.
  - intros c cb [e|h].
    + injection e as e1 e2. subst c d. move: hs. rw /born_const_scopeb. cbv zeta.
      case ht: (wfm _ 0 _); [|discriminate]. intros hb.
      split; [done|intros b eb; rw eb in hb; exact hb].
    + have [h1 h2] := hc c cb h.
      split; [exact (wfm_impl _ _ _ _ himp h1)|intros b hb; exact (wfm_impl _ _ _ _ himp (h2 b hb))].
  - intros ind mdecl idecl [hm hn]. destruct hm as [e|hm].
    + injection e as e1 e2. subst d. subst kn.
      split; [exact (mvp_closedb_spec _ _ _ _ hs hn)|exact (mvp_closedb_indices _ _ _ _ hs hn)].
    + have hdi : declared_inductive (mk_global_env univs rest retro) ind mdecl idecl by split.
      have [h1 h2] := hi _ _ _ hdi.
      split; [exact (ind_closed_impl _ _ _ _ himp h1)|exact (tclosed_impl _ _ _ _ himp h2)].
Qed.

Lemma born_fresh_top kn tg dt e :
  kn <> tg -> fresh_global kn e -> fresh_global kn ((tg, dt) :: e).
Proof. intros ne fe. constructor; [cbn; intros e'; exact (ne (eq_sym e'))|exact fe]. Qed.

Theorem mvp_env_okb_nbk_inv ncs univs retro decls {hup : mvp_up_sound univs.2} :
  retro = Retroknowledge.empty ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs decls retro) ->
  axiom_free (mk_global_env univs decls retro) ->
  forall e, mvp_env_okb_nbk_d ncs univs retro decls = Some e ->
  extends (mk_global_env univs decls retro) (mk_global_env univs e retro) ×
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs e retro) ×
  (forall x, In x decls -> In x e) ×
  born_restr_ok univs retro decls ×
  ∑ g : genv, realized_env_model (mk_global_env univs e retro) g.
Proof.
  intros hretro. induction decls as [|[kn d] rest IH]; intros wfs haf e hok.
  - cbn in hok. injection hok as <-. split; [apply extends_refl|]. split; [exact wfs|].
    split; [intros x []|]. split.
    + split; [intros c cb []|intros ind mdecl idecl [[] _]].
    + exists (genv_checked_n ncs []). destruct wfs as [[hu] hd].
      exact (nested_env_model_n ncs univs retro [] (hup := hup) hretro hu hd haf eq_refl).
  - have wfr := mvp_kk_wf_tail univs retro _ _ wfs.
    have [hafr hax] := mvp_kk_axf_tail univs retro _ _ haf.
    cbn [mvp_env_okb_nbk_d] in hok.
    destruct (mvp_env_okb_nbk_d ncs univs retro rest) as [e0|] eqn:he0; [|discriminate].
    have [ext0 [wfe0 [sub0 [ro0 [g R]]]]] := IH wfr hafr e0 eq_refl.
    case hdn: (declared_name (mk_global_env univs e0 retro) kn) in hok; [discriminate|].
    have fe := born_fresh_of_declared_name univs retro e0 kn hdn.
    have wfc := born_wf_cons_ext univs retro rest e0 kn d fe ext0 wfs wfe0.
    have extc := mvp_kk_ext_cons_same univs retro rest e0 kn d fe ext0.
    have subc : forall x, In x ((kn, d) :: rest) -> In x ((kn, d) :: e0).
    { intros x [<-|h]; [left; reflexivity|right; exact (sub0 x h)]. }
    destruct d as [cb|md].
    + case hs: (born_const_scopeb univs retro rest kn cb) in hok; [|discriminate].
      injection hok as <-.
      split; [exact extc|]. split; [exact wfc|]. split; [exact subc|].
      split; [exact (born_restr_ok_cons univs retro rest kn (ConstantDecl cb) ro0 hs)|].
      exists (mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)).
      exact (mvp_kkbx_model_const univs retro e0 kn cb g wfc hax R).
    + case hs: (born_scopeb univs retro rest kn md) in hok; [|discriminate].
      have ro := born_restr_ok_cons univs retro rest kn (InductiveDecl md) ro0 hs.
      case hn: (mvp_block_okb_nx ncs e0 kn md) in hok.
      * injection hok as <-.
        split; [exact extc|]. split; [exact wfc|]. split; [exact subc|]. split; [exact ro|].
        have wfc' := wfc. subst retro. destruct wfc' as [[hu] hd]. cbn in hd. depelim hd.
        exists (genv_step_nx ncs g e0 kn md).
        exact (nested_env_step_n ncs univs e0 kn md g (hup := hup) hu hd o R hn).
      * have ne : kn <> mvp_target_name e0 kn by (intros e'; exact (mvp_target_name_neq e0 kn (eq_sym e'))).
        have subt : forall dt, forall x, In x ((kn, InductiveDecl md) :: rest) ->
          In x ((kn, InductiveDecl md) :: (mvp_target_name e0 kn, dt) :: e0).
        { intros dt x [<-|h]; [left; reflexivity|right; right; exact (sub0 x h)]. }
        have extt : forall dt, extends (mk_global_env univs ((kn, InductiveDecl md) :: rest) retro)
          (mk_global_env univs ((kn, InductiveDecl md) :: (mvp_target_name e0 kn, dt) :: e0) retro).
        { intros dt. apply mvp_kk_ext_cons_same; [exact (born_fresh_top _ _ _ _ ne fe)|].
          exact (mvp_kk_ext_cons_fresh univs retro rest e0 _ ext0). }
        rw /born_fold_topk in hok.
        case h201: (born_fold_topk_r201 univs retro e0 kn md) in hok; last first.
        { case hb'': (born_step_b _ _ _ _ _ _ _ _ _ _ _) in hok; [|discriminate].
          injection hok as <-.
          have [wt [g' [R' _]]] := born_step_model (hpxs := mvp_px_sound_hkcusxwnoplcitbdergyaf) (ft := mvp_ft_nil)
            true true born_ftf born_ft2s born_Lff born_tus univs retro (hup := hup) kn md e0 g wfc R hb''.
          split; [exact (extt _)|]. split; [exact wt|]. split; [exact (subt _)|]. split; [exact ro|].
          exists g'. exact R'. }
        injection hok as ->. move: h201. rw /born_fold_topk_r201 => hok.
        case hb: (born_step_b _ _ _ _ _ _ _ _ _ _ _) in hok.
        { injection hok as <-.
          have [wt [g' [R' _]]] := born_step_model (hpxs := mvp_px_sound_hkcusxwnoplcitbdergyaf) (ft := mvp_ft_nil)
            true true born_ftf born_ft2f born_Lff born_tu univs retro (hup := hup) kn md e0 g wfc R hb.
          split; [exact (extt _)|]. split; [exact wt|]. split; [exact (subt _)|]. split; [exact ro|].
          exists g'. exact R'. }
        case hb': (born_step_b _ _ _ _ _ _ _ _ _ _ _) in hok; [|discriminate].
        injection hok as <-.
        have [wt [g' [R' _]]] := born_step_model (hpxs := mvp_px_sound_hkcusxwnoplcitbdergyaf) (ft := mvp_ft_nil)
          true true born_ftf born_ft2r born_Lff born_tur univs retro (hup := hup) kn md e0 g wfc R hb'.
        split; [exact (extt _)|]. split; [exact wt|]. split; [exact (subt _)|]. split; [exact ro|].
        exists g'. exact R'.
Qed.

Theorem mvp_env_okb_nbk_model ncs univs retro decls {hup : mvp_up_sound univs.2} :
  retro = Retroknowledge.empty ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs decls retro) ->
  axiom_free (mk_global_env univs decls retro) ->
  mvp_env_okb_nbk ncs (mk_global_env univs decls retro) = true ->
  ∑ g : genv, realized_env_model (mk_global_env univs decls retro) g.
Proof.
  intros hretro wfs haf. rw /mvp_env_okb_nbk /=.
  case he: (mvp_env_okb_nbk_d ncs univs retro decls) => [e|]; [|discriminate]. intros _.
  have [_ [_ [sub [[hc hi] [g R]]]]] := mvp_env_okb_nbk_inv ncs univs retro decls (hup := hup) hretro wfs haf e he.
  exists g. exact (realized_env_model_restr univs retro decls e g sub hc hi R).
Qed.

(** The run 151 wrapper, frozen; the wrapper tries the kept fold lazily after it. *)

Definition mvp_env_okb_nbx (ncs : list (term × NestedMvpNorm.mvp_nc)) (Σ : global_env) : bool :=
  if mvp_env_okb_nb ncs Σ then true else mvp_env_okb_nbk ncs Σ.

Lemma mvp_env_okb_nbx_of_nb ncs Σ : mvp_env_okb_nb ncs Σ = true -> mvp_env_okb_nbx ncs Σ = true.
Proof. by rw /mvp_env_okb_nbx => ->. Qed.

Lemma mvp_env_okb_nbx_of_k ncs Σ : mvp_env_okb_nbk ncs Σ = true -> mvp_env_okb_nbx ncs Σ = true.
Proof. rw /mvp_env_okb_nbx => ->. by case: mvp_env_okb_nb. Qed.

Theorem checked_consistency_gen_nbx (ncs : list (term × NestedMvpNorm.mvp_nc)) (Σ : global_env_ext) na s t
  {hup : mvp_up_sound (global_constraints Σ.1)} :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ ->
  axiom_free Σ.1 -> mvp_env_okb_nbx ncs Σ.1 = true ->
  Sort.is_propositional s = true ->
  @typing cf structural_guard_checker Σ [] t (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False.
Proof.
  intros hretro hwf haf hok hs ht. move: hok. rw /mvp_env_okb_nbx.
  case hnb: mvp_env_okb_nb => /= hk.
  - exact (checked_consistency_gen_nb ncs Σ na s t (hup := hup) hretro hwf haf hnb hs ht).
  - destruct Σ as [[univs decls retro] φ]; cbn in *.
    have [g R] := mvp_env_okb_nbk_model ncs univs retro decls (hup := hup) hretro (fst hwf) haf hk.
    exact (realized_consistency (mk_global_env univs decls retro, φ) _ R na s t hwf hs ht).
Qed.

End FoldK.

Definition checked_prop_consistency_nbx {orc : mvp_orc} ncs Σ {hup : mvp_up_sound (global_constraints Σ.1)}
  na t hretro hwf haf hok ht :=
  checked_consistency_gen_nbx (cf := prop_checker_flags) (orc := orc) ncs Σ (hup := hup) na sProp t hretro hwf haf hok eq_refl ht.
Definition checked_sprop_consistency_nbx {orc : mvp_orc} ncs Σ {hup : mvp_up_sound (global_constraints Σ.1)}
  na t hretro hwf haf hok ht :=
  checked_consistency_gen_nbx (cf := sprop_checker_flags) (orc := orc) ncs Σ (hup := hup) na sSProp t hretro hwf haf hok eq_refl ht.

End ModelNestedBornFoldK.
