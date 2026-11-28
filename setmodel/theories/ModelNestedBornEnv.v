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
From MetaRocq.SetModel Require Import NestedMvpMutualizeKKeptP NestedMvpMutualizePos ModelNestedGenv ModelNestedKKBorn NestedMvpNpOnInd ModelNestedBornWf.
Set Default Goal Selector "!".

(** * Run 147 (L8): the born arm of the environment checker

    An environment [(kn, md) :: base] whose prefix [base] is accepted by
    the gate [mvp_env_okb_n] and whose newest block is a container that
    the born route accepts (the fold of [mvp_mutualize_kkbx] at
    [cs := [kn]], with no replaced block below it).  The born certificate
    is [born_wfbt] at a table function [tu] given as a parameter: the
    soundness holds for any table that passes the decidable checks.  The
    conclusion is a model of the born top [(kn, md) :: (tg, mt) :: base],
    an extension of the environment, which gives consistency by weakening.
    New content only. *)

Module ModelNestedBornEnv (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornWf.ModelNestedBornWf Z C.
Import FX FX.BX FX.BX.BF FX.BX.BF.KE FX.BX.BF.KE.KM FX.BX.BF.KE.KM.E FX.BX.BF.KE.KM.E.L.

(** Inserting a fresh declaration under the newest one is an extension. *)
Lemma born_top_extends univs retro base kn dc tg dt :
  kn <> tg ->
  extends (mk_global_env univs ((kn, dc) :: base) retro) (mk_global_env univs ((kn, dc) :: (tg, dt) :: base) retro).
Proof.
  intros ne. have [h1 _ h3] := extends_refl (mk_global_env univs ((kn, dc) :: base) retro).
  split; [exact h1| |exact h3].
  intros c. rewrite /lookup_envs /=.
  destruct (c == kn) eqn:hk; destruct (c == tg) eqn:ht.
  - exfalso. apply ne. apply eqb_eq in hk. apply eqb_eq in ht. subst. reflexivity.
  - by exists [].
  - by exists [dt].
  - by exists [].
Qed.

Section BornEnv.
Context {orc : mvp_orc} {hxf : mvp_hxf} {cf : checker_flags} {hpxs : mvp_px_sound hxf} {ft : mvp_ftab}.
Context (ncs : list (term × NestedMvpNorm.mvp_nc)) (sb wd : bool)
  (ftf : global_declarations -> kername -> kername -> mutual_inductive_body -> mvp_ftab)
  (ft2f : global_declarations -> kername -> kername -> mutual_inductive_body -> mvp_ftab2)
  (Lff : global_declarations -> kername -> mutual_inductive_body -> mutual_inductive_body -> mvp_btab -> LevelSet.t)
  (tu : global_declarations -> kername -> mutual_inductive_body -> mvp_btab).
Context (univs : ContextSet.t) (retro : Retroknowledge.t).
Context {hup : mvp_up_sound univs.2}.

(** The certificate arguments, read off the step (as in Probe146a). *)
Definition born_arm_certb (d' : global_declarations) (kn : kername) (md' : mutual_inductive_body) : bool :=
  match mvp_born_pre_env_upa d' kn md' with
  | Some X =>
    let md2 := mvp_np_md X in
    let tg := mvp_target_name d' kn in
    let B := mvp_kkbx_bshare (orc := orc) sb ftf ft2f d' kn md2 in
    let T := tu d' kn md2 in
    let Lv := Lff d' kn md' md2 B.(bsh_T) in
    let R := mvp_brank d' tg #|md2.(ind_bodies)| B.(bsh_mt) T in
    let rdf := fun k q tc => mvp_born_red_b2 (orc := orc) (ft := ftf d' kn tg md2) (ft2 := ft2f d' kn tg md2) d' tg sb k q tc in
    match mvp_bkeys T with
    | [] => false
    | dk :: _ =>
      born_wfbt sb ftf ft2f Lff univs retro (Some tu) true true d' kn md' (Some Lv) Lv rdf dk
        (fun n => mvp_brk R (nth n (mvp_bkeys T) dk))
    end
  | None => false
  end.

(** Run 151: the born step on one block over a base (the gate half and
    the certificate), without a check of the base. *)
Definition born_step_b (base : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  if mvp_kkbx_born_okb (orc := orc) (cf := cf) sb wd ftf ft2f Lff univs retro base kn md then
    born_arm_certb base kn md
  else false.

(** The born arm, lazily. *)
Definition born_arm_b (decls : global_declarations) : bool :=
  match decls with
  | (kn, InductiveDecl md) :: base =>
    if mvp_env_okb_n ncs base then born_step_b base kn md else false
  | _ => false
  end.

#[local] Instance born_env_true_pst : @PositivityStable mvp_true_pc.
Proof. constructor; intros; exact tt. Qed.
#[local] Instance born_env_true_npos : MvpNpPos mvp_true_pc := fun _ _ _ _ _ _ => tt.

(** L8 (run 151: over any model [g] of the base): the born top of a
    block accepted by the born step is well formed (at [mvp_true_pc]) and
    has a model.  The top is the source block itself (no renaming: the
    base has no replaced block), so its well-formedness is that of the
    source ([mvp_kkbx_born_core] directly, without the kept check of the
    fold, which does not apply to a replaced block). *)
Theorem born_step_model kn md base (g : genv) :
  let decls := (kn, InductiveDecl md) :: base in
  let tg := mvp_target_name base kn in
  let mt := mvp_kkbx_block (orc := orc) sb ftf ft2f base kn md in
  let top := (kn, InductiveDecl md) :: (tg, InductiveDecl mt) :: base in
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs decls retro) ->
  realized_env_model (mk_global_env univs base retro) g ->
  born_step_b base kn md = true ->
  wf (positivity_criterion := mvp_true_pc) (mk_global_env univs top retro) ×
  ∑ g : genv, realized_env_model (mk_global_env univs top retro) g.
Proof.
  intros decls tg mt top wfs Rb. rewrite /born_step_b.
  case hgate: (mvp_kkbx_born_okb (orc := orc) (cf := cf) sb wd ftf ft2f Lff univs retro base kn md); [|discriminate].
  rewrite /born_arm_certb.
  case hX: (mvp_born_pre_env_upa base kn md) => [X|]; [|discriminate].
  cbv zeta. case: (mvp_bkeys _) => [|dk ks]; [discriminate|]. intros hb.
  have c := born_kkbx_cert_bt (hup := hup) (hpxs := hpxs) sb wd ftf ft2f Lff univs retro (ft := ft) (Some tu) true true
    base kn md _ _ _ _ _ hgate hb wfs.
  have wfb := mvp_kk_wf_tail univs retro _ _ wfs.
  have wT : wf (positivity_criterion := mvp_true_pc) (mk_global_env univs decls retro)
    := wf_production_transfer mvp_true_pc_accepts _ wfs.
  have [wft [g' Rg']] := mvp_kkbx_born_core (orc := orc) (ft := ft) (hxf := hxf) (cf := cf) sb wd ftf ft2f Lff
    (pcd := mvp_true_pc) (pstd := born_env_true_pst) (hnposd := born_env_true_npos) (hpxs := hpxs) (hup := hup)
    univs retro base kn md _ wfb wT Rb hgate c.
  have ne : kn <> tg by (intros e'; exact (mvp_target_name_neq base kn (eq_sym e'))).
  split.
  - exact (mvp_kkb_top_wf (pc := mvp_true_pc) (pst := born_env_true_pst) univs retro base kn _ tg _ ne wT
      (wf_production_transfer mvp_true_pc_accepts _ wft)).
  - exists g'. exact Rg'.
Qed.

(** L8: the born arm (the base accepted by [mvp_env_okb_n]). *)
Theorem born_arm_model kn md base :
  let decls := (kn, InductiveDecl md) :: base in
  let tg := mvp_target_name base kn in
  let mt := mvp_kkbx_block (orc := orc) sb ftf ft2f base kn md in
  let top := (kn, InductiveDecl md) :: (tg, InductiveDecl mt) :: base in
  retro = Retroknowledge.empty ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs decls retro) ->
  axiom_free (mk_global_env univs decls retro) ->
  born_arm_b decls = true ->
  wf (positivity_criterion := mvp_true_pc) (mk_global_env univs top retro) ×
  ∑ g : genv, realized_env_model (mk_global_env univs top retro) g.
Proof.
  intros decls tg mt top hretro wfs haf. rewrite /decls /born_arm_b.
  case hokb: (mvp_env_okb_n ncs base); [|discriminate]. intros hb.
  have wfb := mvp_kk_wf_tail univs retro _ _ wfs.
  have [hafb _] := mvp_kk_axf_tail univs retro _ _ haf.
  have Rb : realized_env_model (mk_global_env univs base retro) (genv_checked_n ncs base).
  { destruct wfb as [[hu] hd]. exact (nested_env_model_n ncs univs retro base (hup := hup) hretro hu hd hafb hokb). }
  exact (born_step_model kn md base _ wfs Rb hb).
Qed.

(** Consistency, in the shape of [checked_consistency_gen_n]: typing in
    the source environment is weakened to the born top, whose model gives
    the contradiction (the proof of [realized_consistency], with the
    well-formedness witness taken from the source). *)
Theorem born_arm_consistency decls φ na s t :
  retro = Retroknowledge.empty ->
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker
    (mk_global_env univs decls retro, φ) ->
  axiom_free (mk_global_env univs decls retro) -> born_arm_b decls = true ->
  Sort.is_propositional s = true ->
  @typing cf structural_guard_checker (mk_global_env univs decls retro, φ) [] t
    (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False.
Proof.
  intros hr [wfs legal] haf hb propositional typed.
  destruct decls as [|[kn [cb|md]] base]; try discriminate.
  have [wfT [g Rg]] := born_arm_model kn md base hr wfs haf hb.
  have typed' := weakening_env_typing (positivity_criterion := mvp_true_pc) _ _ _ _ typed _ wfT
    (born_top_extends univs retro base kn _ _ _ (fun e => mvp_target_name_neq base kn (eq_sym e))).
  specialize (typed' PCUICStructuralGuardCorrect.structural_guard_checker_correct). cbn in typed'.
  destruct (realized_sound_in _ g φ _ Rg wfs eq_refl) as [sound conversion].
  destruct (sound [] _ _ typed') as [_ [semantic]].
  destruct legal as [[_ [_ [v valid]]]].
  have member := semantic v (fun _ => ∅) valid ttS. cbn in member. rewrite propositional in member.
  assert (empty_sort : ∅ ∈ interp_sort v s).
  { rewrite interp_sort_prop; [exact propositional|]. apply empty_in_power. }
  have contradiction := propPi_app _ _ _ ∅ member empty_sort. cbn in contradiction.
  destruct (ZFinempty _ contradiction).
Qed.

End BornEnv.
End ModelNestedBornEnv.
