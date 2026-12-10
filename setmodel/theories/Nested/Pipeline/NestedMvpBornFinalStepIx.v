(* Distributed under the terms of the MIT license. *)
(** * Run 134 (T1, layer 1): the born step for ANY share whose block is
    built from its own originals, and its instance at the G2 share

    [nested_target_step_born_final] (NestedMvpBornFinalStep.v) is stated
    at the old share [mvp_bshare_bixk_n3], whose originals are
    [mvp_originals].  The G2 share [mvp_bshare_bixk_n3_ix]
    (NestedMvpShareIx.v) has its own originals [msh_origs] (the
    constructors differ, the heads are the same).  Here:
    - [mvp_born_origs_itargetb_g] / [mvp_born_final_bodies_g]: the
      originals boolean and the body premise for an arbitrary list of
      originals and copies;
    - [mvp_born_final_itargetb_g], [mvp_born_final_target_environment_g],
      [nested_target_step_born_final_g]: the step for an arbitrary share
      [b] with [bsh_mt b = block (msh_origs b) (bsh_cps b)];
    - the [_ix] instances at [mvp_bshare_bixk_n3_ix], where that equation
      is definitional;
    - [mvp_born_final_bodies_g_old] / [mvp_born_origs_itargetb_g_old]:
      at the old share the generic premises ARE the old ones (the old step
      is the special case).
    Additive; nothing here is wired into the gate. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification PCUICPositivityDefault PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICUnivSubstitutionConv PCUICInductiveRenaming.
From MetaRocq.SafeChecker Require Import PCUICStructuralGuardCorrect.
From MetaRocq.SetModel Require Import SupportedNestedSpec
  NestedMutualDeclarations NestedMutualSyntax NestedMutualChecking
  NestedMvpCompile NestedMvpCvLead NestedMvpTarget NestedMvpInfer NestedMvpIContainer
  NestedMvpCtorTyping NestedMvpShare NestedMvpBorn NestedMvpBornChecks NestedMvpConv
  NestedMvpBornIxC NestedMvpBornIxW NestedMvpBornBeta2 NestedMvpBornNu NestedMvpShareChecks NestedMvpBornChecksN3
  NestedMvpBornLevels NestedMvpBornIxAll NestedMvpBetaChain NestedMvpBornSortEq NestedMvpBornUp
  NestedMvpArgsMt NestedMvpArgUp NestedMvpArgSOpen NestedMvpArgSOpenZ NestedMvpBornN5
  NestedMvpRechainD NestedMvpRechainTyping NestedMvpArgSOpenZ11 NestedMvpSrcArity NestedMvpArgSOpenZ12
  NestedMvpBornN12 NestedMvpArgSOpenZ13 NestedMvpBornN14 NestedMvpArgSOpenZ14 NestedMvpArgSOpenD15 NestedMvpBornGxS NestedMvpConvRup NestedMvpBornGx NestedMvpILead
  NestedMvpBornTyping NestedMvpBornIdx NestedMvpBornCtor NestedMvpBornOld NestedMvpBornLx NestedMvpBornKeyS NestedMvpLateG NestedMvpBornLeadGx NestedMvpInferP NestedMvpBornLp NestedMvpConvRup2 NestedMvpBornL10 NestedMvpBetaMt NestedMvpBornMt NestedMvpConvD10 NestedMvpBornL11
  NestedMvpBornFields NestedMvpBornMtB NestedMvpBornLeadGx2.
Import MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping MetaRocq.SetModel.Nested.Pipeline.NestedMvpSrcArity.NestedMvpCopyArity MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornGxS.NestedMvpBornN15.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornN14.NestedMvpBornN13 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.NestedMvpBornLeadX MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornMtB.NestedMvpBornCtorB.
From MetaRocq.SetModel Require Import NestedMvpBodyCheck NestedSupportedTarget ModelNestedBlockRealization NestedMvpBornBody ModelNestedGenv.
From MetaRocq.SetModel Require Import NestedMutualChecking NestedStagedTyping NestedInductiveRenaming NestedMvpTyping
  NestedMvpNorm NestedMvpNormPass NestedMvpNctConv NestedMvpXOracle
  NestedMvpBetaX NestedMvpXOracleS NestedMvpBornL12 NestedMvpBornL15 NestedMvpBornFinal.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpXOracleS.NestedMvpXOracleSTyp.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.SetModel Require Import NestedMvpBornFinalStep NestedMvpShareIx.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Definition mvp_born_origs_itargetb_g (target : kername) (md : mutual_inductive_body) (origs : list nested_body_view) : bool :=
  mvp_copies_recb_sh target md #|origs| origs.

Definition mvp_born_final_bodies_g {cf : checker_flags} {gc : GuardChecker} (Σ0 : global_env)
  (kn target : kername) (md : mutual_inductive_body) (origs cps : list nested_body_view) : Type :=
  Alli (nested_body_check (Σ0, md.(ind_universes)) kn target
          (nested_declaration_block target md.(ind_universes) (mvp_params md) origs cps)
          #|origs| (mvp_params md)) 0 (origs ++ cps).

Section FinalStepG.
Context (orc0 : mvp_orc).
Context {cf : checker_flags} {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.

Definition mvp_bsh_own (md : mutual_inductive_body) (target : kername) (b : mvp_bshared) : Prop :=
  b.(bsh_mt) = nested_declaration_block target md.(ind_universes) (mvp_params md) b.(bsh_sh).(msh_origs) b.(bsh_cps).

Lemma mvp_born_final_itargetb_g (sb : bool) (D : global_declarations) (kn target : kername) (md : mutual_inductive_body)
  (Lf : mvp_btab -> LevelSet.t) (b : mvp_bshared) :
  mvp_born_origs_itargetb_g target md b.(bsh_sh).(msh_origs) -> mvp_born_okb_final sb D kn target md Lf b ->
  nested_mvp_itargetb target md.(ind_universes) (mvp_params md) b.(bsh_sh).(msh_origs) b.(bsh_cps).
Proof.
  intros ho hok. rw /nested_mvp_itargetb forallb_app. apply/andP; split; [exact ho|].
  move: (mvp_born_okb_final_copy sb D kn target md Lf b hok).
  rw /mvp_copy_capb_lb_l => /andP [/andP [_ hr] _]. exact hr.
Qed.

Theorem mvp_born_final_target_environment_g
  {gc : GuardChecker} {gcc : GuardCheckerCorrect}
  {pc : PositivityCriterion} (sb : bool) (Lf : mvp_btab -> LevelSet.t)
  univs retro rest kn target md (b : mvp_bshared) :
  let Σ0 := mk_global_env univs rest retro in
  let mt := b.(bsh_mt) in
  mvp_bsh_own md target b ->
  wf (positivity_criterion := pcuic_positivity_criterion) Σ0 -> accepts_production_positivity pc ->
  on_udecl univs md.(ind_universes) ->
  fresh_global kn rest -> fresh_global target rest -> kn <> target ->
  on_inductive (pc := pc) (lift_typing typing) (Σ0, md.(ind_universes)) kn md ->
  forallb is_assumption md.(ind_params) ->
  mvp_born_origs_itargetb_g target md b.(bsh_sh).(msh_origs) ->
  mvp_born_okb_final sb rest kn target md Lf b ->
  mvp_born_final_bodies_g Σ0 kn target md b.(bsh_sh).(msh_origs) b.(bsh_cps) ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs ((target, InductiveDecl mt) :: rest) retro) ×
  (on_inductive (pc := pcuic_positivity_criterion) (lift_typing typing) (Σ0, md.(ind_universes)) target mt ×
   (supported_decl target mt /\ plain_decl target mt) ×
   forall sel, iblock_shape mt sel).
Proof.
  intros Σ0 mt emt wfp acc hud fkn ftg ne onI hpa ho hok hbodies.
  rw /mt emt.
  apply (nested_compiled_target_environment_unstaged univs retro rest kn target md.(ind_universes) (mvp_params md)
    b.(bsh_sh).(msh_origs) b.(bsh_cps)); [exact wfp|exact ftg|exact hud|..].
  - exact (mvp_params_valid_min (pc := pc) Σ0 kn target md (wf_production_transfer acc Σ0 wfp) fkn ftg ne onI hpa).
  - exact (mvp_params_typed Σ0 kn md onI hpa).
  - exact hbodies.
  - exact (mvp_born_final_itargetb_g sb rest kn target md Lf b ho hok).
Qed.

Theorem nested_target_step_born_final_g {pc : PositivityCriterion}
  (sb : bool) (Lf : mvp_btab -> LevelSet.t) univs retro rest kn md (bf : kername -> mvp_bshared) :
  let Σ0 := mk_global_env univs rest retro in
  let tg := mvp_target_name rest kn in
  let b := bf tg in
  let mt := b.(bsh_mt) in
  mvp_bsh_own md tg b ->
  wf (positivity_criterion := pcuic_positivity_criterion) Σ0 -> accepts_production_positivity pc ->
  on_udecl univs md.(ind_universes) ->
  fresh_global kn rest ->
  on_inductive (pc := pc) (lift_typing typing) (Σ0, md.(ind_universes)) kn md ->
  forallb is_assumption md.(ind_params) ->
  mvp_born_origs_itargetb_g tg md b.(bsh_sh).(msh_origs) ->
  mvp_born_okb_final sb rest kn tg md Lf b ->
  mvp_born_final_bodies_g Σ0 kn tg md b.(bsh_sh).(msh_origs) b.(bsh_cps) ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro) ×
  (on_inductive (pc := pcuic_positivity_criterion) (lift_typing typing) (Σ0, md.(ind_universes)) tg mt ×
   (supported_decl tg mt /\ plain_decl tg mt) ×
   (forall sel, iblock_shape mt sel)).
Proof.
  intros Σ0 tg b mt emt wfr acc hud fkn onI hpa ho hok hbodies.
  have ftg : fresh_global tg rest := mvp_target_name_fresh rest kn.
  have ne : kn <> tg by (intros e; exact (mvp_target_name_neq rest kn (eq_sym e))).
  exact (mvp_born_final_target_environment_g (gcc := structural_guard_checker_correct) sb Lf
    univs retro rest kn tg md b emt wfr acc hud fkn ftg ne onI hpa ho hok hbodies).
Qed.

(** ** The G2 share *)
Lemma mvp_bshare_bixk_n3_ix_own (sb : bool) (D : global_declarations) (kn target : kername) (md : mutual_inductive_body) :
  mvp_bsh_own md target (mvp_bshare_bixk_n3_ix (orc := orc0) sb D kn target md).
Proof. reflexivity. Qed.

Theorem nested_target_step_born_final_ix {pc : PositivityCriterion}
  (sb : bool) (Lf : mvp_btab -> LevelSet.t) univs retro rest kn md :
  let Σ0 := mk_global_env univs rest retro in
  let tg := mvp_target_name rest kn in
  let b := mvp_bshare_bixk_n3_ix (orc := orc0) sb rest kn tg md in
  let mt := b.(bsh_mt) in
  wf (positivity_criterion := pcuic_positivity_criterion) Σ0 -> accepts_production_positivity pc ->
  on_udecl univs md.(ind_universes) ->
  fresh_global kn rest ->
  on_inductive (pc := pc) (lift_typing typing) (Σ0, md.(ind_universes)) kn md ->
  forallb is_assumption md.(ind_params) ->
  mvp_born_origs_itargetb_g tg md b.(bsh_sh).(msh_origs) ->
  mvp_born_okb_final sb rest kn tg md Lf b ->
  mvp_born_final_bodies_g Σ0 kn tg md b.(bsh_sh).(msh_origs) b.(bsh_cps) ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro) ×
  (on_inductive (pc := pcuic_positivity_criterion) (lift_typing typing) (Σ0, md.(ind_universes)) tg mt ×
   (supported_decl tg mt /\ plain_decl tg mt) ×
   (forall sel, iblock_shape mt sel)).
Proof.
  intros Σ0 tg b mt.
  exact (nested_target_step_born_final_g sb Lf univs retro rest kn md
    (fun tg => mvp_bshare_bixk_n3_ix (orc := orc0) sb rest kn tg md) (mvp_bshare_bixk_n3_ix_own sb rest kn tg md)).
Qed.

(** ** The old share: the generic premises are the old ones *)
Lemma mvp_bshare_bixk_n3_own (sb : bool) (D : global_declarations) (kn target : kername) (md : mutual_inductive_body) :
  mvp_bsh_own md target (mvp_bshare_bixk_n3 (orc := orc0) sb D kn target md).
Proof.
  rw /mvp_bsh_own (mvp_bshare_bixk_n3_mt orc0 sb D kn target md) /mvp_bshare_bixk_n3. cbn [bsh_sh].
  by rw (mvp_share_origs D kn target md).
Qed.

Lemma mvp_born_origs_itargetb_g_old (sb : bool) (D : global_declarations) (kn target : kername) (md : mutual_inductive_body) :
  mvp_born_origs_itargetb_g target md (mvp_bshare_bixk_n3 (orc := orc0) sb D kn target md).(bsh_sh).(msh_origs) =
  mvp_born_origs_itargetb D kn target md.
Proof. rw /mvp_bshare_bixk_n3. cbn [bsh_sh]. by rw (mvp_share_origs D kn target md). Qed.

Lemma mvp_born_final_bodies_g_old {gc : GuardChecker} (sb : bool) (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body) :
  mvp_born_final_bodies orc0 sb Σ0 kn target md ->
  mvp_born_final_bodies_g Σ0 kn target md
    (mvp_bshare_bixk_n3 (orc := orc0) sb Σ0.(declarations) kn target md).(bsh_sh).(msh_origs)
    (mvp_bshare_bixk_n3 (orc := orc0) sb Σ0.(declarations) kn target md).(bsh_cps).
Proof.
  rw /mvp_born_final_bodies /mvp_born_final_bodies_g. cbv zeta.
  have -> : (mvp_bshare_bixk_n3 (orc := orc0) sb Σ0.(declarations) kn target md).(bsh_sh).(msh_origs) =
    mvp_originals Σ0.(declarations) kn target md.
  { rw /mvp_bshare_bixk_n3. cbn [bsh_sh]. exact (mvp_share_origs _ kn target md). }
  exact.
Qed.

End FinalStepG.
