(* Distributed under the terms of the MIT license. *)
(** * Run 123 (links L3, L5, first layer): the born step at the final
    acceptance, on the block the born compiler emits

    The born step of run 69 ([mvp_born_target_environment],
    NestedMvpBornBody.v) is stated for the OLD born compile
    ([mvp_bshare], [mvp_copies_T]) at the OLD acceptance
    ([mvp_born_okb_bsh]) and uses the old-chain checks [mvp_source_okb],
    [mvp_block_okb], [mvp_indexed_capb], [mvp_fields_okb],
    [mvp_order_capb], [mvp_copy_sorts_okb], [mvp_caps_okb],
    [mvp_deps_gokb].  The accepted table of run 122 is the one of
    [mvp_bshare_bixk_n3] and its block is [bsh_mt] of that record: the
    originals of [mvp_originals] and the copies [mvp_copies_T_bixk_n2].

    This file states the step for THAT block at the final acceptance
    [mvp_born_okb_final] (NestedMvpBornFinal.v):

    - [mvp_params_valid_min]: the parameters of the block are valid, from
      the well-formedness of the source alone (the proof of
      [mvp_born_params_valid] without its section hypotheses);
    - [mvp_born_origs_itargetb]: the half of [nested_mvp_itargetb] that
      speaks of the originals, as a boolean on the source block (it
      replaces [mvp_source_okb], [mvp_fields_okb], [mvp_deps_gokb] in the
      proof of [mvp_born_itargetb]); [mvp_born_final_itargetb]: the other
      half is a conjunct of the acceptance;
    - [mvp_born_final_bodies]: the body check of the emitted block, a
      NAMED PREMISE.  It is link L2 and it is NOT proved: the typing chain
      (NestedMvpCtorTyping.v, the [_lv15] / [_mtb] consumers) types the
      block of the old compile, whose copies carry the sorts of
      [mvp_cap_sort] / [mvp_copy_sorts_sh]; the emitted block carries
      those of [mvp_cap_sort_u] / [mvp_copy_sorts_sh_n2] (see the run 123
      block of NESTED_MODEL_HANDOFF.md);
    - [mvp_born_final_target_environment]: from the final acceptance, the
      originals boolean and the premise: the emitted block extends the
      environment, is supported and plain, and has the block shape.  No
      old-chain hypothesis is left;
    - [nested_target_step_born_final]: the same at the fresh name.

    Nothing here is wired into the gate. *)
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
Set Default Goal Selector "!".
Import PCUICEnvironment.

(** ** The parameters, from the source alone *)
Lemma mvp_params_valid_min {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body) :
  wf Σ0 -> fresh_global kn Σ0.(declarations) -> fresh_global target Σ0.(declarations) -> kn <> target ->
  on_inductive (lift_typing typing) (Σ0, md.(ind_universes)) kn md ->
  forallb is_assumption md.(ind_params) ->
  nested_binders_valid kn target [] (mvp_params md).
Proof.
  intros wfΣ0 fkn ftg ne onI hpa.
  apply nested_binders_valid_of. intros n bd hn. cbn.
  rw /mvp_params -map_rev nth_error_map in hn.
  destruct (nth_error (List.rev md.(ind_params)) n) as [d|] eqn:hd; [|discriminate]. injection hn as <-. cbn.
  have hcl := closed_ctx_rev_nth _ _ _ (mvp_params_closed Σ0 kn md wfΣ0 onI) hd.
  have hin : In d md.(ind_params) by (apply In_rev; exact (nth_error_In _ _ hd)).
  have hfix : nested_map_names (mvp_swap kn target) d.(decl_type) = d.(decl_type).
  { have e := mvp_params_fixed Σ0 kn target md wfΣ0 fkn ftg onI.
    clear -e hin. induction (ind_params md) as [|d' Γ IH]; [destruct hin|].
    cbn in e. injection e as e1 e2. destruct hin as [<-|hin]; [|exact (IH hin e2)].
    destruct d' as [na bo ty srt]; cbn in *. now injection e1. }
  move: hcl. rw /test_decl. destruct d as [na [bo|] ty srt]; cbn in *.
  - exfalso. move: (proj1 (forallb_forall _ _) hpa _ hin). discriminate.
  - move=> hcl. rw hcl /=. apply/andP; split.
    + apply (no_ind_occ_of_fixed (mvp_swap kn target)); [exact hfix|]. rw /mvp_swap eqb_refl. now intros ->.
    + apply (no_ind_occ_of_fixed (mvp_swap kn target)); [exact hfix|]. rw /mvp_swap.
      destruct (eqb_spec target kn) as [->|]; [congruence|]. rw eqb_refl. exact ne.
Qed.

Section FinalStep.
(** Two oracles.  [orc0] is the oracle under which the born table and its
    block are BUILT; [orc] is the one under which the acceptance is
    CHECKED.  They are independent: the table is data (the acceptance of
    [typing], tests-long/TypingAcceptance.v, is the acceptance under the
    certified table of a block built under the all-true oracle), and only
    the checking oracle will have to be sound.  The plain fold and the
    source-side functions ([mvp_originals], [mvp_compile],
    [mvp_mutualize_kk]) do not depend on any oracle. *)
(** [orc0] is declared BEFORE the instance [orc]: instance resolution takes
    the most recent hypothesis of type [mvp_orc], so every check below runs
    under [orc] and [orc0] occurs only where it is written. *)
Context (orc0 : mvp_orc).
Context {cf : checker_flags} {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.

(** The block of the born compiler. *)
Lemma mvp_bshare_bixk_n3_mt (sb : bool) (D : global_declarations) (kn target : kername) (md : mutual_inductive_body) :
  (mvp_bshare_bixk_n3 (orc := orc0) sb D kn target md).(bsh_mt) =
  nested_declaration_block target md.(ind_universes) (mvp_params md) (mvp_originals D kn target md)
    (mvp_bshare_bixk_n3 (orc := orc0) sb D kn target md).(bsh_cps).
Proof. rw /mvp_bshare_bixk_n3. cbn [bsh_mt bsh_cps]. by rw (mvp_share_origs D kn target md). Qed.

(** The recursive-argument shape of the originals, as a boolean on the
    source block: the first half of [nested_mvp_itargetb]. *)
Definition mvp_born_origs_itargetb (D : global_declarations) (kn target : kername) (md : mutual_inductive_body) : bool :=
  mvp_copies_recb_sh target md #|mvp_originals D kn target md| (mvp_originals D kn target md).

Lemma mvp_born_final_itargetb (sb : bool) (D : global_declarations) (kn target : kername) (md : mutual_inductive_body)
  (Lf : mvp_btab -> LevelSet.t) :
  let b := mvp_bshare_bixk_n3 (orc := orc0) sb D kn target md in
  mvp_born_origs_itargetb D kn target md -> mvp_born_okb_final sb D kn target md Lf b ->
  nested_mvp_itargetb target md.(ind_universes) (mvp_params md) (mvp_originals D kn target md) b.(bsh_cps).
Proof.
  intros b ho hok. rw /nested_mvp_itargetb forallb_app. apply/andP; split; [exact ho|].
  move: (mvp_born_okb_final_copy sb D kn target md Lf b hok).
  rw /mvp_copy_capb_lb_l => /andP [/andP [_ hr] _].
  move: hr. rw /b /mvp_bshare_bixk_n3. cbn [bsh_cps bsh_sh]. rw (mvp_share_origs D kn target md). exact.
Qed.

(** ** The named premise (link L2, open): the bodies of the emitted block
    pass [nested_body_check]. *)
Definition mvp_born_final_bodies {gc : GuardChecker} (sb : bool) (Σ0 : global_env)
  (kn target : kername) (md : mutual_inductive_body) : Type :=
  let b := mvp_bshare_bixk_n3 (orc := orc0) sb Σ0.(declarations) kn target md in
  Alli (nested_body_check (Σ0, md.(ind_universes)) kn target
          (nested_declaration_block target md.(ind_universes) (mvp_params md)
             (mvp_originals Σ0.(declarations) kn target md) b.(bsh_cps))
          #|mvp_originals Σ0.(declarations) kn target md| (mvp_params md)) 0
    (mvp_originals Σ0.(declarations) kn target md ++ b.(bsh_cps)).

(** ** The step *)
Theorem mvp_born_final_target_environment
  {gc : GuardChecker} {gcc : GuardCheckerCorrect}
  {pc : PositivityCriterion} (sb : bool) (Lf : mvp_btab -> LevelSet.t)
  univs retro rest kn target md :
  let Σ0 := mk_global_env univs rest retro in
  let b := mvp_bshare_bixk_n3 (orc := orc0) sb rest kn target md in
  let mt := b.(bsh_mt) in
  wf (positivity_criterion := pcuic_positivity_criterion) Σ0 -> accepts_production_positivity pc ->
  on_udecl univs md.(ind_universes) ->
  fresh_global kn rest -> fresh_global target rest -> kn <> target ->
  on_inductive (pc := pc) (lift_typing typing) (Σ0, md.(ind_universes)) kn md ->
  forallb is_assumption md.(ind_params) ->
  mvp_born_origs_itargetb rest kn target md ->
  mvp_born_okb_final sb rest kn target md Lf b ->
  mvp_born_final_bodies sb Σ0 kn target md ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs ((target, InductiveDecl mt) :: rest) retro) ×
  (on_inductive (pc := pcuic_positivity_criterion) (lift_typing typing) (Σ0, md.(ind_universes)) target mt ×
   (supported_decl target mt /\ plain_decl target mt) ×
   forall sel, iblock_shape mt sel).
Proof.
  intros Σ0 b mt wfp acc hud fkn ftg ne onI hpa ho hok hbodies.
  rw /mt /b (mvp_bshare_bixk_n3_mt sb rest kn target md).
  apply (nested_compiled_target_environment_unstaged univs retro rest kn target md.(ind_universes) (mvp_params md)
    (mvp_originals rest kn target md) (mvp_bshare_bixk_n3 (orc := orc0) sb rest kn target md).(bsh_cps));
    [exact wfp|exact ftg|exact hud|..].
  - exact (mvp_params_valid_min (pc := pc) Σ0 kn target md (wf_production_transfer acc Σ0 wfp) fkn ftg ne onI hpa).
  - exact (mvp_params_typed Σ0 kn md onI hpa).
  - exact hbodies.
  - exact (mvp_born_final_itargetb sb rest kn target md Lf ho hok).
Qed.

(** The same at the fresh target name (as [nested_target_step_born_env]). *)
Theorem nested_target_step_born_final {pc : PositivityCriterion}
  (sb : bool) (Lf : mvp_btab -> LevelSet.t) univs retro rest kn md :
  let Σ0 := mk_global_env univs rest retro in
  let tg := mvp_target_name rest kn in
  let b := mvp_bshare_bixk_n3 (orc := orc0) sb rest kn tg md in
  let mt := b.(bsh_mt) in
  wf (positivity_criterion := pcuic_positivity_criterion) Σ0 -> accepts_production_positivity pc ->
  on_udecl univs md.(ind_universes) ->
  fresh_global kn rest ->
  on_inductive (pc := pc) (lift_typing typing) (Σ0, md.(ind_universes)) kn md ->
  forallb is_assumption md.(ind_params) ->
  mvp_born_origs_itargetb rest kn tg md ->
  mvp_born_okb_final sb rest kn tg md Lf b ->
  mvp_born_final_bodies sb Σ0 kn tg md ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro) ×
  (on_inductive (pc := pcuic_positivity_criterion) (lift_typing typing) (Σ0, md.(ind_universes)) tg mt ×
   (supported_decl tg mt /\ plain_decl tg mt) ×
   (forall sel, iblock_shape mt sel)).
Proof.
  intros Σ0 tg b mt wfr acc hud fkn onI hpa ho hok hbodies.
  have ftg : fresh_global tg rest := mvp_target_name_fresh rest kn.
  have ne : kn <> tg by (intros e; exact (mvp_target_name_neq rest kn (eq_sym e))).
  exact (mvp_born_final_target_environment (gcc := structural_guard_checker_correct) sb Lf
    univs retro rest kn tg md wfr acc hud fkn ftg ne onI hpa ho hok hbodies).
Qed.

End FinalStep.
