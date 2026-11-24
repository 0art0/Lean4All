(** * Soundness of the weak head step under an oracle: assembly

    docs/nat-whnf-rule.md, section 9. [whnf_step_oracle_sound_modulo] proves
    the statement [whnf_step_oracle_sound_statement] from four premises that
    are NOT proved: the unfolding of a fixpoint at a constructor
    ([fix_heads_sound]), the two quotient rules ([quot_heads_sound]), the
    projection step ([proj_step_sound]) and the case step
    ([case_step_sound]). The variable, constant, let, literal and
    application cases, with beta under lifts, are proved. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.UntypedSafeChecker Require Import UntypedSource.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAlphaAdmissible
  PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICConversionBoundary PCUICWfUniverses
  PCUICTelescopeWf.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalSound PCUICComputationalNormalSound PCUICNormalForms PCUICComputationalNormalComparison.
From MetaRocq.PCUIC.Syntax Require Import PCUICOnFreeVars.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp PCUICContextConversionTyp.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateNatLiteralComparison.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionSimulations TemplateConversionSplitNeutrals TemplateConversionTwoContexts.
From MetaRocq.Utils Require Import PartialFixpoint.
From MetaRocq.SafeChecker Require Import PCUICConversionCongruence TemplateConversionFoundations.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph UntypedRelevance
  UntypedConversionSoundness UntypedRecordSoundness UntypedNeutralSoundness UntypedCaseSoundness
  UntypedSpineNormal.
From Partial Require Import Util Partial PFix.
From MetaRocq.SafeChecker Require TemplateConversionSplitTypes TemplateConversionVerdicts.
From MetaRocq.PCUIC Require PCUICConversionChain PCUICChainCollapse PCUICAnnotatedTypingUnique.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComparisonInduction PCUICProductChains.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Typing Require PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require PCUICQuotReductRetyping PCUICErasureNormalDeterminism.
From MetaRocq.PCUIC Require PCUICLiftTower.
Import TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSyntactic.
From MetaRocq.PCUIC.Conversion Require PCUICTowerNormal PCUICComputationalNormalCertification.
From MetaRocq.SafeChecker Require TemplateConversionVerdicts.

From MetaRocq.UntypedSafeChecker Require Import OracleWhnfStatement.

(** * Soundness of a weak head answer under an oracle: applications

    docs/nat-whnf-rule.md, section 9.3. The head atom of a Template spine is
    replaced by the oracle's answer through the application nodes and the
    lifts of its source ([spine_head]); a lambda at the head of the answer
    contracts with the first argument ([beta_spine]). *)
From MetaRocq.UntypedSafeChecker Require Import OracleWhnfAtoms.
From MetaRocq.PCUIC.Conversion Require PCUICErasureNormalDeterminism.
From MetaRocq.UntypedSafeChecker Require UntypedConversionStepSoundness.

From MetaRocq.UntypedSafeChecker Require Import OracleWhnfApp.

Section Assembly.
Context {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_universes Σ).

Definition proj_step_sound : Prop :=
 forall Γ pr c r w t, typed_relevant (Σ := Σ) Γ t -> trans t = Ast.tProj pr c ->
 oracle_run (Σ := Σ) (TemplatePartial.whnf_step declarations universes (trans_local Γ) (Ast.tProj pr c)) r ->
 r = Some w -> reaches (Σ := Σ) Γ t w.

Definition case_step_sound : Prop :=
 forall Γ ci p c brs r w t, typed_relevant (Σ := Σ) Γ t -> trans t = Ast.tCase ci p c brs ->
 oracle_run (Σ := Σ) (TemplatePartial.whnf_step declarations universes (trans_local Γ) (Ast.tCase ci p c brs)) r ->
 r = Some w -> reaches (Σ := Σ) Γ t w.

Lemma trans_not_cast t : forall a b c, trans t <> Ast.tCast a b c.
Proof.
 induction t; intros a b c; cbn; try discriminate; eauto.
 - match goal with |- context [match trans ?f with _ => _ end] => destruct (trans f) end; discriminate.
 - destruct args; discriminate.
 - destruct args; discriminate.
 - destruct prim as [? []]; discriminate.
Qed.

Theorem whnf_step_oracle_sound_modulo :
 fix_heads_sound (Σ := Σ) (declarations := declarations) -> quot_heads_sound (Σ := Σ) (declarations := declarations) ->
 proj_step_sound -> case_step_sound ->
 whnf_step_oracle_sound_statement (Σ := Σ) (declarations := declarations).
Proof.
 intros fixes quots projs cases Γ' t' r execution. split.
 - apply whnf_sound_of_reaches. intros Γ t A s w -> e typed sorted relevant er.
   assert (rel : typed_relevant (Σ := Σ) Γ t) by (exists A, s; repeat split; assumption).
   symmetry in e. destruct t'.
   all: try (eapply step_same; eassumption).
   all: first [eapply step_rel; eassumption | eapply step_const; eassumption | eapply step_let; eassumption
     | eapply step_nat; eassumption | eapply step_app; eassumption | eapply projs; eassumption
     | eapply cases; eassumption | idtac].
   exfalso. exact (trans_not_cast t _ _ _ e).
 - destruct t'; try exact I; cbn [whnf_stable]; intros w ->.
   all: cbn [TemplatePartial.whnf_step] in execution; apply oracle_run_ret_inv in execution.
   all: injection execution as <-; reflexivity.
Qed.

End Assembly.
