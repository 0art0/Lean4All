(* Distributed under the terms of the MIT license. *)
(** Conversion-aware bounded residual evaluation for arithmetic islands.
    At zero work it returns the original term, never a fabricated head.
    It has no native replay hook: residuals are not mixed with the existing
    fuel-insensitive evaluator cache. Existing evaluator/clients are unchanged. *)
(** * The fuelled weak head evaluator of the oracle

    docs/nat-whnf-rule.md, sections 8.1 and 9. Nothing is left as a premise
    here: the soundness of the weak head step under an oracle is
    [OracleWhnfSoundness.whnf_step_oracle_sound], and [evaluator_sound]
    below holds at every fuel for any sound rule. The description of the
    evaluator follows the imports. *)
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

From MetaRocq.SafeChecker Require Import TemplateConversionDeltaFreeSoundness TemplateConversionEnvironmentModel
 TemplateConversionSimulations.
From MetaRocq.SafeChecker Require TemplateConversionDeltaFreeApplications TemplateConversionDeltaFreeCaseSoundness
 TemplateConversionDeltaFreeQuotSoundness TemplateConversionDeltaFreeConstantSoundness TemplateConversionDeltaFreeSteps.
From Equations.Prop Require Import DepElim.
Import TemplateDeltaFreeSource.

From MetaRocq.UntypedSafeChecker Require Import OracleWhnfSoundness.

From MetaRocq.UntypedSafeChecker Require Import OracleWhnfEvaluator.
Section Evaluator.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison)
 (keep : kername -> bool)
 (rule : (Ast.Env.context -> Ast.term -> option Ast.term) -> Ast.Env.context -> Ast.term -> rule_answer).

Fixpoint residual_evaluator (fuel : nat) (Γ : Ast.Env.context) (t : Ast.term) : option Ast.term :=
 match fuel with
 | 0 => Some t
 | S fuel =>
   if keep_term keep t then Some t else
   match interpret (oracle_reply (residual_evaluator fuel)) (TemplatePartial.whnf_step declarations universes Γ t) with
   | Some (Some w) =>
     match w with
     | Ast.tApp _ _ =>
       match rule (residual_evaluator fuel) Γ w with
       | rule_done w' => Some w'
       | rule_continue t' => residual_evaluator fuel Γ t'
       | rule_none => Some w
       end
     | _ => Some w
     end
   | _ => None
   end
 end.
End Evaluator.

Section Soundness.
Context {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_universes Σ).

Theorem residual_evaluator_sound keep rule : rule_sound (Σ := Σ) rule ->
 forall fuel, eval_sound (Σ := Σ) (residual_evaluator declarations universes keep rule fuel).
Proof.
 intros rules fuel. induction fuel as [|fuel IH]; intros Γ' t'.
 - split.
   + apply whnf_sound_of_reaches. intros Γ t A s w -> -> typed sorted relevant er.
     injection er as <-. apply reaches_refl.
   + destruct t'; cbn; try exact I; intros w [= <-]; reflexivity.
 - split.
   + apply whnf_sound_of_reaches. intros Γ t A s w -> -> typed sorted relevant er.
     assert (rel : typed_relevant (Σ := Σ) Γ t) by (exists A, s; repeat split; assumption).
     cbn [residual_evaluator] in er. destruct (keep_term keep (trans t)).
     { injection er as <-. apply reaches_refl. }
     destruct (interpret _ _) as [[w1|]|] eqn:run; try discriminate er.
     apply (interpret_run _ _ _ _ (oracle_reply_sound _ IH)) in run.
     destruct (whnf_step_oracle_sound wfΣ hInj hHeads hNorm translated _ _ _ run) as [sound _].
     pose proof (whnf_sound_reaches wfΣ _ _ _ _ _ w1 sound typed sorted relevant eq_refl) as base.
     assert (plain : Some w1 = Some w -> reaches (Σ := Σ) Γ t w) by (intros [= <-]; exact base).
     destruct w1; try exact (plain er). clear plain.
     eapply (reaches_trans wfΣ); [exact rel|exact base|]. intros t1 rel1 e1.
     pose proof (rules _ IH Γ t1 _ rel1 e1) as fired.
     destruct (rule _ _ _) as [w'|t'|].
     * injection er as <-. exact fired.
     * eapply (reaches_trans wfΣ); [exact rel1|exact fired|]. intros t2 (A2 & s2 & typed2 & sorted2 & relevant2) e2.
       destruct (IH (trans_local Γ) t') as [sound' _]. subst t'.
       exact (whnf_sound_reaches wfΣ _ _ _ _ _ w sound' typed2 sorted2 relevant2 er).
     * injection er as <-. rewrite <- e1. apply reaches_refl.
   + destruct t'; try exact I; cbn; intros w e; injection e as <-; reflexivity.
Qed.

End Soundness.
