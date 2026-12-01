(** * Soundness of the weak head step under an oracle: assembly

    docs/nat-whnf-rule.md, section 9. [whnf_step_oracle_sound_modulo] proves
    the statement [whnf_step_oracle_sound_statement] from four premises: the
    unfolding of a fixpoint at a constructor ([fix_heads_sound]), the two
    quotient rules ([quot_heads_sound]), the projection step
    ([proj_step_sound]) and the case step ([case_step_sound]). This file
    then proves the four premises ([dispatch_sound], [proj_sound],
    [case_sound]) from the generalized weak head lemmas of the
    TemplateConversionDeltaFree* files, and [whnf_step_oracle_sound] is the
    statement without premise. *)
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
     | eapply step_nat; eassumption | eapply step_str; eassumption | eapply step_app; eassumption | eapply projs; eassumption
     | eapply cases; eassumption | idtac].
   exfalso. exact (trans_not_cast t _ _ _ e).
 - destruct t'; try exact I; cbn [whnf_stable]; intros w ->.
   all: cbn [TemplatePartial.whnf_step] in execution; apply oracle_run_ret_inv in execution.
   all: injection execution as <-; reflexivity.
Qed.

(** ** The four remaining cases

    The opaque evaluator's source preservation already dispatches the
    projection, case, fixpoint and quotient steps on typed sources; its copies
    with an abstract call invariant apply to the oracle's answers. *)

Lemma oracle_run_under X (tree : orec template_request template_response X) (x : X) :
 oracle_run (Σ := Σ) tree x -> under (oracle_answer (Σ := Σ)) tree x.
Proof.
 intro execution. induction execution.
 - apply under_ret.
 - eapply under_guard; eassumption.
 - eapply under_call; eassumption.
Qed.

Lemma relevant_not_sprop (s : sort) : isSortRel s Relevant -> Sort.is_sprop s = false.
Proof. destruct s; cbn; intro e; try reflexivity; discriminate e. Qed.

Lemma not_sprop_relevant (s : sort) : Sort.is_sprop s = false -> isSortRel s Relevant.
Proof. destruct s; cbn; intro e; try reflexivity; discriminate e. Qed.

Lemma oracle_head_call Γ source A answer :
 Σ ⨾ Γ ⊢ source : A -> is_relevant typing Σ Γ A -> answer <> None ->
 under (oracle_answer (Σ := Σ)) (TemplatePartial.call_whnf (trans_local Γ) (trans source)) answer ->
 result (Σ:=Σ) Γ source A answer.
Proof.
 intros typed [s [sorted [rel]]] success execution.
 cbn [TemplatePartial.call_whnf] in execution. depelim execution. depelim execution.
 destruct answer as [w|]; [|contradiction].
 match goal with H : oracle_answer _ _ |- _ => destruct H as [sound _] end.
 destruct (sound Γ source A s eq_refl eq_refl typed sorted (relevant_not_sprop s rel) w eq_refl)
   as [[t0 [e conversion]]].
 constructor. exists t0. split; [now rewrite e|].
 split; [exact (snd (conv_typing wfΣ _ _ _ _ conversion))|exact conversion].
Qed.

Lemma oracle_compare_call Δ X Y s :
 typing Σ Δ X (tSort s) -> typing Σ Δ Y (tSort s) ->
 under (oracle_answer (Σ := Σ)) (TemplatePartial.compare (trans_local Δ) (Ast.tSort Sort.type0)
   (Sort.super Sort.type0) (trans X) (trans Y)) (Some true) ->
 ∥ convSpec0 typing Σ Δ X Y (tSort s) ∥.
Proof.
 intros _ _ execution. unfold TemplatePartial.compare in execution.
 depelim execution. depelim execution.
 match goal with H : oracle_answer _ _ |- _ => contradiction H; reflexivity end.
Qed.

Lemma result_reaches Γ t w : typed_relevant (Σ := Σ) Γ t ->
 (forall A, Σ ⨾ Γ ⊢ t : A -> is_relevant typing Σ Γ A -> result (Σ:=Σ) Γ t A (Some w)) ->
 reaches (Σ := Σ) Γ t w.
Proof.
 intros (A & s & typed & sorted & relevant) run B typedB.
 assert (rel : is_relevant typing Σ Γ A).
 { exists s. split; [exact sorted|]. constructor. apply not_sprop_relevant. exact relevant. }
 destruct (run A typed rel) as [[target [e [_ conversion]]]].
 injection e as ->. constructor. exists target. split; [reflexivity|].
 exact (conv_at wfΣ _ _ _ _ _ conversion typedB).
Qed.

Lemma proj_sound : proj_step_sound.
Proof.
 intros Γ pr c r w t relevant e execution ->. revert t relevant e.
 apply (reaches_lifts wfΣ hInj hNorm). intros t unl relevant e.
 pose proof e as shape.
 destruct t; try contradiction unl; trans_shape shape.
 apply result_reaches; [exact relevant|]. intros A typed rel.
 eapply (TemplateConversionDeltaFreeApplications.TemplateDeltaFreeApplications.projection_dispatch_generic wfΣ hNorm hInj hHeads declarations _
   oracle_head_call); [exact typed|exact rel|].
 rewrite e. apply oracle_run_under. exact execution.
Qed.

Lemma case_sound : case_step_sound.
Proof.
 intros Γ ci p c brs r w t relevant e execution ->. revert t relevant e.
 apply (reaches_lifts wfΣ hInj hNorm). intros t unl relevant e.
 pose proof e as shape.
 destruct t; try contradiction unl; trans_shape shape.
 apply result_reaches; [exact relevant|]. intros A typed rel.
 rewrite <- e in execution. apply oracle_run_under in execution.
 eapply (TemplateConversionDeltaFreeCaseSoundness.TemplateDeltaFreeCaseSource.under_case_generic wfΣ hNorm hInj _ oracle_head_call
   (template_completed_environment_view wfΣ declarations translated) oracle_compare_call typed rel).
 exact execution.
Qed.

Lemma dispatch_sound h : Ast.isApp h = false -> template_global_head h = false ->
 application_head_sound (Σ := Σ) (declarations := declarations) h.
Proof.
 intros atom ordinary Γ args r w t relevant e execution ->. revert t relevant e.
 apply (reaches_lifts wfΣ hInj hNorm). intros t unl relevant e.
 apply result_reaches; [exact relevant|]. intros A typed rel.
 pose (constants := TemplateConversionFoundations.TemplateConversionEnvironment.template_constants_of_translation
   wfΣ translated).
 eapply (TemplateConversionDeltaFreeSteps.TemplateDeltaFreeSteps.application_dispatch_generic wfΣ hNorm hInj declarations _ oracle_head_call
   _ (fun _ _ _ _ => eq_refl)
   (TemplateConversionDeltaFreeConstantSoundness.TemplateDeltaFreeConstantSource.constant_dispatch_generic wfΣ hNorm hInj _ constants
     (TemplateConversionDeltaFreeQuotSoundness.TemplateDeltaFreeQuotSource.quot_lift_dispatch_generic wfΣ hNorm hInj hHeads _
       oracle_head_call constants))
   Γ t A h args w typed rel).
 - destruct t; try exact I. contradiction unl.
 - exact ordinary.
 - rewrite e. apply AstUtils.decompose_app_mkApps. rewrite atom. reflexivity.
 - apply oracle_run_under. exact execution.
Qed.

(** ** The theorem *)

Theorem whnf_step_oracle_sound :
 whnf_step_oracle_sound_statement (Σ := Σ) (declarations := declarations).
Proof.
 apply whnf_step_oracle_sound_modulo.
 - intros ds idx. apply dispatch_sound; reflexivity.
 - intros kn inst _. apply dispatch_sound; reflexivity.
 - exact proj_sound.
 - exact case_sound.
Qed.

End Assembly.
