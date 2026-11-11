From MetaRocq.SafeChecker Require Import TemplateConversionTwoContexts.
From MetaRocq.PCUIC Require Import PCUICConversionChain PCUICWfUniverses.
(* Distributed under the terms of the MIT license. *)
(** Soundness of the public almost-untyped lazy-delta comparator. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.UntypedSafeChecker Require Import UntypedSource.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Reflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAlphaAdmissible
  PCUICAnnotatedSpine PCUICAnnotatedTypingBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalSound.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionSimulations TemplateConversionVerdicts TemplateConversionAgreements TemplateConversionSplitNeutrals TemplateCheckCompleteness PCUICConversionCongruence.
From MetaRocq.Utils Require Import PartialFixpoint.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph
  UntypedConversionSoundness UntypedRecordSoundness UntypedCaseSoundness UntypedFixSoundness.
From MetaRocq.PCUIC Require PCUICWfUniverses.
From MetaRocq.PCUIC Require Import PCUICGlobalEnv PCUICEquality PCUICConversionBoundary PCUICCtxInst.
From MetaRocq.PCUIC.Typing Require Import PCUICSubstCongr.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From Partial Require Import Util Partial PFix.
From Equations.Prop Require Import DepElim.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC Require PCUICAnnotatedTypingUnique PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComparisonInduction PCUICChainCollapse.
From MetaRocq.SafeChecker Require PCUICSafeConversionElChains TemplateCheckCompleteness.
Import TemplateConversionSimulations.TemplateConversionSpine
  TemplateConversionSimulations.TemplateConversionSyntactic
  TemplateConversionVerdicts.TemplateConversionErasureCoherence.
Set Default Goal Selector "!".

From MetaRocq.SafeChecker Require Import TemplateConversionLazyDeltaSoundness TemplateConversionLazyDelta TemplateConversionLazyDeltaCorrectness TemplateConversionLazyDeltaBackend.
From MetaRocq.UntypedSafeChecker Require Import UntypedNeutralSoundness UntypedLocalSoundness.
Import TemplateLazyDeltaCorrectness.
Local Open Scope type_scope.

From MetaRocq.SafeChecker Require Import TemplateConversionDeltaHeightCorrectness TemplateConversionDeltaHeights.
From MetaRocq.UntypedSafeChecker Require Import UntypedLazyDeltaSoundness UntypedConversionGraph UntypedConversionSoundness UntypedConversionStepSoundness UntypedCaseAssembly.
From MetaRocq.UntypedSafeChecker Require Import
 UntypedRecursiveSoundness UntypedCompleteness UntypedCompletenessSteps
 UntypedGlobalCompleteness UntypedLazyDeltaCompleteness UntypedCaseCompleteness UntypedNeutralCompleteness UntypedHeadCompleteness UntypedRecordCompleteness.
From MetaRocq.SafeChecker Require Import TemplateConversionLazyDeltaCorrectness
 TemplateConversionLazyDeltaCompleteness TemplateConversionDeltaHeightCorrectness.
From MetaRocq.SafeChecker Require Import TemplateConversionLazyHeadTotality.
Section RecursiveCompleteness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations}
   .
Local Abbreviation universes := (template_universes Σ).
Context `{backend : template_split_backend declarations universes}.
Context (translated : untyped_source_contract Σ declarations backend).



Lemma recursive_request_sound q v :
 graph (UntypedRecursive.step declarations universes) q v ->
 sound_request (Σ := Σ) (declarations := declarations) q v.
Proof.
 exact (untyped_machine_graph_ind _ _
   (fun request answer execution => recursive_step_sound wfΣ hInj hHeads hNorm hComparison
     translated request answer execution) q v).
Qed.

Lemma recursive_exec_under {X} tree (result : X) :
 orec_returns (UntypedRecursive.step declarations universes) tree result ->
 returns_under declarations universes (sound_request (Σ := Σ) (declarations := declarations)) tree result.
Proof.
 intro execution. induction execution.
 - constructor.
 - econstructor. exact IHexecution.
 - econstructor; [exact (recursive_request_sound _ _ H)|exact IHexecution].
Qed.

Local Opaque untyped_reference_conversion TemplateDeltaHeights.schedule.

Lemma backend_false_reference reference Γ t u :
 TemplateLazyDeltaBackend.compare reference declarations universes Γ t u ↦ Some false ->
 reference Γ t u ↦ Some false.
Proof.
 unfold TemplateLazyDeltaBackend.compare.
 destruct (template_partial_shortcut t u); [trivial|].
 intro computed. destruct (TemplateLazyDeltaCorrectness.compare_result_inv _ _ _ _ _ _ _ _ computed)
   as [impossible|reference_run]; [discriminate|exact reference_run].
Qed.

Lemma public_false_reference Γ t u :
 untyped_frontend_conversion declarations universes Γ t u ↦ Some false ->
 untyped_reference_conversion declarations universes Γ t u ↦ Some false.
Proof.
 intro computed.
 pose proof (backend_false_reference (untyped_height_conversion declarations universes) Γ t u computed) as height_run.
 destruct (delta_height_result_inv (untyped_argument_conversion declarations universes)
   Γ t u (Some false) height_run) as [impossible|original]; [discriminate|].
 exact (backend_false_reference (untyped_reference_conversion declarations universes) Γ t u original).
Qed.

Lemma public_defined Γ t u A B s r
 (left : typing Σ Γ t A) (right : typing Σ Γ u B)
 (sortedL : typing Σ Γ A (tSort s)) (sortedR : typing Σ Γ B (tSort r))
 (related : comparable_types (Σ := Σ) Γ A B) :
 exists answer, untyped_frontend_conversion declarations universes (trans_local Γ) (trans t) (trans u) ↦ Some answer.
Proof.
 exact (lazy_delta_defined wfΣ hInj hHeads hNorm hComparison
   (untyped_height_conversion declarations universes)
   (untyped_height_reference_sound wfΣ hInj hHeads hNorm hComparison translated)
   (untyped_height_defined wfΣ hInj hHeads hNorm hComparison translated)
   Γ t u A B s r left right sortedL sortedR related).
Qed.

Lemma recursive_probe_defined Γ t u A B s r
 (left:typing Σ Γ t A)(right:typing Σ Γ u B)
 (sortedL:typing Σ Γ A(tSort s))(sortedR:typing Σ Γ B(tSort r))
 (related:comparable_types(Σ:=Σ)Γ A B):
 exists observed,UntypedRecursive.probe declarations universes(trans_local Γ)(trans t)(trans u)↦observed.
Proof.
 unfold UntypedRecursive.probe.
 destruct(Untyped.template_relevance declarations(trans_local Γ)(trans t))as[[|]|]eqn:relevanceL;
 destruct(Untyped.template_relevance declarations(trans_local Γ)(trans u))as[[|]|]eqn:relevanceR;
 try(exists None;apply hasdef_ret).
 exact(TemplateLazyHeadTotality.source_typed_total wfΣ hInj hHeads hNorm hComparison translated
  (untyped_frontend_conversion declarations universes)
  (recursive_argument_sound wfΣ hInj hHeads hNorm hComparison translated) public_defined
  Γ t u A B left right
  (recursive_operand_relevant wfΣ hInj hNorm translated Γ t A left relevanceL)
  (recursive_operand_relevant wfΣ hInj hNorm translated Γ u B right relevanceR) related).
Qed.

Lemma reference_accepts_join Γ t u A B s r
 (left : typing Σ Γ t A) (right : typing Σ Γ u B)
 (sortedL : typing Σ Γ A (tSort s)) (sortedR : typing Σ Γ B (tSort r))
 (related : comparable_types (Σ := Σ) Γ A B)
 (joined : TemplateConversionJoin.template_erased_join Σ Γ Γ t u) :
 untyped_reference_conversion declarations universes (trans_local Γ) (trans t) (trans u) ↦ Some true.
Proof.
 pose (obligations := completeness_from_neutral (pst := pst)
   (engine := reference_execution declarations universes)
   (engine_correct := UntypedCompletenessSteps.reference_execution_correct wfΣ hInj hHeads hNorm hComparison translated) wfΣ hInj hHeads hNorm hComparison translated
   (neutral_obligations_from (pst := pst) (engine := reference_execution declarations universes)
   (engine_correct := UntypedCompletenessSteps.reference_execution_correct wfΣ hInj hHeads hNorm hComparison translated) wfΣ hInj hHeads hNorm hComparison translated
     (neutral_shapes_complete (pst := pst) (engine := reference_execution declarations universes)
   (engine_correct := UntypedCompletenessSteps.reference_execution_correct wfΣ hInj hHeads hNorm hComparison translated) wfΣ hInj hHeads hNorm hComparison translated)
     (tops_complete (pst := pst) (engine := reference_execution declarations universes)
   (engine_correct := UntypedCompletenessSteps.reference_execution_correct wfΣ hInj hHeads hNorm hComparison translated) wfΣ hInj hHeads hNorm hComparison translated))).
 destruct (@C.deep_type_normalization_in cf gc Σ hNorm Γ t A s left sortedL) as [nA [n cert]].
 destruct (@untyped_progress cf gc pc pst Σ declarations backend
   (reference_execution declarations universes) obligations
   (utask_values Γ t u A B s r n nA cert) left right sortedL sortedR related)
   as [answer [execution [sound accepted]]].
 pose proof (accepted (inl joined)) as yes. subst answer.
 exact (untyped_graph_value declarations universes _ _ execution).
Qed.



#[local] Instance recursive_correct :
 @untyped_execution_correct cf gc pc pst Σ declarations backend (recursive_execution declarations universes).
Proof.
 constructor; [exact recursive_request_sound|].
 intros Γ t u A B answer left right related execution complete.
 destruct(annotated_typing_boundary left)as[s sortedL].
 destruct(annotated_typing_boundary right)as[r sortedR].
 destruct(recursive_probe_defined Γ t u A B s r left right sortedL sortedR related)as[observed probed].
 destruct observed as[[|]|].
 - pose proof(recursive_probe_sound wfΣ hInj hHeads hNorm hComparison translated _ _ _ probed
     eq_refl Γ t u eq_refl eq_refl eq_refl A B left right related)as joined.
   pose proof(complete(inl joined))as yes. subst answer.
   eapply recursive_enter;[exact probed|reflexivity].
 - eapply recursive_enter;[exact probed|exact execution].
 - eapply recursive_enter;[exact probed|exact execution].
Defined.

Theorem untyped_complete Γ t u A s
 (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (sorted : typing Σ Γ A (tSort s)) :
 exists answer, untyped_conversion declarations universes (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
 (answer = true <-> ∥ convSpec0 typing Σ Γ t u A ∥).
Proof.
 exact (UntypedGlobalCompleteness.untyped_engine_complete
   (engine := recursive_execution declarations universes)
   wfΣ hInj hHeads hNorm hComparison translated Γ t u A s left right sorted).
Qed.
Theorem untyped_lazy_delta_agrees_with_reference Γ t u A s
    (left : typing Σ Γ t A) (right : typing Σ Γ u A) (sorted : typing Σ Γ A (tSort s)) :
  exists answer,
    untyped_reference_conversion declarations universes (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
    untyped_conversion declarations universes (trans_local Γ) (trans t) (trans u) ↦ Some answer.
Proof.
  destruct (UntypedGlobalCompleteness.untyped_reference_complete wfΣ hInj hHeads hNorm
    hComparison translated Γ t u A s left right sorted) as [original [reference correct_reference]].
  destruct (untyped_complete Γ t u A s left right sorted) as [answer [computed correct]].
  assert (same : answer = original).
  { destruct answer, original; try reflexivity.
    - pose proof (proj2 correct_reference (proj1 correct eq_refl)). discriminate.
    - pose proof (proj2 correct (proj1 correct_reference eq_refl)). discriminate. }
  subst answer. exists original. now split.
Qed.
Theorem untyped_types_complete Γ t u s r
 (left : typing Σ Γ t (tSort s)) (right : typing Σ Γ u (tSort r)) :
 exists answer, untyped_conversion declarations universes (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
   (answer = true <-> ∥ Chain Σ Γ t u ∥).
Proof.
 pose (obligations := completeness_from_neutral (pst := pst)
   (engine := recursive_execution declarations universes) (engine_correct := recursive_correct)
   wfΣ hInj hHeads hNorm hComparison translated
   (neutral_obligations_from (pst := pst)
     (engine := recursive_execution declarations universes) (engine_correct := recursive_correct)
     wfΣ hInj hHeads hNorm hComparison translated
     (neutral_shapes_complete (pst := pst)
       (engine := recursive_execution declarations universes) (engine_correct := recursive_correct)
       wfΣ hInj hHeads hNorm hComparison translated)
     (tops_complete (pst := pst)
       (engine := recursive_execution declarations universes) (engine_correct := recursive_correct)
       wfΣ hInj hHeads hNorm hComparison translated))).
 pose proof (sortedL := type_Sort Σ Γ s (typing_wf_local left) (typing_wf_sort wfΣ left)).
 pose proof (sortedR := type_Sort Σ Γ r (typing_wf_local right) (typing_wf_sort wfΣ right)).
 destruct (@C.deep_type_normalization_in cf gc Σ hNorm Γ t (tSort s) (Sort.super s) left sortedL)
   as [nA [n cert]].
 destruct (@untyped_progress cf gc pc pst Σ declarations backend
   (recursive_execution declarations universes) obligations
   (utask_values Γ t u (tSort s) (tSort r) (Sort.super s) (Sort.super r) n nA cert)
   left right sortedL sortedR (inr (s;r;(eq_refl,eq_refl))))
   as [answer [execution [sound accepted]]].
 exists answer. split.
 - exact (untyped_recursive_graph_value declarations universes _ _ execution).
 - split.
   + intro yes. pose proof (joined := sound yes).
     exact (TemplateConversionSplitTypes.TemplateConversionTwoContextsShortcuts.erased_join_type_chain
       wfΣ hInj hHeads hNorm hComparison joined left right).
   + intro related. apply accepted. right. exists s,r. split; [exact left|]. split; assumption.
Qed.
End RecursiveCompleteness.
