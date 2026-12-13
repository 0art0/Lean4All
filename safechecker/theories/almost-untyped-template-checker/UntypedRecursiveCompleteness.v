From MetaRocq.SafeChecker Require Import TemplateConversionLazyHeadArguments TemplateConversionLazyHeadDomain.
From MetaRocq.SafeChecker Require Import TemplateConversionTwoContexts.
From MetaRocq.PCUIC Require Import PCUICConversionChain PCUICWfUniverses.
(* Distributed under the terms of the MIT license. *)
(** Completeness with independently certified argument oracles. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.UntypedSafeChecker Require Import UntypedSource.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Reflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAlphaAdmissible
  PCUICAnnotatedSpine PCUICAnnotatedTypingBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalSound.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateNatLiteralComparison.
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
From MetaRocq.UntypedSafeChecker Require Import UntypedStructuralArguments.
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
 (left : Σ ⨾ Γ ⊢ t : A) (right : Σ ⨾ Γ ⊢ u : B)
 (sortedL : Σ ⨾ Γ ⊢ A : tSort s) (sortedR : Σ ⨾ Γ ⊢ B : tSort r)
 (related : lazy_delta_base_types Σ Γ A B) :
 exists answer, untyped_frontend_conversion declarations universes (trans_local Γ) (trans t) (trans u) ↦ Some answer.
Proof.
 exact (@lazy_delta_defined cf gc pc pst gcc Σ wfΣ hInj hHeads hNorm hComparison declarations
   (untyped_height_conversion declarations universes)
   (untyped_height_reference_sound wfΣ hInj hHeads hNorm hComparison translated)
   (lazy_delta_base_types Σ) (fun Γ A B related=>related)
   (untyped_height_defined wfΣ hInj hHeads hNorm hComparison translated)
   Γ t u A B s r left right sortedL sortedR related).
Qed.

(** Acceptance at a base comparison is either an erased join or a Chain
    between type codes; the latter need not have a downward erased join. *)
Lemma converted_base_related Γ t u A B
 (left : Σ ⨾ Γ ⊢ t : A) (right : Σ ⨾ Γ ⊢ u : B)
 (related : lazy_delta_base_types Σ Γ A B)
 (converted : untyped_convertible (Σ:=Σ) Γ t u) :
 untyped_related (Σ:=Σ) Γ t u.
Proof.
 destruct related as [chain | [s [r [-> ->]]]].
 - left. exact (converted A B left right (inl (inl chain))).
 - right. exists s,r. split; [exact left|]. split; [exact right|].
   exact (converted (tSort s) (tSort r) left right
     (inl (inr (s;r;(eq_refl,eq_refl))))).
Qed.

Lemma reference_accepts_related Γ t u A B s r
 (left : Σ ⨾ Γ ⊢ t : A) (right : Σ ⨾ Γ ⊢ u : B)
 (sortedL : Σ ⨾ Γ ⊢ A : tSort s) (sortedR : Σ ⨾ Γ ⊢ B : tSort r)
 (related : lazy_delta_base_types Σ Γ A B)
 (joined : untyped_related (Σ := Σ) Γ t u) :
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
 pose proof (accepted joined) as yes. subst answer.
 exact (untyped_graph_value declarations universes _ _ execution).
Qed.

Lemma reference_accepts_join Γ t u A B s r
 (left : Σ ⨾ Γ ⊢ t : A) (right : Σ ⨾ Γ ⊢ u : B)
 (sortedL : Σ ⨾ Γ ⊢ A : tSort s) (sortedR : Σ ⨾ Γ ⊢ B : tSort r)
 (related : lazy_delta_base_types Σ Γ A B)
 (joined : TemplateConversionJoin.template_erased_join Σ Γ Γ t u) :
 untyped_reference_conversion declarations universes (trans_local Γ) (trans t) (trans u) ↦ Some true.
Proof.
 exact (reference_accepts_related Γ t u A B s r left right sortedL sortedR related (inl joined)).
Qed.


Section ArgumentOracle.
Context (argument_compare : Ast.Env.context -> Ast.term -> Ast.term -> partial (option bool))
 (argument_sound : forall Γ t u, argument_compare Γ t u ↦ Some true ->
  lazy_delta_comparison_sound (Σ:=Σ) Γ t u)
 (argument_ready : forall Γ t u A B s r,
  typing Σ Γ t A -> typing Σ Γ u B -> typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort r) ->
  lazy_delta_base_types Σ Γ A B ->
  exists answer, argument_compare (trans_local Γ) (trans t) (trans u) ↦ Some answer).

Lemma recursive_request_sound_with q v :
 graph (UntypedRecursive.step_with declarations universes argument_compare) q v ->
 sound_request (Σ := Σ) (declarations := declarations) q v.
Proof.
 exact (untyped_machine_graph_ind _ _
   (fun request answer execution => recursive_step_with_sound wfΣ hInj hHeads hNorm hComparison
     translated argument_compare argument_sound request answer execution) q v).
Qed.

Lemma recursive_exec_under_with {X} tree (result : X) :
 orec_returns (UntypedRecursive.step_with declarations universes argument_compare) tree result ->
 returns_under declarations universes (sound_request (Σ := Σ) (declarations := declarations)) tree result.
Proof.
 intro execution. induction execution.
 - constructor.
 - econstructor. exact IHexecution.
 - econstructor; [exact (recursive_request_sound_with _ _ H)|exact IHexecution].
Qed.

Lemma recursive_probe_with_defined Γ t u A B s r
 (left:Σ ⨾ Γ ⊢ t : A)(right:Σ ⨾ Γ ⊢ u : B)
 (sortedL:Σ ⨾ Γ ⊢ A : tSort s)(sortedR:Σ ⨾ Γ ⊢ B : tSort r)
 (related:lazy_delta_base_types Σ Γ A B):
 exists observed,UntypedRecursive.probe_with declarations universes argument_compare(trans_local Γ)(trans t)(trans u)↦observed.
Proof.
 unfold UntypedRecursive.probe_with.
 destruct (template_native_disjoint (trans t) (trans u));
   [exists None; apply hasdef_ret|].
 destruct(Untyped.template_relevance declarations(trans_local Γ)(trans t))as[[|]|]eqn:relevanceL;
 destruct(Untyped.template_relevance declarations(trans_local Γ)(trans u))as[[|]|]eqn:relevanceR;
 try(exists None;apply hasdef_ret).
 destruct (negb (UntypedRecursivePolicy.big_operation (trans t) || UntypedRecursivePolicy.big_operation (trans u)) &&
   (UntypedRecursivePolicy.boolean_constructor (trans t) || UntypedRecursivePolicy.boolean_constructor (trans u) ||
   @template_backend_execute_selected declarations universes backend
   (split_local (request_whnf (trans_local Γ) (trans t))) ||
   @template_backend_execute_selected declarations universes backend
   (split_local (request_whnf (trans_local Γ) (trans u))))).
 - eapply (TemplateLazyHeadArguments.arguments_only_ready wfΣ hInj hHeads hNorm hComparison
     argument_compare argument_sound argument_ready).
   apply TemplateLazyHeadDomain.domain_arguments.
   exact (TemplateLazyHeadDomain.domain_initial Γ t u A B left right
     (recursive_operand_relevant wfΣ hInj hNorm translated Γ t A left relevanceL)
     (recursive_operand_relevant wfΣ hInj hNorm translated Γ u B right relevanceR) related).
 - exact(TemplateLazyHeadTotality.source_typed_total wfΣ hInj hHeads hNorm hComparison translated
  argument_compare argument_sound argument_ready
  Γ t u A B left right
  (recursive_operand_relevant wfΣ hInj hNorm translated Γ t A left relevanceL)
  (recursive_operand_relevant wfΣ hInj hNorm translated Γ u B right relevanceR) related).
Qed.

Lemma recursive_proposal_defined Γ t u A B s r
 (left : Σ ⨾ Γ ⊢ t : A) (right : Σ ⨾ Γ ⊢ u : B)
 (sortedL : Σ ⨾ Γ ⊢ A : tSort s) (sortedR : Σ ⨾ Γ ⊢ B : tSort r)
 (related : lazy_delta_base_types Σ Γ A B) :
 exists observed : option bool,
 @template_backend_conversion_probe declarations universes backend
   (trans_local Γ) (trans t) (trans u) ↦ observed.
Proof.
 destruct related as [chain|(a & b & [-> ->])].
 - eapply (source_probe_common_defined _ _ _ translated Γ t u A s); [exact left| |exact sortedL].
   exact (PCUICChainCollapse.chain_retype wfΣ (PCUICConversionChain.chain_sym chain) right).
 - exact (source_probe_types_defined _ _ _ translated Γ t u a b left right).
Qed.

Definition recursive_correct_with :
 @untyped_execution_correct cf gc pc pst Σ declarations backend (recursive_execution_with declarations universes argument_compare).
Proof.
 constructor; [exact recursive_request_sound_with|].
 intros Γ t u A B answer left right related execution complete.
 destruct(annotated_typing_boundary left)as[s sortedL].
 destruct(annotated_typing_boundary right)as[r sortedR].
 destruct (template_native_disjoint (trans t) (trans u)) eqn:binary.
 { eapply recursive_native_enter_with; [exact binary|exact execution]. }
 destruct (recursive_proposal_defined Γ t u A B s r left right sortedL sortedR related)
   as [[proposed_answer|] proposed].
 { assert (same : answer = proposed_answer).
   { destruct answer, proposed_answer; try reflexivity.
     - exfalso.
       pose proof (retained_conv_step_sound wfΣ hInj hHeads hNorm hComparison translated
         Γ t u true (recursive_exec_under_with _ _ execution) eq_refl) as converted.
       pose proof (reference_accepts_related Γ t u A B s r left right sortedL sortedR related
         (converted_base_related Γ t u A B left right related converted)) as accepted.
       pose proof (source_probe_reference _ _ _ translated _ _ _ _ proposed) as rejected.
       pose proof (proj2 accepted (proj1 rejected)) as yes.
       rewrite (proj2 rejected (proj1 rejected)) in yes. discriminate.
     - exfalso.
       pose proof (untyped_reference_checker_sound wfΣ hInj hHeads hNorm hComparison translated Γ t u
         (source_probe_reference _ _ _ translated _ _ _ _ proposed)) as converted.
       pose proof (complete (converted_base_related Γ t u A B left right related converted)).
       discriminate. }
   rewrite same. eapply recursive_proposal_enter_with; [exact binary|exact proposed]. }
 destruct(recursive_probe_with_defined Γ t u A B s r left right sortedL sortedR related)as[observed probed].
 destruct observed as[[|]|].
 - pose proof(recursive_probe_with_sound wfΣ hInj hHeads hNorm hComparison translated argument_compare argument_sound _ _ _ probed
     eq_refl Γ t u eq_refl eq_refl eq_refl)as converted.
   pose proof(complete(converted_base_related Γ t u A B left right related converted))as yes. subst answer.
   eapply recursive_enter_with;[exact binary|exact proposed|exact probed|reflexivity].
 - eapply recursive_enter_with;[exact binary|exact proposed|exact probed|exact execution].
 - eapply recursive_enter_with;[exact binary|exact proposed|exact probed|exact execution].
Defined.

Theorem untyped_complete_with Γ t u A s
 (left : Σ ⨾ Γ ⊢ t : A) (right : Σ ⨾ Γ ⊢ u : A)
 (sorted : Σ ⨾ Γ ⊢ A : tSort s) :
 exists answer, untyped_recursive_conversion_with declarations universes argument_compare (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
 (answer = true <-> ∥ Σ ⨾ Γ ⊢ t ≡ u : A ∥).
Proof.
 exact (UntypedGlobalCompleteness.untyped_engine_complete
   (engine := recursive_execution_with declarations universes argument_compare)
   (engine_correct := recursive_correct_with)
   wfΣ hInj hHeads hNorm hComparison translated Γ t u A s left right sorted).
Qed.
Theorem untyped_lazy_delta_agrees_with_reference_with Γ t u A s
    (left : Σ ⨾ Γ ⊢ t : A) (right : Σ ⨾ Γ ⊢ u : A) (sorted : Σ ⨾ Γ ⊢ A : tSort s) :
  exists answer,
    untyped_reference_conversion declarations universes (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
    untyped_recursive_conversion_with declarations universes argument_compare (trans_local Γ) (trans t) (trans u) ↦ Some answer.
Proof.
  destruct (UntypedGlobalCompleteness.untyped_reference_complete wfΣ hInj hHeads hNorm
    hComparison translated Γ t u A s left right sorted) as [original [reference correct_reference]].
  destruct (untyped_complete_with Γ t u A s left right sorted) as [answer [computed correct]].
  assert (same : answer = original).
  { destruct answer, original; try reflexivity.
    - pose proof (proj2 correct_reference (proj1 correct eq_refl)). discriminate.
    - pose proof (proj2 correct (proj1 correct_reference eq_refl)). discriminate. }
  subst answer. exists original. now split.
Qed.
Lemma recursive_values_complete_with Γ t u A B s r
 (left : Σ ⨾ Γ ⊢ t : A) (right : Σ ⨾ Γ ⊢ u : B)
 (sortedL : Σ ⨾ Γ ⊢ A : tSort s) (sortedR : Σ ⨾ Γ ⊢ B : tSort r)
 (related : lazy_delta_base_types Σ Γ A B) :
 exists answer,
  untyped_recursive_conversion_with declarations universes argument_compare
   (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
  (answer=true -> untyped_convertible (Σ:=Σ) Γ t u) /\
  (untyped_related (Σ:=Σ) Γ t u -> answer=true).
Proof.
 pose (obligations := completeness_from_neutral (pst:=pst)
  (engine:=recursive_execution_with declarations universes argument_compare)
  (engine_correct:=recursive_correct_with)
  wfΣ hInj hHeads hNorm hComparison translated
  (neutral_obligations_from (pst:=pst)
   (engine:=recursive_execution_with declarations universes argument_compare)
   (engine_correct:=recursive_correct_with)
   wfΣ hInj hHeads hNorm hComparison translated
   (neutral_shapes_complete (pst:=pst)
    (engine:=recursive_execution_with declarations universes argument_compare)
    (engine_correct:=recursive_correct_with)
    wfΣ hInj hHeads hNorm hComparison translated)
   (tops_complete (pst:=pst)
    (engine:=recursive_execution_with declarations universes argument_compare)
    (engine_correct:=recursive_correct_with)
    wfΣ hInj hHeads hNorm hComparison translated))).
 destruct (@C.deep_type_normalization_in cf gc Σ hNorm Γ t A s left sortedL)
  as [nA [n cert]].
 destruct (@untyped_progress cf gc pc pst Σ declarations backend
  (recursive_execution_with declarations universes argument_compare) obligations
  (utask_values Γ t u A B s r n nA cert) left right sortedL sortedR related)
  as [answer [execution [sound accepted]]].
 exists answer. split.
 - exact (untyped_recursive_graph_value_with declarations universes argument_compare _ _ execution).
 - now split.
Qed.
Lemma recursive_defined_with Γ t u A B s r
 (left : Σ ⨾ Γ ⊢ t : A) (right : Σ ⨾ Γ ⊢ u : B)
 (sortedL : Σ ⨾ Γ ⊢ A : tSort s) (sortedR : Σ ⨾ Γ ⊢ B : tSort r)
 (related : lazy_delta_base_types Σ Γ A B) :
 exists answer, untyped_recursive_conversion_with declarations universes argument_compare
  (trans_local Γ) (trans t) (trans u) ↦ Some answer.
Proof.
 destruct (recursive_values_complete_with Γ t u A B s r left right sortedL sortedR related)
  as [answer [computed _]]. now exists answer.
Qed.
Theorem untyped_types_complete_with Γ t u s r
 (left : Σ ⨾ Γ ⊢ t : tSort s) (right : Σ ⨾ Γ ⊢ u : tSort r) :
 exists answer, untyped_recursive_conversion_with declarations universes argument_compare
  (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
  (answer=true <-> ∥ Chain Σ Γ t u ∥).
Proof.
 pose proof (sortedL := type_Sort Σ Γ s (typing_wf_local left) (typing_wf_sort wfΣ left)).
 pose proof (sortedR := type_Sort Σ Γ r (typing_wf_local right) (typing_wf_sort wfΣ right)).
 destruct (recursive_values_complete_with Γ t u (tSort s) (tSort r)
  (Sort.super s) (Sort.super r) left right sortedL sortedR (inr (s;r;(eq_refl,eq_refl))))
  as [answer [computed [sound accepted]]].
 exists answer. split; [exact computed|]. split.
 - intro yes. exact (sound yes (tSort s) (tSort r) left right
    (inl (inr (s;r;(eq_refl,eq_refl))))).
 - intro related. apply accepted. right. exists s,r. split; [exact left|]. split; assumption.
Qed.
End ArgumentOracle.

(** μ0 retains the independently certified structural frontend as its oracle. *)
Definition recursive_base_correct :
 @untyped_execution_correct cf gc pc pst Σ declarations backend
  (recursive_base_execution declarations universes) :=
 recursive_correct_with (untyped_frontend_conversion declarations universes)
  (recursive_argument_sound wfΣ hInj hHeads hNorm hComparison translated) public_defined.
Lemma untyped_recursive_base_defined Γ t u A B s r
 (left : Σ ⨾ Γ ⊢ t : A) (right : Σ ⨾ Γ ⊢ u : B)
 (sortedL : Σ ⨾ Γ ⊢ A : tSort s) (sortedR : Σ ⨾ Γ ⊢ B : tSort r)
 (related : lazy_delta_base_types Σ Γ A B) :
 exists answer, untyped_recursive_base_conversion declarations universes
  (trans_local Γ) (trans t) (trans u) ↦ Some answer.
Proof.
 exact (recursive_defined_with (untyped_frontend_conversion declarations universes)
  (recursive_argument_sound wfΣ hInj hHeads hNorm hComparison translated) public_defined
  Γ t u A B s r left right sortedL sortedR related).
Qed.
Theorem untyped_recursive_base_complete Γ t u A s
 (left : Σ ⨾ Γ ⊢ t : A) (right : Σ ⨾ Γ ⊢ u : A) (sorted : Σ ⨾ Γ ⊢ A : tSort s) :
 exists answer, untyped_recursive_base_conversion declarations universes
  (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
  (answer=true <-> ∥ Σ ⨾ Γ ⊢ t ≡ u : A ∥).
Proof.
 exact (untyped_complete_with (untyped_frontend_conversion declarations universes)
  (recursive_argument_sound wfΣ hInj hHeads hNorm hComparison translated) public_defined
  Γ t u A s left right sorted).
Qed.
Theorem untyped_recursive_base_types_complete Γ t u s r
 (left : Σ ⨾ Γ ⊢ t : tSort s) (right : Σ ⨾ Γ ⊢ u : tSort r) :
 exists answer, untyped_recursive_base_conversion declarations universes
  (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
  (answer=true <-> ∥ Chain Σ Γ t u ∥).
Proof.
 exact (untyped_types_complete_with (untyped_frontend_conversion declarations universes)
  (recursive_argument_sound wfΣ hInj hHeads hNorm hComparison translated) public_defined
  Γ t u s r left right).
Qed.

Lemma untyped_structural_argument_defined Γ t u A B s r
 (left : Σ ⨾ Γ ⊢ t : A) (right : Σ ⨾ Γ ⊢ u : B)
 (sortedL : Σ ⨾ Γ ⊢ A : tSort s) (sortedR : Σ ⨾ Γ ⊢ B : tSort r)
 (related : lazy_delta_base_types Σ Γ A B) :
 exists answer, untyped_structural_argument_conversion declarations universes
  (trans_local Γ) (trans t) (trans u) ↦ Some answer.
Proof.
 unfold untyped_structural_argument_conversion.
 eapply structural_arguments_defined; [exact wfΣ|exact hInj|exact hHeads|
  exact hNorm|exact hComparison| |exact untyped_recursive_base_defined|
  exact left|exact right|exact sortedL|exact sortedR|exact related].
 intros Γraw tRaw uRaw computed _ Δ ta tb -> -> ->.
 exact (untyped_recursive_base_checker_sound wfΣ hInj hHeads hNorm hComparison
  translated Δ ta tb computed).
Qed.

(** Structural speculation has no fixed oracle-layer limit. Reduction at its
    leaves is still handled by the independent, certified base machine. *)
#[local] Instance recursive_correct :
 @untyped_execution_correct cf gc pc pst Σ declarations backend
  (recursive_execution declarations universes) :=
 recursive_correct_with (untyped_structural_argument_conversion declarations universes)
  (recursive_structural_argument_sound wfΣ hInj hHeads hNorm hComparison translated)
  untyped_structural_argument_defined.
Lemma recursive_request_sound q v :
 graph (UntypedRecursive.step declarations universes) q v ->
 sound_request (Σ:=Σ) (declarations:=declarations) q v.
Proof.
 exact (recursive_request_sound_with (untyped_structural_argument_conversion declarations universes)
  (recursive_structural_argument_sound wfΣ hInj hHeads hNorm hComparison translated) q v).
Qed.
Lemma recursive_exec_under {X} tree (result:X) :
 orec_returns (UntypedRecursive.step declarations universes) tree result ->
 returns_under declarations universes (sound_request (Σ:=Σ) (declarations:=declarations)) tree result.
Proof.
 exact (recursive_exec_under_with (untyped_structural_argument_conversion declarations universes)
  (recursive_structural_argument_sound wfΣ hInj hHeads hNorm hComparison translated) tree result).
Qed.
Lemma recursive_probe_defined Γ t u A B s r
 (left : Σ ⨾ Γ ⊢ t : A) (right : Σ ⨾ Γ ⊢ u : B)
 (sortedL : Σ ⨾ Γ ⊢ A : tSort s) (sortedR : Σ ⨾ Γ ⊢ B : tSort r)
 (related : lazy_delta_base_types Σ Γ A B) :
 exists observed, UntypedRecursive.probe declarations universes
  (trans_local Γ) (trans t) (trans u) ↦ observed.
Proof.
 exact (recursive_probe_with_defined (untyped_structural_argument_conversion declarations universes)
  (recursive_structural_argument_sound wfΣ hInj hHeads hNorm hComparison translated)
  untyped_structural_argument_defined Γ t u A B s r left right sortedL sortedR related).
Qed.
Theorem untyped_complete Γ t u A s
 (left : Σ ⨾ Γ ⊢ t : A) (right : Σ ⨾ Γ ⊢ u : A) (sorted : Σ ⨾ Γ ⊢ A : tSort s) :
 exists answer, untyped_conversion declarations universes
  (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
  (answer=true <-> ∥ Σ ⨾ Γ ⊢ t ≡ u : A ∥).
Proof.
 exact (untyped_complete_with (untyped_structural_argument_conversion declarations universes)
  (recursive_structural_argument_sound wfΣ hInj hHeads hNorm hComparison translated)
  untyped_structural_argument_defined Γ t u A s left right sorted).
Qed.
Theorem untyped_lazy_delta_agrees_with_reference Γ t u A s
 (left : Σ ⨾ Γ ⊢ t : A) (right : Σ ⨾ Γ ⊢ u : A) (sorted : Σ ⨾ Γ ⊢ A : tSort s) :
 exists answer,
  untyped_reference_conversion declarations universes (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
  untyped_conversion declarations universes (trans_local Γ) (trans t) (trans u) ↦ Some answer.
Proof.
 exact (untyped_lazy_delta_agrees_with_reference_with
  (untyped_structural_argument_conversion declarations universes)
  (recursive_structural_argument_sound wfΣ hInj hHeads hNorm hComparison translated)
  untyped_structural_argument_defined Γ t u A s left right sorted).
Qed.
Theorem untyped_types_complete Γ t u s r
 (left : Σ ⨾ Γ ⊢ t : tSort s) (right : Σ ⨾ Γ ⊢ u : tSort r) :
 exists answer, untyped_conversion declarations universes
  (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
  (answer=true <-> ∥ Chain Σ Γ t u ∥).
Proof.
 exact (untyped_types_complete_with (untyped_structural_argument_conversion declarations universes)
  (recursive_structural_argument_sound wfΣ hInj hHeads hNorm hComparison translated)
  untyped_structural_argument_defined Γ t u s r left right).
Qed.
End RecursiveCompleteness.
