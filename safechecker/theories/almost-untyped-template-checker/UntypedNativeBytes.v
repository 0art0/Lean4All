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

From MetaRocq.SafeChecker Require Import TemplateNativeByteProbe TemplateNativeData.
From MetaRocq.UntypedSafeChecker Require Import UntypedRecursiveCompleteness UntypedOpaqueConversion UntypedOpaqueCorrectness.

Definition native_recursive_step declarations universes `{backend : template_split_driver declarations universes}
 argument_compare (q : untyped_request) : orec untyped_request untyped_response (untyped_response q) :=
 match q as request return orec untyped_request untyped_response (untyped_response request) with
 | untyped_conv context t u =>
   match native_byte_pair_hint t u with
   | None => UntypedRecursivePolicy.step_with declarations universes argument_compare (untyped_conv context t u)
   | Some _ => let proposed := native_byte_probe declarations universes context t u in
   o_grd (defined proposed) (fun ready =>
     match value proposed ready with
     | Some true => o_ret (Some true)
     | _ => UntypedRecursivePolicy.step_with declarations universes argument_compare (untyped_conv context t u)
     end)
   end
 | request => UntypedRecursivePolicy.step_with declarations universes argument_compare request
 end.
Definition native_recursive_execution declarations universes `{backend : template_split_driver declarations universes}
 argument_compare : untyped_execution declarations universes := {|
 execution_step := native_recursive_step declarations universes argument_compare;
 execution_local := fun _ => eq_refl;
 execution_split := fun _ => eq_refl;
 execution_neutral := fun _ _ _ => eq_refl
|}.
Definition native_recursive_run declarations universes `{backend : template_split_driver declarations universes}
 argument_compare q := computational_pfix (native_recursive_step declarations universes argument_compare) q.
Definition native_recursive_conversion declarations universes `{backend : template_split_driver declarations universes}
 argument_compare context left right := native_recursive_run declarations universes argument_compare
 (untyped_conv context left right).

Lemma native_recursive_graph_value declarations universes `{backend : template_split_driver declarations universes}
 argument_compare q result : graph (native_recursive_step declarations universes argument_compare) q result ->
 native_recursive_run declarations universes argument_compare q ↦ result.
Proof. apply (proj1 (computational_pfix_graph_iff _ _ _)). Qed.
Lemma native_no_hint_enter declarations universes
 `{backend : template_split_driver declarations universes} argument_compare context left right result :
 native_byte_pair_hint left right = None ->
 orec_returns (native_recursive_step declarations universes argument_compare)
  (UntypedRecursivePolicy.step_with declarations universes argument_compare
   (untyped_conv context left right)) result ->
 graph (native_recursive_step declarations universes argument_compare)
  (untyped_conv context left right) result.
Proof.
 intros hint computed. unfold graph. cbn [native_recursive_step]. rewrite hint.
 exact (orec_returns_graph _ _ _ _ computed).
Qed.
Section NativeCompleteness.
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



Section ArgumentOracle.
Context (argument_compare : Ast.Env.context -> Ast.term -> Ast.term -> partial (option bool))
 (argument_sound : forall Γ t u, argument_compare Γ t u ↦ Some true ->
  lazy_delta_comparison_sound (Σ:=Σ) Γ t u)
 (argument_ready : forall Γ t u A B s r,
  typing Σ Γ t A -> typing Σ Γ u B -> typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort r) ->
  lazy_delta_base_types Σ Γ A B ->
  exists answer, argument_compare (trans_local Γ) (trans t) (trans u) ↦ Some answer).

Lemma native_step_sound q result :
 returns_under declarations universes (sound_request (Σ:=Σ) (declarations:=declarations))
   (native_recursive_step declarations universes argument_compare q) result ->
 sound_request (Σ:=Σ) (declarations:=declarations) q result.
Proof.
 intro execution. destruct q as [q|q|Γ t u|Γ t u];
  cbn [native_recursive_step] in execution.
 all: try solve [eapply recursive_step_with_sound; eassumption].
 destruct (native_byte_pair_hint t u); cbn in execution;
  [|eapply recursive_step_with_sound; eassumption].
 unfold returns_under in execution. depelim execution.
 rename h into ready.
 change (semantic_returns (sound_request (Σ:=Σ) (declarations:=declarations))
  (match value (native_byte_probe declarations universes Γ t u) ready with
   | Some true => o_ret (Some true)
   | _ => UntypedRecursivePolicy.step_with declarations universes argument_compare (untyped_conv Γ t u)
   end) result) in execution.
 destruct (value (native_byte_probe declarations universes Γ t u) ready) as [[|]|] eqn:observed.
 - depelim execution. eapply (native_byte_probe_sound wfΣ hInj hHeads hNorm hComparison translated Γ t u).
   split; [exact ready|]. intro witness. rewrite (unique_value _ witness ready). exact observed.
 - eapply recursive_step_with_sound; try eassumption.
 - eapply recursive_step_with_sound; try eassumption.
Qed.
Lemma recursive_request_sound_with q v :
 graph (native_recursive_step declarations universes argument_compare) q v ->
 sound_request (Σ:=Σ) (declarations:=declarations) q v.
Proof.
 exact (untyped_machine_graph_ind _ _ (fun q v execution => native_step_sound q v execution) q v).
Qed.

Lemma native_existing_enter Γ t u observed result :
 native_byte_probe declarations universes (trans_local Γ) (trans t) (trans u) ↦ observed ->
 observed <> Some true ->
 orec_returns (native_recursive_step declarations universes argument_compare)
  (UntypedRecursivePolicy.step_with declarations universes argument_compare
   (untyped_conv (trans_local Γ) (trans t) (trans u))) result ->
 graph (native_recursive_step declarations universes argument_compare)
  (untyped_conv (trans_local Γ) (trans t) (trans u)) result.
Proof.
 intros proposed declined execution. unfold graph. cbn [native_recursive_step].
 destruct (native_byte_pair_hint (trans t) (trans u));
 [|exact (orec_returns_graph _ _ _ _ execution)].
 refine (@grd_graph untyped_request untyped_response
  (native_recursive_step declarations universes argument_compare) _ _ _ result (proj1 proposed) _).
 rewrite (proj2 proposed (proj1 proposed)).
 destruct observed as [[|]|]; [contradiction| |];
  exact (orec_returns_graph _ _ _ _ execution).
Qed.
Lemma recursive_exec_under_with {X} tree (result : X) :
 orec_returns (native_recursive_step declarations universes argument_compare) tree result ->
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

Lemma native_retained_complete Γ t u A B answer
 (left : Σ ⨾ Γ ⊢ t : A) (right : Σ ⨾ Γ ⊢ u : B)
 (related : lazy_delta_base_types Σ Γ A B)
 (execution : orec_returns (native_recursive_step declarations universes argument_compare)
   (Untyped.step declarations universes (untyped_conv (trans_local Γ) (trans t) (trans u))) (Some answer))
 (complete : untyped_related (Σ:=Σ) Γ t u -> answer=true) :
 orec_returns (native_recursive_step declarations universes argument_compare)
   (UntypedRecursivePolicy.step_with declarations universes argument_compare
     (untyped_conv (trans_local Γ) (trans t) (trans u))) (Some answer).
Proof.
 destruct(annotated_typing_boundary left)as[s sortedL].
 destruct(annotated_typing_boundary right)as[r sortedR].
 apply orec_graph_returns. cbn [UntypedRecursivePolicy.step_with].
 destruct (template_native_disjoint (trans t) (trans u)) eqn:binary.
 { exact (orec_returns_graph _ _ _ _ execution). }
 destruct (recursive_proposal_defined Γ t u A B s r left right sortedL sortedR related)
   as [[proposed_answer|] proposed].
 { assert (same : answer = proposed_answer).
   { destruct answer, proposed_answer; try reflexivity.
     - exfalso.
       pose proof (retained_conv_step_sound wfΣ hInj hHeads hNorm hComparison translated
         Γ t u true (recursive_exec_under_with _ _ execution) eq_refl) as converted.
       pose proof (reference_accepts_related wfΣ hInj hHeads hNorm hComparison translated Γ t u A B s r left right sortedL sortedR related
         (converted_base_related Γ t u A B left right related converted)) as accepted.
       pose proof (source_probe_reference _ _ _ translated _ _ _ _ proposed) as rejected.
       pose proof (proj2 accepted (proj1 rejected)) as yes.
       rewrite (proj2 rejected (proj1 rejected)) in yes. discriminate.
     - exfalso.
       pose proof (untyped_reference_checker_sound wfΣ hInj hHeads hNorm hComparison translated Γ t u
         (source_probe_reference _ _ _ translated _ _ _ _ proposed)) as converted.
       pose proof (complete (converted_base_related Γ t u A B left right related converted)).
       discriminate. }
   rewrite same.    refine (@grd_graph untyped_request untyped_response
    (native_recursive_step declarations universes argument_compare) (untyped_conv (trans_local Γ) (trans t) (trans u)) _ _ (Some proposed_answer)
    (proj1 proposed) _). rewrite (proj2 proposed (proj1 proposed)). constructor. }
 destruct(recursive_probe_with_defined Γ t u A B s r left right sortedL sortedR related)as[observed probed].
 destruct observed as[[|]|].
 - pose proof(recursive_probe_with_sound wfΣ hInj hHeads hNorm hComparison translated argument_compare argument_sound _ _ _ probed
     eq_refl Γ t u eq_refl eq_refl eq_refl)as converted.
   pose proof(complete(converted_base_related Γ t u A B left right related converted))as yes. subst answer.
      refine (@grd_graph untyped_request untyped_response
    (native_recursive_step declarations universes argument_compare) (untyped_conv (trans_local Γ) (trans t) (trans u)) _ _ (Some true) (proj1 proposed) _).
   rewrite (proj2 proposed (proj1 proposed)).
   refine (@grd_graph untyped_request untyped_response
    (native_recursive_step declarations universes argument_compare) (untyped_conv (trans_local Γ) (trans t) (trans u)) _ _ (Some true) (proj1 probed) _).
   rewrite (proj2 probed (proj1 probed)). constructor.
 -    refine (@grd_graph untyped_request untyped_response
    (native_recursive_step declarations universes argument_compare) (untyped_conv (trans_local Γ) (trans t) (trans u)) _ _ (Some answer) (proj1 proposed) _).
   rewrite (proj2 proposed (proj1 proposed)).
   refine (@grd_graph untyped_request untyped_response
    (native_recursive_step declarations universes argument_compare) (untyped_conv (trans_local Γ) (trans t) (trans u)) _ _ (Some answer) (proj1 probed) _).
   rewrite (proj2 probed (proj1 probed)). exact (orec_returns_graph _ _ _ _ execution).
 -    refine (@grd_graph untyped_request untyped_response
    (native_recursive_step declarations universes argument_compare) (untyped_conv (trans_local Γ) (trans t) (trans u)) _ _ (Some answer) (proj1 proposed) _).
   rewrite (proj2 proposed (proj1 proposed)).
   refine (@grd_graph untyped_request untyped_response
    (native_recursive_step declarations universes argument_compare) (untyped_conv (trans_local Γ) (trans t) (trans u)) _ _ (Some answer) (proj1 probed) _).
   rewrite (proj2 probed (proj1 probed)). exact (orec_returns_graph _ _ _ _ execution).
Qed.
Definition recursive_correct_with :
 @untyped_execution_correct cf gc pc pst Σ declarations backend (native_recursive_execution declarations universes argument_compare).
Proof.
 constructor; [exact recursive_request_sound_with|].
 intros Γ t u A B answer left right related execution complete.
 destruct (native_byte_probe_ready wfΣ hInj hNorm translated
   Γ t u A B left right) as [native_answer native_ready].
 destruct native_answer as [[|]|].
 { pose proof (native_byte_probe_sound wfΣ hInj hHeads hNorm hComparison translated
     _ _ _ native_ready eq_refl Γ t u eq_refl eq_refl eq_refl) as converted.
   pose proof (complete (converted_base_related Γ t u A B left right related converted)) as yes. subst answer.
   change (graph (native_recursive_step declarations universes argument_compare)
     (untyped_conv (trans_local Γ) (trans t) (trans u)) (Some true)).
   unfold graph. cbn [native_recursive_step].
   destruct (native_byte_pair_hint (trans t) (trans u)) eqn:hint.
   2: { unfold native_byte_probe in native_ready. rewrite hint in native_ready.
        apply native_return_inv in native_ready. discriminate. }
   refine (@grd_graph untyped_request untyped_response
    (native_recursive_step declarations universes argument_compare) (untyped_conv (trans_local Γ) (trans t) (trans u)) _ _ (Some true)
     (proj1 native_ready) _).
   rewrite (proj2 native_ready (proj1 native_ready)). constructor. }
 all: eapply native_existing_enter; [exact native_ready|discriminate|].
 all: eapply native_retained_complete; eassumption.
Defined.

Theorem untyped_complete_with Γ t u A s
 (left : Σ ⨾ Γ ⊢ t : A) (right : Σ ⨾ Γ ⊢ u : A)
 (sorted : Σ ⨾ Γ ⊢ A : tSort s) :
 exists answer, native_recursive_conversion declarations universes argument_compare (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
 (answer = true <-> ∥ Σ ⨾ Γ ⊢ t ≡ u : A ∥).
Proof.
 exact (UntypedGlobalCompleteness.untyped_engine_complete
   (engine := native_recursive_execution declarations universes argument_compare)
   (engine_correct := recursive_correct_with)
   wfΣ hInj hHeads hNorm hComparison translated Γ t u A s left right sorted).
Qed.
Theorem untyped_lazy_delta_agrees_with_reference_with Γ t u A s
    (left : Σ ⨾ Γ ⊢ t : A) (right : Σ ⨾ Γ ⊢ u : A) (sorted : Σ ⨾ Γ ⊢ A : tSort s) :
  exists answer,
    untyped_reference_conversion declarations universes (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
    native_recursive_conversion declarations universes argument_compare (trans_local Γ) (trans t) (trans u) ↦ Some answer.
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
  native_recursive_conversion declarations universes argument_compare
   (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
  (answer=true -> untyped_convertible (Σ:=Σ) Γ t u) /\
  (untyped_related (Σ:=Σ) Γ t u -> answer=true).
Proof.
 pose (obligations := completeness_from_neutral (pst:=pst)
  (engine:=native_recursive_execution declarations universes argument_compare)
  (engine_correct:=recursive_correct_with)
  wfΣ hInj hHeads hNorm hComparison translated
  (neutral_obligations_from (pst:=pst)
   (engine:=native_recursive_execution declarations universes argument_compare)
   (engine_correct:=recursive_correct_with)
   wfΣ hInj hHeads hNorm hComparison translated
   (neutral_shapes_complete (pst:=pst)
    (engine:=native_recursive_execution declarations universes argument_compare)
    (engine_correct:=recursive_correct_with)
    wfΣ hInj hHeads hNorm hComparison translated)
   (tops_complete (pst:=pst)
    (engine:=native_recursive_execution declarations universes argument_compare)
    (engine_correct:=recursive_correct_with)
    wfΣ hInj hHeads hNorm hComparison translated))).
 destruct (@C.deep_type_normalization_in cf gc Σ hNorm Γ t A s left sortedL)
  as [nA [n cert]].
 destruct (@untyped_progress cf gc pc pst Σ declarations backend
  (native_recursive_execution declarations universes argument_compare) obligations
  (utask_values Γ t u A B s r n nA cert) left right sortedL sortedR related)
  as [answer [execution [sound accepted]]].
 exists answer. split.
 - exact (native_recursive_graph_value declarations universes argument_compare _ _ execution).
 - now split.
Qed.
Lemma recursive_defined_with Γ t u A B s r
 (left : Σ ⨾ Γ ⊢ t : A) (right : Σ ⨾ Γ ⊢ u : B)
 (sortedL : Σ ⨾ Γ ⊢ A : tSort s) (sortedR : Σ ⨾ Γ ⊢ B : tSort r)
 (related : lazy_delta_base_types Σ Γ A B) :
 exists answer, native_recursive_conversion declarations universes argument_compare
  (trans_local Γ) (trans t) (trans u) ↦ Some answer.
Proof.
 destruct (recursive_values_complete_with Γ t u A B s r left right sortedL sortedR related)
  as [answer [computed _]]. now exists answer.
Qed.
Theorem untyped_types_complete_with Γ t u s r
 (left : Σ ⨾ Γ ⊢ t : tSort s) (right : Σ ⨾ Γ ⊢ u : tSort r) :
 exists answer, native_recursive_conversion declarations universes argument_compare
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
End NativeCompleteness.

(** Keep the original acyclic independent argument oracle. The optional native
    entry observes only relevant constructor data and falls back on every miss. *)
Definition native_opaque_conversion declarations universes
 `{backend : template_split_driver declarations universes} context left right :=
 native_recursive_conversion declarations universes
  (opaque_argument_probe declarations universes) context left right.
Section NativeOpaque.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ)
 (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 {backend : template_split_backend declarations (template_universes Σ)}
 (source : untyped_source_contract Σ declarations backend).
Local Abbreviation universes := (template_universes Σ).
Theorem native_opaque_complete Γ t u A s
 (left : Σ ⨾ Γ ⊢ t : A) (right : Σ ⨾ Γ ⊢ u : A) (sorted : Σ ⨾ Γ ⊢ A : tSort s) :
 exists answer, native_opaque_conversion declarations universes
  (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
  (answer=true <-> ∥ Σ ⨾ Γ ⊢ t ≡ u : A ∥).
Proof.
 exact (untyped_complete_with wfΣ hInj hHeads hNorm hComparison source
  (opaque_argument_probe declarations universes)
  (opaque_argument_lazy_sound wfΣ hInj hHeads hNorm hComparison source)
  (opaque_argument_ready wfΣ hInj hHeads hNorm hComparison source)
  Γ t u A s left right sorted).
Qed.
Theorem native_opaque_types_complete Γ t u s r
 (left : Σ ⨾ Γ ⊢ t : tSort s) (right : Σ ⨾ Γ ⊢ u : tSort r) :
 exists answer, native_opaque_conversion declarations universes
  (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
  (answer=true <-> ∥ Chain Σ Γ t u ∥).
Proof.
 exact (untyped_types_complete_with wfΣ hInj hHeads hNorm hComparison source
  (opaque_argument_probe declarations universes)
  (opaque_argument_lazy_sound wfΣ hInj hHeads hNorm hComparison source)
  (opaque_argument_ready wfΣ hInj hHeads hNorm hComparison source)
  Γ t u s r left right).
Qed.
End NativeOpaque.
