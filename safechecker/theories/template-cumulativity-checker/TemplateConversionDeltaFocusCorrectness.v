(* Distributed under the terms of the MIT license. *)
(** Lift inferred-comparison contracts through focused lazy delta. Both
    ordinary conversion and comparison of sorted type codes are preserved. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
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

From MetaRocq.SafeChecker Require Import TemplateConversionLazyDelta TemplateConversionLazyDeltaCorrectness TemplateConversionLazyDeltaBackend.
From MetaRocq.UntypedSafeChecker Require Import UntypedNeutralSoundness.
Import TemplateLazyDeltaCorrectness.
Local Open Scope type_scope.

From MetaRocq.SafeChecker Require Import TemplateConversionLazyDeltaSoundness.
From MetaRocq.SafeChecker Require Import TemplateConversionLazyDeltaCompleteness.
From MetaRocq.SafeChecker Require Import TemplateConversionDeltaFocus
  TemplateConversionDeltaFocusSoundness TemplateConversionFoundations.
Import TemplateConversionFoundations.TemplateConversionEnvironment.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
Import PCUICConversionChain.
Section FocusCorrectness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  {declarations : Ast.Env.global_declarations}
  (constants : template_constants_translated Σ declarations)
  (reference : Ast.Env.context -> Ast.term -> Ast.term -> partial (option bool)).
Local Notation run := (TemplateDeltaFocus.compare reference declarations).
Lemma delta_focus_result_inv Γ t u answer : run Γ t u ↦ answer ->
  answer = Some true \/ reference Γ t u ↦ answer.
Proof.
  unfold TemplateDeltaFocus.compare. destruct (TemplateDeltaFocus.schedule declarations (t,u)).
  - apply positive_or_else_result_inv.
  - now right.
Qed.
Lemma delta_focus_accept_inv Γ t u : run Γ t u ↦ Some true ->
  reference Γ t u ↦ Some true \/ exists q,
    TemplateDeltaFocus.schedule declarations (t,u) = Some q /\ reference Γ q.1 q.2 ↦ Some true.
Proof.
  unfold TemplateDeltaFocus.compare.
  destruct (TemplateDeltaFocus.schedule declarations (t,u)) as [q|] eqn:scheduled.
  - intro executed. destruct (positive_or_else_accept_inv _ _ executed) as [probe|fallback].
    + right. exists q. now split.
    + now left.
  - now left.
Qed.

Lemma delta_focus_progress
 (ready : forall Γ t u A B s r,
  typing Σ Γ t A -> typing Σ Γ u B -> typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort r) ->
  comparable_types (Σ := Σ) Γ A B ->
  exists answer : bool, reference (trans_local Γ) (trans t) (trans u) ↦ Some answer)
 Γ t u A B s r (left : typing Σ Γ t A) (right : typing Σ Γ u B)
 (sortedL : typing Σ Γ A (tSort s)) (sortedR : typing Σ Γ B (tSort r))
 (related : comparable_types (Σ := Σ) Γ A B) :
 exists answer : bool, run (trans_local Γ) (trans t) (trans u) ↦ Some answer.
Proof.
  destruct (ready Γ t u A B s r left right sortedL sortedR related) as [original original_run].
  unfold TemplateDeltaFocus.compare.
  destruct (TemplateDeltaFocus.schedule declarations (trans t,trans u)) as [q|] eqn:scheduled.
  - destruct (TemplateDeltaFocusSource.schedule_sound wfΣ hNorm hInj hHeads constants t u Γ A B left right _ scheduled)
      as [[t' [et [tt dt]]] [u' [eu [tu du]]]].
    destruct (ready Γ t' u' A B s r tt tu sortedL sortedR related) as [answer executed].
    rewrite et, eu in executed. destruct answer.
    + exists true. now apply TemplateLazyDelta.positive_or_else_accept.
    + exists original. eapply TemplateLazyDelta.positive_or_else_reject with (answer := Some false);
        [discriminate|exact executed|exact original_run].
  - now exists original.
Qed.

Lemma delta_focus_common
 (ready : forall Γ t u A B s r,
  typing Σ Γ t A -> typing Σ Γ u B -> typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort r) ->
  comparable_types (Σ := Σ) Γ A B ->
  exists answer : bool, reference (trans_local Γ) (trans t) (trans u) ↦ Some answer)
 (ordinary : forall Γ t u A s, typing Σ Γ t A -> typing Σ Γ u A -> typing Σ Γ A (tSort s) ->
   exists answer : bool, reference (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
    (answer = true <-> ∥ convSpec0 typing Σ Γ t u A ∥))
 Γ t u A s (left : typing Σ Γ t A) (right : typing Σ Γ u A) (sorted : typing Σ Γ A (tSort s)) :
 exists answer : bool, run (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
   (answer = true <-> ∥ convSpec0 typing Σ Γ t u A ∥).
Proof.
  destruct (delta_focus_progress ready Γ t u A A s s left right sorted sorted (inl (chain_nil _ _ _)))
    as [answer computed]. exists answer. split; [exact computed|]. split.
  - intro accepted. subst answer. destruct (delta_focus_accept_inv _ _ _ computed) as [original|[q [scheduled probe]]].
    + destruct (ordinary Γ t u A s left right sorted) as [b [run correct]].
      apply correct. pose proof (same := hasdef_unique _ _ _ run original). now injection same.
    + destruct (TemplateDeltaFocusSource.schedule_sound wfΣ hNorm hInj hHeads constants t u Γ A A left right _ scheduled)
        as [[t' [et [tt dt]]] [u' [eu [tu du]]]].
      rewrite <- et, <- eu in probe.
      destruct (ordinary Γ t' u' A s tt tu sorted) as [b [run correct]].
      assert (b = true) by (pose proof (hasdef_unique _ _ _ run probe) as same; now injection same).
      destruct (proj1 correct H) as [converted]. constructor.
      eapply conv_Trans; [exact (typing_closed_context left)|exact dt|].
      eapply conv_Trans; [exact (typing_closed_context tt)|exact converted|now apply conv_Sym].
  - intro converted. destruct (ordinary Γ t u A s left right sorted) as [b [run correct]].
    assert (b = true) by now apply correct. subst b.
    destruct answer; [reflexivity|]. destruct (delta_focus_result_inv _ _ _ _ computed) as [bad|fallback];
      [discriminate|pose proof (hasdef_unique _ _ _ run fallback); discriminate].
Qed.
Lemma delta_focus_types
 (ready : forall Γ t u A B s r,
  typing Σ Γ t A -> typing Σ Γ u B -> typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort r) ->
  comparable_types (Σ := Σ) Γ A B ->
  exists answer : bool, reference (trans_local Γ) (trans t) (trans u) ↦ Some answer)
 (types : forall Γ X Y a b, typing Σ Γ X (tSort a) -> typing Σ Γ Y (tSort b) ->
  exists answer : bool, reference (trans_local Γ) (trans X) (trans Y) ↦ Some answer /\
    (answer = true <-> ∥ Chain Σ Γ X Y ∥))
 Γ t u a b (left : typing Σ Γ t (tSort a)) (right : typing Σ Γ u (tSort b)) :
 exists answer : bool, run (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
   (answer = true <-> ∥ Chain Σ Γ t u ∥).
Proof.
  pose proof (type_Sort Σ Γ a (typing_wf_local left) (PCUICWfUniverses.typing_wf_sort wfΣ left)) as sortedL.
  pose proof (type_Sort Σ Γ b (typing_wf_local right) (PCUICWfUniverses.typing_wf_sort wfΣ right)) as sortedR.
  destruct (delta_focus_progress ready Γ t u _ _ _ _ left right sortedL sortedR
    (inr (a; b; (eq_refl,eq_refl)))) as [answer computed].
  exists answer. split; [exact computed|]. split.
  - intro accepted. subst answer. destruct (delta_focus_accept_inv _ _ _ computed) as [original|[q [scheduled probe]]].
    + destruct (types Γ t u a b left right) as [c [run correct]].
      apply correct. pose proof (same := hasdef_unique _ _ _ run original). now injection same.
    + destruct (TemplateDeltaFocusSource.schedule_sound wfΣ hNorm hInj hHeads constants t u Γ _ _ left right _ scheduled)
        as [[t' [et [tt dt]]] [u' [eu [tu du]]]].
      rewrite <- et, <- eu in probe.
      destruct (types Γ t' u' a b tt tu) as [c [run correct]].
      assert (c = true) by (pose proof (hasdef_unique _ _ _ run probe) as same; now injection same).
      destruct (proj1 correct H) as [related]. constructor.
      eapply chain_trans; [exact (chain_cons (a; dt) (chain_nil _ _ _))|].
      eapply chain_trans; [exact related|].
      apply chain_sym. exact (chain_cons (b; du) (chain_nil _ _ _)).
  - intro related. destruct (types Γ t u a b left right) as [c [run correct]].
    assert (c = true) by now apply correct. subst c.
    destruct answer; [reflexivity|]. destruct (delta_focus_result_inv _ _ _ _ computed) as [bad|fallback];
      [discriminate|pose proof (hasdef_unique _ _ _ run fallback); discriminate].
Qed.

Lemma delta_focus_sound
 (sound : forall Γ t u, reference (trans_local Γ) (trans t) (trans u) ↦ Some true ->
   untyped_convertible (Σ := Σ) Γ t u)
 Γ t u : run (trans_local Γ) (trans t) (trans u) ↦ Some true ->
 untyped_convertible (Σ := Σ) Γ t u.
Proof.
  intro computed. destruct (delta_focus_accept_inv _ _ _ computed) as [original|[q [scheduled probe]]].
  - now apply sound.
  - intros A B left right related.
    destruct (TemplateDeltaFocusSource.schedule_sound wfΣ hNorm hInj hHeads constants t u Γ A B left right _ scheduled)
      as [[t' [et [tt dt]]] [u' [eu [tu du]]]].
    rewrite <- et, <- eu in probe.
    pose proof (joined := sound Γ t' u' probe A B tt tu related).
    intros X Y hx hy.
    pose proof (dx := PCUICNormalSound.conversion_retype wfΣ dt hx).
    pose proof (dy := PCUICNormalSound.conversion_retype wfΣ du hy).
    destruct (joined X Y (snd (PCUICAnnotatedCumulTyping.conv_typing wfΣ _ _ _ _ dx)) (snd (PCUICAnnotatedCumulTyping.conv_typing wfΣ _ _ _ _ dy)))
      as [[x [y [cx [cy erased]]]]].
    apply sq. exists x,y. split.
    + eapply conv_Trans; [exact (typing_closed_context hx)|exact dx|exact cx].
    + split; [|exact erased]. eapply conv_Trans; [exact (typing_closed_context hy)|exact dy|exact cy].
Qed.
End FocusCorrectness.

From MetaRocq.SafeChecker Require Import TemplateConversionLazyDeltaInferred.
Section FocusInferred.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations}
  (constants : template_constants_translated Σ declarations)
  (reference : Ast.Env.context -> Ast.term -> Ast.term -> partial (option bool))
  (ordinary_complete : forall Γ t u A s,
    typing Σ Γ t A -> typing Σ Γ u A -> typing Σ Γ A (tSort s) ->
    exists answer : bool, reference (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
      (answer = true <-> ∥ convSpec0 typing Σ Γ t u A ∥))
  (types_complete : forall Γ X Y a b,
    typing Σ Γ X (tSort a) -> typing Σ Γ Y (tSort b) ->
    exists answer : bool, reference (trans_local Γ) (trans X) (trans Y) ↦ Some answer /\
      (answer = true <-> ∥ PCUICConversionChain.Chain Σ Γ X Y ∥)).

Local Abbreviation universes := (template_universes Σ).
Local Abbreviation argument_reference := (TemplateLazyDeltaBackend.compare reference declarations universes).
Lemma focus_argument_ready Γ t u A B s r
    (left : typing Σ Γ t A) (right : typing Σ Γ u B)
    (sortedL : typing Σ Γ A (tSort s)) (sortedR : typing Σ Γ B (tSort r))
    (related : comparable_types (Σ := Σ) Γ A B) :
  exists answer : bool, argument_reference (trans_local Γ) (trans t) (trans u) ↦ Some answer.
Proof.
  eapply lazy_delta_defined; [exact wfΣ|exact hInj|exact hHeads|exact hNorm|exact hComparison| | |
    exact left|exact right|exact sortedL|exact sortedR|exact related].
  - eapply lazy_delta_inferred_reference_sound; [exact wfΣ|exact ordinary_complete].
  - eapply lazy_delta_inferred_reference_defined; [exact wfΣ|exact ordinary_complete|exact types_complete].
Qed.
Theorem delta_focus_inferred_common Γ t u A s
    (left : typing Σ Γ t A) (right : typing Σ Γ u A) (sorted : typing Σ Γ A (tSort s)) :
  exists answer : bool,
    TemplateDeltaFocus.compare argument_reference declarations (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
    (answer = true <-> ∥ convSpec0 typing Σ Γ t u A ∥).
Proof.
  eapply delta_focus_common; [exact wfΣ|exact hInj|exact hHeads|exact hNorm|exact constants| | |
    exact left|exact right|exact sorted].
  - exact focus_argument_ready.
  - eapply lazy_delta_inferred_common; [exact wfΣ|exact hInj|exact hHeads|exact hNorm|exact hComparison|
      exact ordinary_complete|exact types_complete].
Qed.
Theorem delta_focus_inferred_types Γ X Y a b
    (left : typing Σ Γ X (tSort a)) (right : typing Σ Γ Y (tSort b)) :
  exists answer : bool,
    TemplateDeltaFocus.compare argument_reference declarations (trans_local Γ) (trans X) (trans Y) ↦ Some answer /\
    (answer = true <-> ∥ Chain Σ Γ X Y ∥).
Proof.
  eapply delta_focus_types; [exact wfΣ|exact hInj|exact hHeads|exact hNorm|exact constants| | |
    exact left|exact right].
  - exact focus_argument_ready.
  - eapply lazy_delta_inferred_types; [exact wfΣ|exact hInj|exact hHeads|exact hNorm|exact hComparison|
      exact ordinary_complete|exact types_complete].
Qed.
(** Probe original subarguments with the height-aware oracle as well. *)
Theorem focus_lazy_inferred_common Γ t u A s
    (left : typing Σ Γ t A) (right : typing Σ Γ u A) (sorted : typing Σ Γ A (tSort s)) :
  exists answer : bool,
    TemplateLazyDeltaBackend.compare (TemplateDeltaFocus.compare argument_reference declarations)
      declarations universes (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
    (answer = true <-> ∥ convSpec0 typing Σ Γ t u A ∥).
Proof.
  eapply lazy_delta_inferred_common; [exact wfΣ|exact hInj|exact hHeads|exact hNorm|exact hComparison| | |
    exact left|exact right|exact sorted].
  - exact delta_focus_inferred_common.
  - exact delta_focus_inferred_types.
Qed.
Theorem focus_lazy_inferred_types Γ X Y a b
    (left : typing Σ Γ X (tSort a)) (right : typing Σ Γ Y (tSort b)) :
  exists answer : bool,
    TemplateLazyDeltaBackend.compare (TemplateDeltaFocus.compare argument_reference declarations)
      declarations universes (trans_local Γ) (trans X) (trans Y) ↦ Some answer /\
    (answer = true <-> ∥ Chain Σ Γ X Y ∥).
Proof.
  eapply lazy_delta_inferred_types; [exact wfΣ|exact hInj|exact hHeads|exact hNorm|exact hComparison| | |
    exact left|exact right].
  - exact delta_focus_inferred_common.
  - exact delta_focus_inferred_types.
Qed.
End FocusInferred.
