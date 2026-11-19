(* Distributed under the terms of the MIT license. *)
(** Structural speculative comparison preserves definedness and completeness, including dependent argument spines. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Reflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAlphaAdmissible
  PCUICAnnotatedSpine PCUICAnnotatedTypingBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalSound.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionDeltaFocusStrict TemplateConversionSimulations TemplateConversionVerdicts TemplateConversionAgreements TemplateConversionSplitNeutrals TemplateCheckCompleteness PCUICConversionCongruence.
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
From MetaRocq.SafeChecker Require Import TemplateConversionLazyHead TemplateConversionLazyDeltaCompleteness TemplateConversionDeltaPreference.

Module TemplateLazyHeadArguments.
Section Arguments.
Context {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}
 {gcc:PCUICGuardSpecification.GuardCheckerCorrect}{Σ:global_env_ext}
 (wfΣ:wf Σ)(hInj:DeepTypeCtorInjStatement Σ)(hHeads:DeclarativeNeutralInjectivity Σ)
 (hNorm:TypingCertificates.DeepNormalizationIn Σ)
 (hComparison:PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ)
 {declarations:Ast.Env.global_declarations}
 (argument_compare:Ast.Env.context->Ast.term->Ast.term->partial(option bool))
 (argument_sound:forall Γ t u,argument_compare Γ t u↦Some true->lazy_delta_comparison_sound(Σ:=Σ)Γ t u).
Local Abbreviation universes:=(template_universes Σ).
Local Abbreviation reference:=(TemplateLazyHead.probe_reference argument_compare).
Local Abbreviation head:=(TemplateLazyHead.probe_head declarations).
Local Abbreviation argument:=TemplateLazyHead.probe_argument.
Local Abbreviation accepted state t u:=(lazy_delta_comparison_sound (Σ:=Σ) (fst state) t u).
Local Abbreviation spine_accepted Γ xs ys:=(Forall2(fun x y=>lazy_delta_comparison_sound(Σ:=Σ)Γ x y)xs ys).

Lemma probe_sound state t u:
 TemplateLazyDelta.compare reference(TemplateLazyDeltaBackend.same_constant universes)head argument t state u↦Some true->
 accepted state t u.
Proof.
 eapply TemplateLazyDeltaCorrectness.compare_sound with(accepted:=fun state t u=>accepted state t u)(spine_accepted:=fun Γ xs ys=>spine_accepted Γ xs ys).
 - intros[Γ flag]a b computed. destruct flag;cbn[TemplateLazyHead.probe_reference]in computed.
   + exact(argument_sound Γ a b computed).
   + discriminate(hasdef_ret_inv _ _ computed).
 - intro Γ. constructor.
 - intros current local next a b xs ys prepared pair rest.
   unfold TemplateLazyHead.probe_argument in prepared.
   apply hasdef_ret_inv in prepared. injection prepared as <- <-. now constructor.
 - intros current_state f g x xs y ys current same headed pairs.
   unfold TemplateLazyHead.probe_head in headed.
   apply lazy_delta_head_state in headed. subst current.
   eapply lazy_delta_neutral_comparison;[exact wfΣ|exact hInj|exact hHeads|exact hNorm|exact hComparison|].
   exact(lazy_delta_application_congruence wfΣ hInj hHeads hNorm hComparison _ _ _ _ _ same pairs).
Qed.

Theorem arguments_only_sound Γ t u:
 TemplateLazyHead.arguments_only declarations universes argument_compare Γ t u↦Some true->
 neutral_sound(Σ:=Σ)Γ t u(Some true).
Proof.
 unfold TemplateLazyHead.arguments_only.
 destruct ((TemplateDeltaStrictFocus.abbreviation declarations universes t &&
            TemplateDeltaStrictFocus.abbreviation declarations universes u) ||
           TemplateDeltaPreference.before_arguments declarations universes t u).
 { intro computed; discriminate (hasdef_ret_inv _ _ computed). }
 destruct t;try(intro computed;discriminate(hasdef_ret_inv _ _ computed)).
 destruct args as[|x xs];[intro computed;discriminate(hasdef_ret_inv _ _ computed)|].
 destruct u;try(intro computed;discriminate(hasdef_ret_inv _ _ computed)).
 destruct args as[|y ys];[intro computed;discriminate(hasdef_ret_inv _ _ computed)|].
 cbn[TemplateLazyDelta.compare].
 destruct(TemplateLazyDeltaBackend.same_constant universes t u)eqn:same.
 2:{intro computed;discriminate(hasdef_ret_inv _ _ computed). }
 intro computed. apply positive_or_else_accept_inv in computed as[computed|fallback].
 2:discriminate(hasdef_ret_inv _ _ fallback).
 apply hasdef_bind_inv in computed as[initial[headed tail]].
 destruct initial as[current|];[|discriminate(hasdef_ret_inv _ _ tail)].
 unfold TemplateLazyHead.probe_head in headed. apply lazy_delta_head_state in headed. cbn in headed. subst current.
 eapply lazy_delta_application_congruence;[exact wfΣ|exact hInj|exact hHeads|exact hNorm|exact hComparison|exact same|].
 eapply TemplateLazyDeltaCorrectness.arguments_sound with(argument_state:=argument)
   (accepted:=fun state t u=>accepted state t u)(spine_accepted:=fun Γ xs ys=>spine_accepted Γ xs ys).
 - intro. constructor.
 - intros current local next a b xs0 ys0 prepared pair rest.
   unfold TemplateLazyHead.probe_argument in prepared.
   apply hasdef_ret_inv in prepared. injection prepared as <- <-. now constructor.
 - clear tail. induction(x::xs);constructor;[intros;now apply probe_sound|assumption].
 - exact tail.
Qed.

Context(argument_ready:forall Γ t u A B s r,
 typing Σ Γ t A->typing Σ Γ u B->typing Σ Γ A(tSort s)->typing Σ Γ B(tSort r)->
 lazy_delta_base_types Σ Γ A B->exists answer:bool,argument_compare(trans_local Γ)(trans t)(trans u)↦Some answer).

Theorem probe_ready state t u(ready:lazy_delta_domain (Σ:=Σ) (related:=lazy_delta_base_types Σ)(fst state)t u):
 exists answer,TemplateLazyDelta.compare reference(TemplateLazyDeltaBackend.same_constant universes)head argument
   t state u↦answer.
Proof.
 cut(exists answer,TemplateLazyDelta.compare reference(TemplateLazyDeltaBackend.same_constant universes)head argument
  t state u↦answer /\ (answer=Some true->accepted state t u) /\
  (reference state t u↦Some true->answer=Some true)).
 {intros[answer[computed _]]. now exists answer. }
 eapply TemplateLazyDeltaCorrectness.compare_progress with
  (domain:=fun state t u=>lazy_delta_domain (Σ:=Σ) (related:=lazy_delta_base_types Σ)(fst state)t u)
  (accepted:=fun state t u=>accepted state t u)(spine_domain:=lazy_delta_spine_domain(Σ:=Σ))
  (spine_accepted:=fun Γ xs ys=>spine_accepted Γ xs ys).
 - intros[Γ flag]a b domain. destruct flag.
   + destruct domain as[[Δ ta tb A B s r context_eq left_eq right_eq left right sl sr comparable]].
     cbn in context_eq. subst Γ a b.
     destruct(argument_ready Δ ta tb A B s r left right sl sr comparable)as[answer computed].
     exists(Some answer). split;[exact computed|].
     intro yes. injection yes as ->. exact(argument_sound _ _ _ computed).
   + exists None. split;[apply hasdef_ret|discriminate].
 - intros current_state f g x xs y ys domain same.
   pose proof(lazy_delta_initial_spine wfΣ hInj hHeads hNorm hComparison
     (related:=lazy_delta_base_types Σ) _ _ _ _ _ _ _ domain same)as spine.
   unfold TemplateLazyHead.probe_head,TemplateLazyDeltaBackend.head_state.
   destruct(TemplateLazyDeltaBackend.head_relevance declarations f)as[[|]|].
   all:eexists;split.
   all:first[apply hasdef_ret|intros current equal;try discriminate;injection equal as <-;exact spine].
 - intros current a xs b ys domain.
   destruct(lazy_delta_arguments_ready wfΣ hInj hNorm
     (related:=lazy_delta_base_types Σ) (related_base:=fun Γ A B related=>related) current a xs b ys domain)
     as[prepared[computed suitable]].
   apply hasdef_ret_inv in computed. subst prepared.
   exists(Some((current,true),current)). split;[apply hasdef_ret|].
   intros local next equal. injection equal as <- <-. exact(suitable _ _ eq_refl).
 - intros current _. constructor.
 - intros current local next a b xs ys prepared pair rest.
   unfold TemplateLazyHead.probe_argument in prepared.
   apply hasdef_ret_inv in prepared. injection prepared as <- <-. now constructor.
 - intros current_state f g x xs y ys current _ same headed pairs.
   unfold TemplateLazyHead.probe_head in headed. apply lazy_delta_head_state in headed. subst current.
   eapply lazy_delta_neutral_comparison;[exact wfΣ|exact hInj|exact hHeads|exact hNorm|exact hComparison|].
   exact(lazy_delta_application_congruence wfΣ hInj hHeads hNorm hComparison _ _ _ _ _ same pairs).
 - exact ready.
Qed.

Theorem arguments_only_ready Γ t u(ready:lazy_delta_domain (Σ:=Σ) (related:=lazy_delta_base_types Σ)Γ t u):
 exists answer,TemplateLazyHead.arguments_only declarations universes argument_compare Γ t u↦answer.
Proof.
 unfold TemplateLazyHead.arguments_only.
 destruct ((TemplateDeltaStrictFocus.abbreviation declarations universes t &&
            TemplateDeltaStrictFocus.abbreviation declarations universes u) ||
           TemplateDeltaPreference.before_arguments declarations universes t u).
 - exists None. apply hasdef_ret.
 - exact (probe_ready (Γ,false) t u ready).
Qed.
End Arguments.
End TemplateLazyHeadArguments.
