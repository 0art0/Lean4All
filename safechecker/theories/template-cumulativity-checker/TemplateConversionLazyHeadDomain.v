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
From MetaRocq.SafeChecker Require Import TemplateConversionLazyHead TemplateConversionLazyDeltaCompleteness.

From MetaRocq.SafeChecker Require Import TemplateConversionDeltaFree TemplateConversionTwoContexts TemplateConversionLazyHeadArguments TemplateConversionDeltaFreeCorrectness TemplateConversionDeltaFocusStrictNext TemplateConversionDeltaFocusStrictNextSoundness.
From MetaRocq.UntypedSafeChecker Require Import UntypedSource.

From MetaRocq.PCUIC Require Import PCUICConversionBoundary PCUICClosedTyp PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalSound.
From MetaRocq.SafeChecker Require Import TemplateConversionDeltaFreeTotality TemplateConversionDeltaFreeProgress.

Module TemplateLazyHeadDomain.
Section Domain.
Context {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}
 {gcc:PCUICGuardSpecification.GuardCheckerCorrect}{Σ:global_env_ext}.
Inductive domain(Γraw:Ast.Env.context)(left right:Ast.term):Prop:=
| domain_intro Γ t u A B:
 Γraw=trans_local Γ->left=trans t->right=trans u->typing Σ Γ t A->typing Σ Γ u B->
 is_relevant typing Σ Γ A->is_relevant typing Σ Γ B->lazy_delta_base_types Σ Γ A B->domain Γraw left right.

Lemma domain_initial Γ t u A B:
 typing Σ Γ t A->typing Σ Γ u B->is_relevant typing Σ Γ A->is_relevant typing Σ Γ B->
 lazy_delta_base_types Σ Γ A B->domain(trans_local Γ)(trans t)(trans u).
Proof. intros. econstructor;eassumption||reflexivity. Qed.

Lemma domain_arguments Γ t u:domain Γ t u->lazy_delta_domain (Σ:=Σ) (related:=lazy_delta_base_types Σ)Γ t u.
Proof.
 intros[Δ a b A B context_eq left_eq right_eq left right relevantL relevantR comparable].
 destruct relevantL as[s[sortedL _]]. destruct relevantR as[r[sortedR _]].
 apply sq. refine {| pair_context:=Δ;pair_left:=a;pair_right:=b;pair_left_type:=A;pair_right_type:=B;
  pair_left_sort:=s;pair_right_sort:=r;pair_context_eq:=context_eq;pair_left_eq:=left_eq;pair_right_eq:=right_eq;
  pair_left_typed:=left;pair_right_typed:=right;pair_left_sorted:=sortedL;pair_right_sorted:=sortedR;
  pair_types:=comparable |}.
Qed.

Context (wfΣ:wf Σ)(hInj:DeepTypeCtorInjStatement Σ)(hHeads:DeclarativeNeutralInjectivity Σ)
 (hNorm:TypingCertificates.DeepNormalizationIn Σ)
 (hComparison:PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ)
 {declarations:Ast.Env.global_declarations}
 `{backend:template_split_backend declarations(template_universes Σ)}
 (source:untyped_source_contract Σ declarations backend).
Local Abbreviation universes:=(template_universes Σ).

Lemma domain_expose Γ left right left' right':domain Γ left right->
 @TemplateDeltaFree.expose declarations universes backend Γ left↦Some left'->
 @TemplateDeltaFree.expose declarations universes backend Γ right↦Some right'->
 domain Γ left' right'.
Proof.
 intros[Δ t u A B context_eq left_eq right_eq typedL typedR relevantL relevantR comparable]exposedL exposedR.
 subst Γ left right.
 destruct(TemplateDeltaFreeCorrectness.expose_sound wfΣ hNorm hInj hHeads hComparison source
  Δ t A left' typedL relevantL exposedL)as[[tl[el[cl vl]]]].
 destruct(TemplateDeltaFreeCorrectness.expose_sound wfΣ hNorm hInj hHeads hComparison source
  Δ u B right' typedR relevantR exposedR)as[[ur[er[cr vr]]]].
 injection el as el. injection er as er.
 econstructor;[reflexivity|exact el|exact er|exact cl|exact cr|exact relevantL|exact relevantR|exact comparable].
Qed.

Lemma domain_next Γ left right next:domain Γ left right->
 TemplateDeltaStrictNext.next_after_probe declarations universes(left,right)=Some next->
 domain Γ next.1 next.2.
Proof.
 intros[Δ t u A B context_eq left_eq right_eq typedL typedR relevantL relevantR comparable]scheduled.
 subst Γ left right.
 destruct(TemplateDeltaStrictNextSource.next_sound wfΣ(source_constants Σ declarations backend source)
  universes t u Δ A B typedL typedR next scheduled)as[nextL nextR].
 destruct nextL as[tl[el[cl vl]]]. destruct nextR as[ur[er[cr vr]]].
 econstructor;[reflexivity|exact(eq_sym el)|exact(eq_sym er)|exact cl|exact cr|exact relevantL|exact relevantR|exact comparable].
Qed.

Lemma source_head_work Γ t A(typed:typing Σ Γ t A)(relevant:is_relevant typing Σ Γ A):
 exists retained work,TemplateDeltaFreeProgress.head_work declarations universes backend
  (trans_local Γ)(trans t)retained work.
Proof.
 destruct relevant as[s[sorted[relevant]]].
 pose proof(PCUICNormalComparisonInduction.relevant_sort_not_sprop s relevant)as nonproof.
 destruct(source_value_head_total Σ declarations backend source Γ t A s typed sorted nonproof)
  as[H[[converted normal]execution]].
 destruct(TemplateDeltaFreeTotality.finite_graph_has_work
  (@template_split_body declarations universes backend)(split_local(request_whnf(trans_local Γ)(trans t)))
  _ _ execution)as[work counted].
 exists(trans H),work. exact counted.
Qed.

Lemma domain_head_work Γ left right:domain Γ left right->
 exists retainedL retainedR workL workR,
 TemplateDeltaFreeProgress.head_work declarations universes backend Γ left retainedL workL /\
 TemplateDeltaFreeProgress.head_work declarations universes backend Γ right retainedR workR.
Proof.
 intros[Δ t u A B context_eq left_eq right_eq typedL typedR relevantL relevantR comparable].
 subst Γ left right.
 destruct(source_head_work Δ t A typedL relevantL)as[retainedL[workL leftwork]].
 destruct(source_head_work Δ u B typedR relevantR)as[retainedR[workR rightwork]].
 exists retainedL,retainedR,workL,workR. now split.
Qed.
End Domain.
End TemplateLazyHeadDomain.
