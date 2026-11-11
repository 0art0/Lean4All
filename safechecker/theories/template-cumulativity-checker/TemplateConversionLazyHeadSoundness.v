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
Local Opaque computational_image TemplateDeltaFree.expose TemplateLazyHead.arguments_only.
Module TemplateLazyHeadSource.
Section Source.
Context {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}
 {gcc:PCUICGuardSpecification.GuardCheckerCorrect}{Σ:global_env_ext}
 (wfΣ:wf Σ)(hInj:DeepTypeCtorInjStatement Σ)(hHeads:DeclarativeNeutralInjectivity Σ)
 (hNorm:TypingCertificates.DeepNormalizationIn Σ)
 (hComparison:PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ)
 {declarations:Ast.Env.global_declarations}
 `{backend:template_split_backend declarations(template_universes Σ)}
 (source:untyped_source_contract Σ declarations backend)
 (argument_compare:Ast.Env.context->Ast.term->Ast.term->partial(option bool))
 (argument_sound:forall Γ t u,argument_compare Γ t u↦Some true->lazy_delta_comparison_sound(Σ:=Σ)Γ t u).
Local Abbreviation universes:=(template_universes Σ).
Local Abbreviation body:=(@TemplateLazyHead.step declarations universes backend argument_compare).

Inductive under(P:forall q:TemplateLazyHead.query,option bool->Prop){X:Type}:
 orec TemplateLazyHead.query TemplateLazyHead.response X->X->Prop:=
| under_ret x:under P(o_ret x)x
| under_guard(Q:hProp)k result(h:Q):under P(k h)result->under P(o_grd Q k)result
| under_call q k value result:P q value->under P(k value)result->under P(o_rec q k)result.
Derive Signature for under.

Lemma bind_inv P {X Y}(tree:orec TemplateLazyHead.query TemplateLazyHead.response X)
 (k:X->orec TemplateLazyHead.query TemplateLazyHead.response Y)result:
 under P(orec_bind tree k)result->exists value,under P tree value/\under P(k value)result.
Proof.
 induction tree as[x|Q k' IH|q k' IH];cbn;intro execution.
 - exists x. split;[constructor|exact execution].
 - depelim execution. destruct(IH h execution)as[x[first last]]. exists x. split;[econstructor;exact first|exact last].
 - depelim execution. destruct(IH value execution)as[x[first last]]. exists x. split;[econstructor;eassumption|exact last].
Qed.
Lemma observe_inv P {X}(p:partial X)value:
 under P(TemplateLazyHead.observe p)value->p↦value.
Proof.
 intro execution. depelim execution. depelim execution. split;[exact h|]. intro ready. apply unique_value.
Qed.

Definition comparison Γraw left right:=
 forall Γ t u,Γraw=trans_local Γ->left=trans t->right=trans u->
 forall A B,typing Σ Γ t A->typing Σ Γ u B->
 is_relevant typing Σ Γ A->is_relevant typing Σ Γ B->comparable_types(Σ:=Σ)Γ A B->
 TemplateConversionSimulations.TemplateConversionJoin.template_erased_join Σ Γ Γ t u.
Definition invariant(q:TemplateLazyHead.query)(answer:option bool):Prop:=
 answer=Some true->comparison q.1 q.2.1 q.2.2.

Lemma join_prefix Γ t u t' u' A B
 (left:convSpec0 typing Σ Γ t t' A)(right:convSpec0 typing Σ Γ u u' B):
 TemplateConversionSimulations.TemplateConversionJoin.template_erased_join Σ Γ Γ t' u'->
 TemplateConversionSimulations.TemplateConversionJoin.template_erased_join Σ Γ Γ t u.
Proof.
 intros joined C D checkedL checkedR.
 pose proof(conversion_retype wfΣ left checkedL)as prefixL.
 pose proof(conversion_retype wfΣ right checkedR)as prefixR.
 destruct(joined C D(snd(conv_typing wfΣ _ _ _ _ prefixL))(snd(conv_typing wfΣ _ _ _ _ prefixR)))
  as[[x[y[convertedL[convertedR erased]]]]].
 apply sq. exists x,y. split;[|split].
 - eapply conv_Trans;[exact(typing_closed_context checkedL)|exact prefixL|exact convertedL].
 - eapply conv_Trans;[exact(typing_closed_context checkedR)|exact prefixR|exact convertedR].
 - exact erased.
Qed.

Lemma step_sound q answer:under invariant(body q)answer->invariant q answer.
Proof.
 destruct q as[Γraw[left right]]. intros execution accepted. subst answer.
 intros Γ t u context_eq left_eq right_eq A B typedL typedR relevantL relevantR comparable.
 cbn in context_eq,left_eq,right_eq. subst Γraw left right.
 unfold TemplateLazyHead.step in execution.
 apply bind_inv in execution. destruct execution as[left[exposedL continuation]].
 apply observe_inv in exposedL.
 destruct left as[l|];[|depelim continuation].
 apply bind_inv in continuation. destruct continuation as[right[exposedR continuation]].
 apply observe_inv in exposedR.
 destruct right as[r|];[|depelim continuation].
 destruct(TemplateDeltaFreeCorrectness.expose_sound wfΣ hNorm hInj hHeads hComparison source
   Γ t A l typedL relevantL exposedL)as[[t'[erasedL[checkedL convertedL]]]].
 destruct(TemplateDeltaFreeCorrectness.expose_sound wfΣ hNorm hInj hHeads hComparison source
   Γ u B r typedR relevantR exposedR)as[[u'[erasedR[checkedR convertedR]]]].
 injection erasedL as erasedL. injection erasedR as erasedR. subst l r.
 eapply join_prefix;[exact convertedL|exact convertedR|].
 destruct(template_partial_shortcut(trans t')(trans u'))eqn:shortcut.
 - exact(shortcut_sound wfΣ hInj hNorm _ _ _ shortcut eq_refl Γ t' u' eq_refl eq_refl eq_refl
    A B checkedL checkedR comparable).
 - apply bind_inv in continuation. destruct continuation as[probed[compared continuation]].
   apply observe_inv in compared.
   destruct probed as[[|]|].
   { exact(heterogeneous_join wfΣ
       (TemplateLazyHeadArguments.arguments_only_sound wfΣ hInj hHeads hNorm hComparison
          argument_compare argument_sound _ _ _ compared eq_refl Γ t' u' eq_refl eq_refl eq_refl)). }
   all:destruct(TemplateDeltaStrictNext.next_after_probe declarations universes(trans t',trans u'))as[next|]eqn:scheduled;
     [|depelim continuation].
   all:destruct(TemplateDeltaStrictNextSource.next_sound wfΣ(source_constants Σ declarations backend source)
     universes t' u' Γ A B checkedL checkedR next scheduled)as[nextL nextR].
   all:destruct nextL as[tl[el[cl vl]]];destruct nextR as[ur[er[cr vr]]].
   all:depelim continuation;depelim continuation.
   all:eapply join_prefix;[exact vl|exact vr|].
   all:exact(H eq_refl Γ tl ur eq_refl(eq_sym el)(eq_sym er)A B cl cr relevantL relevantR comparable).
Qed.

Lemma graph_under q tree answer:
 orec_graph body(a:=q)tree answer->under invariant tree answer.
Proof.
 intro execution. induction execution.
 - constructor.
 - econstructor. exact IHexecution.
 - econstructor;[exact(step_sound _ _ IHexecution1)|exact IHexecution2].
Qed.
Theorem graph_sound q answer:graph body q answer->invariant q answer.
Proof. intro execution. apply step_sound. exact(graph_under _ _ _ execution). Qed.

Theorem run_sound Γ t u A B
 (left:typing Σ Γ t A)(right:typing Σ Γ u B)
 (relevantL:is_relevant typing Σ Γ A)(relevantR:is_relevant typing Σ Γ B)
 (comparable:comparable_types(Σ:=Σ)Γ A B):
 @TemplateLazyHead.run declarations universes backend argument_compare(trans_local Γ)(trans t)(trans u)↦Some true->
 TemplateConversionSimulations.TemplateConversionJoin.template_erased_join Σ Γ Γ t u.
Proof.
 intro computed. pose proof(graph_sound _ _(proj2(computational_pfix_graph_iff body _ _)computed))as sound.
 exact(sound eq_refl Γ t u eq_refl eq_refl eq_refl A B left right relevantL relevantR comparable).
Qed.
End Source.
End TemplateLazyHeadSource.
