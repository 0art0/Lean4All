(* Distributed under the terms of the MIT license. *)
(** Source preservation for opaque weak-head exposure.  Recursive calls retain
    both their real execution graph and their source conversion invariant. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedProjection PCUICAnnotatedSpine PCUICConversionBoundary PCUICConversionChain PCUICWfUniverses PCUICClosedTyp.
From MetaRocq.PCUIC Require Import PCUICBranchInstantiation PCUICGlobalEnv PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalSound
  PCUICComputationalNormalSound PCUICNormalCertificate PCUICNormalInjectivity
  PCUICComputationalNormalCertification PCUICDeepNormal.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  TemplateConversionTwoContexts TemplateConversionExecution TemplateConversionDeltaFree
  TemplateConversionDeltaFocus TemplateConversionDeltaFocusSoundness
  TemplateConversionSimulations TemplateConversionDeltaHeightSoundness.
From Partial Require Import Util Partial PFix.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.
Import ListNotations.
Local Open Scope type_scope.
Set Default Goal Selector "!".

From MetaRocq.SafeChecker Require Import TemplateConversionFoundations
  TemplateConversionHeadRanks TemplateConversionPartialProofs TemplateConversionDeltaFreeSoundness.
Import TemplateConversionFoundations.TemplateConversionTranslation.
Import TemplateConversionFoundations.TemplateConversionContexts.
Import TemplateDeltaFreeSource ComputationalSoundness.

From MetaRocq.PCUIC.Conversion Require Import PCUICQuotReductRetyping PCUICErasureNormalDeterminism PCUICChainCollapse.
From MetaRocq.UntypedSafeChecker Require Import UntypedNeutralSoundness.
From MetaRocq.SafeChecker Require Import TemplateConversionDeltaFreeApplications TemplateConversionDeltaFreeQuotTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICErasureMismatch.
Import TemplateDeltaFreeApplications.
Module TemplateDeltaFreeQuotSource.
Section Source.
Context {pc : PositivityCriterion} {pst : PositivityStable}
 {cf : checker_flags} {gc : GuardChecker}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ).

Lemma constant_spine_unlifted Γ t T name instance raw_arguments
 (typed : Σ ⨾ Γ ⊢ t : T) (unlifted : strip_up t = t)
 (plain : UntypedSpineNormal.spine_plain t)
 (erased : trans t = Ast.tApp (Ast.tConst name instance) raw_arguments) :
 ∑ arguments, t = mkApps (tConst name instance) arguments ×
   map (fun a => trans a.(aa_arg)) arguments = raw_arguments.
Proof.
 destruct (ordinary_application_origin wfΣ hInj hNorm typed plain erased eq_refl)
   as [nonempty [head arguments]].
 rewrite unlifted in nonempty, head, arguments.
 pose proof (no_head_lift := spine_head_unlifted wfΣ hInj hNorm typed nonempty).
 assert (head_plain : UntypedSpineNormal.spine_plain (spine t).1).
 { unfold UntypedSpineNormal.spine_plain. rw no_head_lift spine_app_head.
   apply plain_app_head. unfold UntypedSpineNormal.spine_plain in plain.
   rw unlifted in plain. exact plain. }
 pose proof (head_source := trans_const_inv _ _ _ head_plain head).
 rewrite no_head_lift in head_source.
 exists (spine t).2. split; [|exact arguments].
 rewrite <- (spine_mkApps t) at 1. rewrite head_source. reflexivity.
Qed.

Lemma up_not_quot Γ s s' X quot instance decl arguments :
 declared_constant Σ quot decl -> decl.(cst_quot) = Some QuotType ->
 Σ ⨾ Γ ⊢ tUp s s' X : mkApps (tConst quot instance) arguments -> False.
Proof.
 intros declared kind typed.
 destruct (inversion_tUp typed) as [inside [valid ordered]].
 pose proof (chain := PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ typed
   (type_Up _ _ _ _ _ inside valid ordered)).
 destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [r sorted].
 pose proof (neutral := quot_type_spine_whne wfΣ Γ quot instance decl arguments declared kind).
 pose proof (agree := PCUICChainCollapse.chain_lagree wfΣ hNorm hInj sorted
   (TypingCertificates.dn_whnf_ne Σ Γ _ neutral) (TypingCertificates.dn_whnf_sort Σ Γ s') chain).
 depelim agree.
 2: { cbn in *. discriminate. }
 assert (core : lift_core (mkApps (tConst quot instance) arguments) =
                mkApps (tConst quot instance) arguments).
 { induction arguments using rev_ind; [reflexivity|].
   rewrite mkApps_app. reflexivity. }
 rewrite core in c. cbn in c.
 destruct (PCUICAnnotatedCumulTyping.conv_typing wfΣ Γ _ _ _ c) as [left right].
 pose proof (shape := hInj Γ _ _ _ _ _
   (TypingCertificates.dn_whnf_ne Σ Γ _ neutral)
   (TypingCertificates.dn_whnf_sort Σ Γ s') left right c).
 depelim shape.
 - rewrite H in neutral. eapply PCUICChainCollapse.certified_whne_not_sort; eassumption.
 - eapply PCUICChainCollapse.certified_whne_not_sort; eassumption.
 - match goal with l : lift_pair _ _ _ (tSort _) |- _ => depelim l end.
Qed.

Lemma arity_not_neutral Γ Y T sY s
 (sorted : Σ ⨾ Γ ⊢ Y : tSort sY) (arity : PCUICAst.arity_concl Y = Some s)
 (neutral : TypingCertificates.whne Σ Γ T) (related : Chain Σ Γ Y T) : False.
Proof.
 destruct Y; try discriminate arity.
 - pose proof (agree := PCUICChainCollapse.chain_lagree wfΣ hNorm hInj sorted
     (TypingCertificates.dn_whnf_sort Σ Γ _) (TypingCertificates.dn_whnf_ne Σ Γ _ neutral) related).
   depelim agree; [|cbn in *; discriminate].
   rw (PCUICChainCollapse.whne_core neutral) in c. cbn in c.
   destruct (conv_typing wfΣ Γ _ _ _ c) as [left right].
   pose proof (shape := hInj Γ _ _ _ _ _
     (TypingCertificates.dn_whnf_sort Σ Γ _) (TypingCertificates.dn_whnf_ne Σ Γ _ neutral)
     left right c).
   depelim shape.
   all: try solve [eapply PCUICChainCollapse.certified_whne_not_sort; eassumption].
   match goal with l : lift_pair _ _ (tSort _) _ |- _ => depelim l end.
 - pose proof (agree := PCUICChainCollapse.chain_lagree wfΣ hNorm hInj sorted
     (TypingCertificates.dn_whnf_prod Σ Γ _ _ _ _ _)
     (TypingCertificates.dn_whnf_ne Σ Γ _ neutral) related).
   depelim agree; try discriminate.
   exact (PCUICNormalSound.certified_whne_not_prod Σ Γ _ _ _ _ _ neutral).
Qed.

Lemma quot_typed_spine_plain Γ t quot instance decl arguments
 (declared : declared_constant Σ quot decl) (kind : decl.(cst_quot) = Some QuotType)
 (typed : Σ ⨾ Γ ⊢ t : mkApps (tConst quot instance) arguments) :
 UntypedSpineNormal.spine_plain t.
Proof.
 assert (unlifted : strip_up t = t).
 { destruct t; try reflexivity. exfalso. eapply up_not_quot; eassumption. }
 unfold UntypedSpineNormal.spine_plain. rw unlifted.
 unfold UntypedSpineNormal.plain. rw -spine_app_head.
 rw -(spine_mkApps t) in typed.
 destruct (spine t).1; try exact I.
 destruct (annotated_mkApps_head typed) as [U head].
 destruct (ComputationalSoundness.inversion_tUpA_parts head)
   as (na & sA & sB & A & B & s1 & sT & sU & -> & hf & hT & hc & hws & hle & hU).
 pose proof (principal := type_UpA _ _ _ _ _ _ _ _ _ _ _ _ hf hT hc
   (PCUICTyping.typing_tUpA_relevant head) hws hle hU).
 destruct (TemplateConversionSimulation.arity_spine_type wfΣ hInj hNorm
   _ _ _ _ _ _ principal hU (TemplateConversionSimulation.arity_concl_arity_up _ _) typed)
   as (Y & sY & s2 & hY & hcY & chY).
 exact (arity_not_neutral Γ Y _ sY s2 hY hcY
   (quot_type_spine_whne wfΣ Γ quot instance decl arguments declared kind) chY).
Qed.

Lemma raw_mk_spine_inverse declarations raw value
 (recognized : TemplatePartial.p_quot_mk_spine declarations raw = Some value) :
 ∑ name instance cb a b,
   raw = Ast.tApp (Ast.tConst name instance) [a;b;value] ×
   template_lookup declarations name = Some (Ast.Env.ConstantDecl cb) ×
   cb.(Ast.Env.cst_quot) = Some QuotMk.
Proof.
 destruct raw; cbn [TemplatePartial.p_quot_mk_spine AstUtils.decompose_app] in recognized;
   try discriminate.
 match type of recognized with
 | context[match ?head with _ => _ end] => destruct head
 end; try discriminate.
 match type of recognized with
 | context[match ?arguments with _ => _ end] =>
   destruct arguments as [|a [|b [|v [|extra rest]]]]
 end; try discriminate.
 match type of recognized with
 | context[template_lookup declarations ?name] =>
   destruct (template_lookup declarations name) as [[cb|md]|] eqn:lookup
 end; try discriminate.
 destruct cb.(Ast.Env.cst_quot) as [kind|] eqn:tag; try discriminate.
 destruct kind; try discriminate. injection recognized as <-.
 do 5 eexists. repeat split; eassumption || reflexivity.
Qed.

(** The lemmas suffixed [_generic] are stated for any call invariant [P] whose weak
    head answers preserve the source ([head_call]).  The unsuffixed lemmas are
    their instances at the invariant of the opaque evaluator
    ([TemplateDeltaFreeSource.call_invariant]); the oracle evaluator uses the
    generic statements at its own invariant. *)
Section Calls.
Context {declarations : Ast.Env.global_declarations}
 (P : forall q, template_response q -> Prop)
 (head_call : forall Γ source A answer,
   Σ ⨾ Γ ⊢ source : A -> is_relevant typing Σ Γ A -> answer <> None ->
   TemplateDeltaFreeSource.under P (TemplatePartial.call_whnf (trans_local Γ) (trans source)) answer ->
   TemplateDeltaFreeSource.result (Σ:=Σ) Γ source A answer).
Local Abbreviation invariant := P.

Lemma lift_redex_source_generic Γ lift u decl mk instance declmk
 n1 n2 n3 n4 n5 n6 m1 m2 m3 na sA sB domain codomain suffix A raw
 (declared : declared_constant Σ lift decl) (kind : decl.(cst_quot)=Some QuotLift)
 (declaredmk : declared_constant Σ mk declmk) (kindmk : declmk.(cst_quot)=Some QuotMk)
 (matched : n6.(aa_arg)=mkApps(tConst mk instance)[m1;m2;m3])
 (handler : quot_function_domain decl.(cst_type) u n1 n2 n3 = Some(tProd na sA sB domain codomain))
 (typed : Σ ⨾ Γ ⊢ mkApps(tConst lift u)([n1;n2;n3;n4;n5;n6]++suffix) : A)
 (relevant : is_relevant typing Σ Γ A)
 (execution : under invariant (TemplatePartial.call_whnf (trans_local Γ)
   (Ast.mkApps (trans n4.(aa_arg)) (trans m3.(aa_arg)::map(fun a=>trans a.(aa_arg))suffix))) (Some raw)) :
 result (Σ:=Σ) Γ (mkApps(tConst lift u)([n1;n2;n3;n4;n5;n6]++suffix)) A (Some raw).
Proof.
 pose proof typed as whole_typed. rewrite mkApps_app in whole_typed.
 destruct (annotated_mkApps_head whole_typed) as [T6 typed6].
 pose proof (TemplateConversionPartialEndpoint.template_mkApps_head_relevant wfΣ hInj hNorm
   whole_typed relevant typed6) as relevant6.
 assert (nonprop : Sort.is_propositional m3.(aa_scod)=false).
 { exact (TemplateDeltaFreeQuotTyping.quot_lift_payload_nonprop wfΣ hNorm hInj
     Γ lift u decl n1 n2 n3 n4 n5 n6 mk instance declmk m1 m2 m3 T6
     declared kind declaredmk kindmk matched typed6 relevant6). }
 destruct (annotated_mkApps_argument typed6 (n:=5) (a:=n6) eq_refl) as [checked6 sorted6].
 assert (matched_relevant : is_relevant typing Σ Γ n6.(aa_dom)).
 { exists n6.(aa_sdom). split; [exact sorted6|].
   constructor. exact (PCUICErasureMismatch.quot_lift_argument_relevant wfΣ hNorm hInj declared kind typed6). }
 pose (fa := mk_app_annot na sA sB domain codomain m3.(aa_arg)).
 assert (reduct_typed : typing Σ Γ (mkApps n4.(aa_arg) [fa]) T6).
 { cbn [mkApps fa]. eapply (quot_lift_reduct_retyping wfΣ hNorm hInj hHeads Γ lift u decl mk instance declmk
     n1 n2 n3 n4 n5 n6 m1 m2 m3 na sA sB domain codomain T6); eassumption. }
 assert (converted : convSpec0 typing Σ Γ
   (mkApps(tConst lift u)[n1;n2;n3;n4;n5;n6]) (mkApps n4.(aa_arg)[fa]) T6).
 { eapply conv_quot_lift with (decl:=decl) (decl':=declmk) (mk:=mk)
     (u':=instance) (m1:=m1) (m2:=m2) (m3:=m3) (fa:=fa) (args:=[]) (Tq:=n6.(aa_dom));
     eassumption || reflexivity. }
 pose proof (mkApps_head_comparison_sound wfΣ Γ _ _ suffix
   (fun B assigned=>conversion_retype wfΣ converted assigned) A whole_typed) as continued.
 eapply (result_follow_generic wfΣ P head_call); [exact relevant| |].
 - apply sq. exists (mkApps(mkApps n4.(aa_arg)[fa])suffix). split.
   + rewrite !trans_mkApps AstUtils.mkApps_app. reflexivity.
   + split; [exact (snd(conv_typing wfΣ _ _ _ _ continued))|exact continued].
 - exact execution.
Qed.

Theorem quot_lift_dispatch_generic
 (constants:template_constants_translated Σ declarations)
 Γ name instance cb arguments A raw
 (declared:declared_constant Σ name cb)(kind:cb.(cst_quot)=Some QuotLift)
 (typed:Σ ⨾ Γ ⊢ mkApps(tConst name instance)arguments : A)
 (relevant:is_relevant typing Σ Γ A):
 under invariant(TemplatePartial.p_quot_step declarations(trans_local Γ)
  (trans(tConst name instance))(trans_constant_body cb)instance
  (map(fun a=>trans a.(aa_arg))arguments)5)(Some raw)->
 result(Σ:=Σ)Γ(mkApps(tConst name instance)arguments)A(Some raw).
Proof.
 destruct arguments as[|n1 arguments];
  [cbn[TemplatePartial.p_quot_step];intro execution;depelim execution;eapply result_spine_refl;exact typed|].
 destruct arguments as[|n2 arguments];
  [cbn[TemplatePartial.p_quot_step];intro execution;depelim execution;eapply result_spine_refl;exact typed|].
 destruct arguments as[|n3 arguments];
  [cbn[TemplatePartial.p_quot_step];intro execution;depelim execution;eapply result_spine_refl;exact typed|].
 destruct arguments as[|n4 arguments];
  [cbn[TemplatePartial.p_quot_step];intro execution;depelim execution;eapply result_spine_refl;exact typed|].
 destruct arguments as[|n5 arguments];
  [cbn[TemplatePartial.p_quot_step];intro execution;depelim execution;eapply result_spine_refl;exact typed|].
 destruct arguments as[|n6 suffix];
  [cbn[TemplatePartial.p_quot_step];intro execution;depelim execution;eapply result_spine_refl;exact typed|].
 intro execution.
 pose proof typed as whole_typed.
 change(typing Σ Γ(mkApps(tConst name instance)([n1;n2;n3;n4;n5;n6]++suffix))A)in whole_typed.
 rewrite mkApps_app in whole_typed.
 destruct(annotated_mkApps_head whole_typed)as[T6 typed6].
 destruct(annotated_mkApps_argument typed6(n:=5)(a:=n6)eq_refl)as[checked6 sorted6].
 assert(argument_relevant:is_relevant typing Σ Γ n6.(aa_dom)).
 { exists n6.(aa_sdom). split;[exact sorted6|]. constructor.
   exact(PCUICErasureMismatch.quot_lift_argument_relevant wfΣ hNorm hInj declared kind typed6). }
 pose proof(TemplateConversionPartialEndpoint.template_typed_quot_relevance wfΣ hInj hNorm
  QuotLift declared kind eq_refl typed6 eq_refl checked6 argument_relevant)as relevance.
 unfold TemplatePartial.p_quot_step in execution. cbn[map nth_error]in execution.
 rewrite relevance in execution.
 cbn[TemplatePartial.action_bind TemplatePartial.lift_option orec_bind]in execution.
 apply under_bind_inv in execution.
 destruct execution as[answer[argument_execution continuation]].
 destruct answer as[exposed|];cbn in continuation;[|depelim continuation].
 pose proof(head_call Γ n6.(aa_arg)n6.(aa_dom)(Some exposed)
   checked6 argument_relevant ltac:(discriminate)argument_execution)as prefix.
 destruct prefix as[[target[erased[checked_target converted]]]].
 injection erased as erased. subst exposed.
 pose(replacement:=mk_app_annot n6.(aa_name)n6.(aa_sdom)n6.(aa_scod)n6.(aa_dom)n6.(aa_cod)target).
 pose(newargs:=[n1;n2;n3;n4;n5;replacement]++suffix).
 pose proof(mkApps_argument_comparison_sound wfΣ (pre:=[n1;n2;n3;n4;n5]) (a:=n6) (suffix:=suffix) typed
  (fun B assigned=>conversion_retype wfΣ converted assigned))as whole.
 change(convSpec0 typing Σ Γ(mkApps(tConst name instance)(n1::n2::n3::n4::n5::n6::suffix))
   (mkApps(tConst name instance)newargs)A)in whole.
 pose proof(snd(conv_typing wfΣ _ _ _ _ whole))as typed_new.
 eapply result_conversion;[exact wfΣ|exact whole|].
 destruct(TemplatePartial.p_quot_mk_spine declarations(trans target))as[payload|]eqn:recognized.
 2:{ depelim continuation. eapply result_spine_refl;exact typed_new. }
 destruct(raw_mk_spine_inverse declarations _ _ recognized)
   as[mk[inst[rawcb[r1[r2[raw_shape[lookup_mk raw_kind]]]]]]].
 destruct(snd constants mk rawcb lookup_mk)as[declmk[declared_mk raw_translation]].
 subst rawcb. change(declmk.(cst_quot)=Some QuotMk)in raw_kind.
 pose proof typed_new as split_new. unfold newargs in split_new. rewrite mkApps_app in split_new.
 destruct(annotated_mkApps_head split_new)as[Tnew prefix_new].
 destruct(TemplateDeltaFreeQuotTyping.quot_lift_argument_principal wfΣ hNorm hInj
   Γ name instance cb n1 n2 n3 n4 n5 replacement Tnew declared kind prefix_new)
  as[quot[declq[qinstance[qargs[declared_q[kind_q principal_target]]]]]].
 cbn[replacement]in principal_target.
 assert(unlifted:strip_up target=target).
 { destruct target;try reflexivity. exfalso. eapply up_not_quot;eassumption. }
 pose proof (quot_typed_spine_plain Γ target quot qinstance declq qargs
   declared_q kind_q principal_target) as plain_target.
 destruct(constant_spine_unlifted Γ target _ mk inst _ principal_target unlifted plain_target raw_shape)
   as[mkargs[target_shape erased_mkargs]].
 destruct mkargs as[|m1[|m2[|m3[|extra rest]]]];cbn in erased_mkargs;try discriminate.
 injection erased_mkargs as erased1 erased2 erased_payload.
 subst target.
 assert(handler:∑ na sA sB domain codomain,
  quot_function_domain cb.(cst_type)instance n1 n2 n3=Some(tProd na sA sB domain codomain)).
 { destruct(quot_declared_schema wfΣ declared kind)
    as[q[m[e[declq0[dq hq schema hun hm hrq hrm]]]]].
   unfold quot_function_domain. rewrite schema. cbn[quot_type]. repeat eexists;reflexivity. }
 destruct handler as[na[sA[sB[domain[codomain handler]]]]].
 eapply(lift_redex_source_generic Γ name instance cb mk inst declmk n1 n2 n3 n4 n5 replacement
   m1 m2 m3 na sA sB domain codomain suffix A raw declared kind declared_mk raw_kind
   eq_refl handler typed_new relevant).
 rewrite erased_payload. exact continuation.
Qed.

End Calls.

Section Reference.
Context {declarations : Ast.Env.global_declarations}
 `{backend : template_split_backend declarations (template_universes Σ)}.
Local Abbreviation invariant := (call_invariant (Σ:=Σ) declarations).

Lemma lift_redex_source Γ lift u decl mk instance declmk
 n1 n2 n3 n4 n5 n6 m1 m2 m3 na sA sB domain codomain suffix A raw
 (declared : declared_constant Σ lift decl) (kind : decl.(cst_quot)=Some QuotLift)
 (declaredmk : declared_constant Σ mk declmk) (kindmk : declmk.(cst_quot)=Some QuotMk)
 (matched : n6.(aa_arg)=mkApps(tConst mk instance)[m1;m2;m3])
 (handler : quot_function_domain decl.(cst_type) u n1 n2 n3 = Some(tProd na sA sB domain codomain))
 (typed : Σ ⨾ Γ ⊢ mkApps(tConst lift u)([n1;n2;n3;n4;n5;n6]++suffix) : A)
 (relevant : is_relevant typing Σ Γ A)
 (execution : under invariant (TemplatePartial.call_whnf (trans_local Γ)
   (Ast.mkApps (trans n4.(aa_arg)) (trans m3.(aa_arg)::map(fun a=>trans a.(aa_arg))suffix))) (Some raw)) :
 result (Σ:=Σ) Γ (mkApps(tConst lift u)([n1;n2;n3;n4;n5;n6]++suffix)) A (Some raw).
Proof. intros; eapply lift_redex_source_generic with (P := call_invariant (Σ:=Σ) declarations); first [exact (under_head_call declarations)|eassumption]. Qed.

Theorem quot_lift_dispatch
 (constants:template_constants_translated Σ declarations)
 Γ name instance cb arguments A raw
 (declared:declared_constant Σ name cb)(kind:cb.(cst_quot)=Some QuotLift)
 (typed:Σ ⨾ Γ ⊢ mkApps(tConst name instance)arguments : A)
 (relevant:is_relevant typing Σ Γ A):
 under invariant(TemplatePartial.p_quot_step declarations(trans_local Γ)
  (trans(tConst name instance))(trans_constant_body cb)instance
  (map(fun a=>trans a.(aa_arg))arguments)5)(Some raw)->
 result(Σ:=Σ)Γ(mkApps(tConst name instance)arguments)A(Some raw).
Proof. intros; eapply quot_lift_dispatch_generic with (P := call_invariant (Σ:=Σ) declarations); first [exact (under_head_call declarations)|eassumption]. Qed.

End Reference.
End Source.
End TemplateDeltaFreeQuotSource.
