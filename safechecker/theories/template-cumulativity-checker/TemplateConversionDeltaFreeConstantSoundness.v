(* Distributed under the terms of the MIT license. *)
(** Source preservation for opaque weak-head exposure.  Recursive calls retain
    both their real execution graph and their source conversion invariant. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedProjection PCUICAnnotatedSpine PCUICConversionBoundary PCUICWfUniverses PCUICClosedTyp.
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

From MetaRocq.PCUIC.Conversion Require Import PCUICErasureNormalDeterminism.
From MetaRocq.SafeChecker Require Import TemplateConversionDeltaFreeApplications.
Import TemplateConversionFoundations.TemplateConversionEnvironment.

Module TemplateDeltaFreeConstantSource.
(** The lemmas suffixed [_generic] are stated for any call invariant [P] whose weak
    head answers preserve the source ([head_call]).  The unsuffixed lemmas are
    their instances at the invariant of the opaque evaluator
    ([TemplateDeltaFreeSource.call_invariant]); the oracle evaluator uses the
    generic statements at its own invariant. *)
Section Calls.
Context {pc : PositivityCriterion} {pst : PositivityStable}
 {cf : checker_flags} {gc : GuardChecker}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hInj : DeepTypeCtorInjStatement Σ)
 {declarations : Ast.Env.global_declarations}
 (P : forall q, template_response q -> Prop)
 (head_call : forall Γ source A answer,
   Σ ⨾ Γ ⊢ source : A -> is_relevant typing Σ Γ A -> answer <> None ->
   TemplateDeltaFreeSource.under P (TemplatePartial.call_whnf (trans_local Γ) (trans source)) answer ->
   TemplateDeltaFreeSource.result (Σ:=Σ) Γ source A answer)
 (constants : template_constants_translated Σ declarations).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation invariant := P.

Lemma quot_ind_dispatch_generic Γ name instance cb arguments A raw
 (declared : declared_constant Σ name cb) (kind : cb.(cst_quot)=Some QuotInd)
 (typed : Σ ⨾ Γ ⊢ mkApps (tConst name instance) arguments : A)
 (relevant : is_relevant typing Σ Γ A) :
 under invariant (TemplatePartial.p_quot_step declarations (trans_local Γ)
   (trans(tConst name instance)) (trans_constant_body cb) instance
   (map (fun a=>trans a.(aa_arg)) arguments) 4) (Some raw) ->
 result (Σ:=Σ) Γ (mkApps(tConst name instance) arguments) A (Some raw).
Proof.
 destruct arguments as [|a1 arguments];
   [cbn [TemplatePartial.p_quot_step]; intro execution; depelim execution;
     eapply TemplateDeltaFreeApplications.result_spine_refl; exact typed|].
 destruct arguments as [|a2 arguments];
   [cbn [TemplatePartial.p_quot_step]; intro execution; depelim execution;
     eapply TemplateDeltaFreeApplications.result_spine_refl; exact typed|].
 destruct arguments as [|a3 arguments];
   [cbn [TemplatePartial.p_quot_step]; intro execution; depelim execution;
     eapply TemplateDeltaFreeApplications.result_spine_refl; exact typed|].
 destruct arguments as [|a4 arguments];
   [cbn [TemplatePartial.p_quot_step]; intro execution; depelim execution;
     eapply TemplateDeltaFreeApplications.result_spine_refl; exact typed|].
 destruct arguments as [|a5 arguments];
   [cbn [TemplatePartial.p_quot_step]; intro execution; depelim execution;
     eapply TemplateDeltaFreeApplications.result_spine_refl; exact typed|].
 intro execution. exfalso.
 change (typing Σ Γ (mkApps (tConst name instance) ([a1;a2;a3;a4;a5]++arguments)) A) in typed.
 rewrite mkApps_app in typed.
 destruct (annotated_mkApps_head typed) as [X checked].
 pose proof (TemplateConversionPartialEndpoint.template_mkApps_head_relevant
   wfΣ hInj hNorm typed relevant checked) as prefix_relevant.
 exact (PCUICErasureNormalDeterminism.quot_ind_relevant_absurd wfΣ hNorm hInj
   declared kind checked prefix_relevant).
Qed.

Variable quot_lift_dispatch : forall Γ name instance cb arguments A raw,
 declared_constant Σ name cb -> cb.(cst_quot)=Some QuotLift ->
 typing Σ Γ (mkApps(tConst name instance) arguments) A ->
 is_relevant typing Σ Γ A ->
 under invariant (TemplatePartial.p_quot_step declarations (trans_local Γ)
   (trans(tConst name instance)) (trans_constant_body cb) instance
   (map (fun a=>trans a.(aa_arg)) arguments) 5) (Some raw) ->
 result (Σ:=Σ) Γ (mkApps(tConst name instance) arguments) A (Some raw).

Theorem constant_dispatch_generic Γ name instance arguments A raw
 (typed : Σ ⨾ Γ ⊢ mkApps(tConst name instance) arguments : A)
 (relevant : is_relevant typing Σ Γ A) :
 under invariant (TemplatePartial.p_application_step declarations universes
   (trans_local Γ) (trans(tConst name instance))
   (map (fun a=>trans a.(aa_arg)) arguments)) (Some raw) ->
 result (Σ:=Σ) Γ (mkApps(tConst name instance) arguments) A (Some raw).
Proof.
 intro execution.
 destruct (annotated_mkApps_head typed) as [X checked].
 destruct (inversion_Const_parts checked) as [cb [declared consistent]].
 pose proof (fst constants name cb declared) as found.
 cbn [trans TemplatePartial.p_application_step] in execution.
   destruct (template_quot_registered universes name) eqn:registered.
   + rewrite found in execution. cbn [trans_constant_body Ast.Env.cst_body Ast.Env.cst_quot] in execution.
     destruct (PE.cst_quot cb) as [qkind|] eqn:kind.
     * destruct qkind.
       all: try (depelim execution; eapply TemplateDeltaFreeApplications.result_spine_refl; exact typed).
       -- exact (quot_lift_dispatch Γ name instance cb arguments A raw declared kind typed relevant execution).
       -- exact (quot_ind_dispatch_generic Γ name instance cb arguments A raw declared kind typed relevant execution).
     * depelim execution. eapply TemplateDeltaFreeApplications.result_spine_refl; exact typed.
   + depelim execution. eapply TemplateDeltaFreeApplications.result_spine_refl; exact typed.
Qed.
End Calls.

Section Source.
Context {pc : PositivityCriterion} {pst : PositivityStable}
 {cf : checker_flags} {gc : GuardChecker}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hInj : DeepTypeCtorInjStatement Σ)
 {declarations : Ast.Env.global_declarations}
 `{backend : template_split_backend declarations (template_universes Σ)}
 (constants : template_constants_translated Σ declarations).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation invariant := (call_invariant (Σ:=Σ) declarations).

Lemma quot_ind_dispatch Γ name instance cb arguments A raw
 (declared : declared_constant Σ name cb) (kind : cb.(cst_quot)=Some QuotInd)
 (typed : Σ ⨾ Γ ⊢ mkApps (tConst name instance) arguments : A)
 (relevant : is_relevant typing Σ Γ A) :
 under invariant (TemplatePartial.p_quot_step declarations (trans_local Γ)
   (trans(tConst name instance)) (trans_constant_body cb) instance
   (map (fun a=>trans a.(aa_arg)) arguments) 4) (Some raw) ->
 result (Σ:=Σ) Γ (mkApps(tConst name instance) arguments) A (Some raw).
Proof. intros; eapply quot_ind_dispatch_generic with (P := call_invariant (Σ:=Σ) declarations); first [exact (under_head_call declarations)|eassumption]. Qed.

Variable quot_lift_dispatch : forall Γ name instance cb arguments A raw,
 declared_constant Σ name cb -> cb.(cst_quot)=Some QuotLift ->
 typing Σ Γ (mkApps(tConst name instance) arguments) A ->
 is_relevant typing Σ Γ A ->
 under invariant (TemplatePartial.p_quot_step declarations (trans_local Γ)
   (trans(tConst name instance)) (trans_constant_body cb) instance
   (map (fun a=>trans a.(aa_arg)) arguments) 5) (Some raw) ->
 result (Σ:=Σ) Γ (mkApps(tConst name instance) arguments) A (Some raw).

Theorem constant_dispatch Γ name instance arguments A raw
 (typed : Σ ⨾ Γ ⊢ mkApps(tConst name instance) arguments : A)
 (relevant : is_relevant typing Σ Γ A) :
 under invariant (TemplateDeltaFree.application_step declarations universes
   (trans_local Γ) (trans(tConst name instance))
   (map (fun a=>trans a.(aa_arg)) arguments)) (Some raw) ->
 result (Σ:=Σ) Γ (mkApps(tConst name instance) arguments) A (Some raw).
Proof.
 intro execution.
 destruct (annotated_mkApps_head typed) as [X checked].
 destruct (inversion_Const_parts checked) as [cb [declared consistent]].
 pose proof (fst constants name cb declared) as found.
 cbn [trans TemplateDeltaFree.application_step] in execution.
 rewrite found in execution. cbn [trans_constant_body Ast.Env.cst_body Ast.Env.cst_quot] in execution.
 destruct (PE.cst_body cb) eqn:body.
 - cbn in execution. depelim execution. eapply TemplateDeltaFreeApplications.result_spine_refl; exact typed.
 - eapply constant_dispatch_generic with (P := call_invariant (Σ:=Σ) declarations);
     first [exact (under_head_call declarations)|exact quot_lift_dispatch|eassumption].
Qed.
End Source.
End TemplateDeltaFreeConstantSource.
