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
Local Opaque computational_image.

From MetaRocq.SafeChecker Require Import TemplateConversionFoundations
  TemplateConversionHeadRanks TemplateConversionPartialProofs TemplateConversionDeltaFreeSoundness TemplateConversionDeltaFreeApplications TemplateConversionDeltaFreeCaseSoundness TemplateConversionEnvironmentModel.
Import TemplateConversionFoundations.TemplateConversionTranslation.
Import TemplateConversionFoundations.TemplateConversionContexts.
Import TemplateDeltaFreeSource ComputationalSoundness.
From MetaRocq.UntypedSafeChecker Require Import UntypedSpineNormal.
Import TemplateConversionSplitNeutrals.TemplateConversionPartialSoundness.

Module TemplateDeltaFreeSteps.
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
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (declarations : Ast.Env.global_declarations)
 (P : forall q, template_response q -> Prop)
 (head_call : forall Γ source A answer,
   Σ ⨾ Γ ⊢ source : A -> is_relevant typing Σ Γ A -> answer <> None ->
   TemplateDeltaFreeSource.under P (TemplatePartial.call_whnf (trans_local Γ) (trans source)) answer ->
   TemplateDeltaFreeSource.result (Σ:=Σ) Γ source A answer)
 (app_step : Ast.Env.context -> Ast.term -> list Ast.term -> TemplatePartial.action Ast.term)
 (app_step_plain : forall Γ head args,
   match head with Ast.tConst _ _ => False | _ => True end ->
   app_step Γ head args =
   TemplatePartial.p_application_step declarations (template_universes Σ) Γ head args).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation invariant := P.

Variable constant_dispatch : forall Γ name instance arguments A raw,
 typing Σ Γ (mkApps (tConst name instance) arguments) A ->
 is_relevant typing Σ Γ A ->
 under invariant (app_step
   (trans_local Γ) (trans (tConst name instance))
   (map (fun a => trans a.(aa_arg)) arguments)) (Some raw) ->
 result (Σ:=Σ) Γ (mkApps (tConst name instance) arguments) A (Some raw).

Lemma decompose_app_head source : (decompose_app source).1 = app_head source.
Proof.
 unfold decompose_app. generalize (@nil app_annot).
 induction source; intro suffix; try reflexivity. apply IHsource3.
Qed.

Lemma result_strip_lifts Γ source A raw:
 Σ ⨾ Γ ⊢ source : A -> is_relevant typing Σ Γ A ->
 (forall B, Σ ⨾ Γ ⊢ strip_lifts source : B ->
   is_relevant typing Σ Γ B -> result (Σ:=Σ) Γ (strip_lifts source) B (Some raw)) ->
 result (Σ:=Σ) Γ source A (Some raw).
Proof.
 assert (retype : forall Γ source A B answer, typing Σ Γ source B ->
   result (Σ:=Σ) Γ source A answer -> result (Σ:=Σ) Γ source B answer).
 { intros Γ0 source0 A0 B answer typed0 [[target [erased [checked converted]]]].
   pose proof (conversion_retype wfΣ converted typed0) as retyped.
   apply sq. exists target. split; [exact erased|]. split; [|exact retyped].
   exact (snd (conv_typing wfΣ _ _ _ _ retyped)). }
 induction source in Γ, A, raw |- *; intros typed relevant next;
   try solve [exact (next A typed relevant)].
 - pose proof (fst (inversion_tUp typed)) as code.
   pose proof (IHsource Γ (tSort s) raw code
     (PCUICErasureNormalDeterminism.sort_relevant wfΣ code) next) as prefix.
   change (result (Σ:=Σ) Γ (TemplateDeltaFocusSource.fill
     (TemplateDeltaFocusSource.lift_context s s' TemplateDeltaFocusSource.hole) source) A (Some raw)).
   eapply (result_context wfΣ
     (TemplateDeltaFocusSource.lift_context s s' TemplateDeltaFocusSource.hole) Γ source A raw);
     [exact typed|]. intros B checked.
   exact (retype _ _ _ _ _ checked prefix).
 - destruct (ComputationalSoundness.inversion_tUpA_parts typed)
     as (na & sa & sb & D & E & k & sT & sU & stored & inside & sorted & concl & rest).
   assert (arity : PCUICAst.arity_concl source1 = Some k).
   { rw stored. exact concl. }
   assert (relevant_inner : is_relevant typing Σ Γ source1).
   { eapply (TemplateConversionPartialEndpoint.template_arity_relevant wfΣ); eassumption. }
   pose proof (IHsource2 Γ source1 raw inside relevant_inner next) as prefix.
   change (result (Σ:=Σ) Γ (TemplateDeltaFocusSource.fill
     (TemplateDeltaFocusSource.arity_lift_context source1 s' TemplateDeltaFocusSource.hole)
     source2) A (Some raw)).
   eapply (result_context wfΣ
     (TemplateDeltaFocusSource.arity_lift_context source1 s' TemplateDeltaFocusSource.hole)
     Γ source2 A raw); [exact typed|].
   intros B checked. exact (retype _ _ _ _ _ checked prefix).
Qed.

Lemma application_dispatch_plain_generic Γ source A raw_head raw_arguments raw
 (typed : Σ ⨾ Γ ⊢ source : A) (relevant : is_relevant typing Σ Γ A)
 (unlifted : match source with tUp _ _ _ => False | _ => True end)
 (head_unraised : match (decompose_app source).1 with
                  | tUpA _ _ _ => False | _ => True end)
 (ordinary : template_global_head raw_head = false)
 (decomposed : AstUtils.decompose_app (trans source) = (raw_head,raw_arguments)) :
 under invariant (app_step
   (trans_local Γ) raw_head raw_arguments) (Some raw) ->
 result (Σ:=Σ) Γ source A (Some raw).
Proof.
 intro execution.
 destruct (decompose_app source) as [head arguments] eqn:source_spine.
 pose proof (rebuilt := decompose_app_inv source_spine).
 pose proof (not_app := decompose_app_notApp _ _ _ source_spine).
 cbn in head_unraised.
 assert (head_unlifted : match head with tUp _ _ _ => False | _ => True end).
 { destruct arguments as [|argument rest].
   - cbn in rebuilt. subst source. exact unlifted.
   - rw rebuilt in typed.
     exact (TemplateConversionSimulation.typed_spine_head_not_lift wfΣ hInj hNorm
       typed ltac:(discriminate)). }
 rw (template_decompose_trans source_spine) in decomposed.
 injection decomposed as raw_head_eq raw_arguments_eq.
 assert (head_ordinary : template_global_head (template_origin_head head) = false).
 { now rw raw_head_eq. }
 assert (parts : template_origin_prefix head = [] /\ template_origin_head head = trans head).
 { destruct head; cbn [template_origin_prefix template_origin_head template_global_head isApp]
      in *; try contradiction; try discriminate; split; reflexivity. }
 destruct parts as [prefix origin].
 rw prefix origin in raw_head_eq raw_arguments_eq.
 cbn in raw_arguments_eq. subst raw_head raw_arguments.
 rw rebuilt in typed |- *.
 destruct head; try contradiction; try discriminate.
 all: cbn [template_origin_head template_global_head isApp] in head_ordinary, not_app; try discriminate.

 { cbn [trans] in execution; match type of execution with context [app_step ?g ?h ?a] => rw (app_step_plain g h a I) in execution end.
   cbn [TemplatePartial.p_application_step] in execution.
   depelim execution. apply TemplateDeltaFreeApplications.result_spine_refl. exact typed. }
 all: try solve [first [cbn [trans] in execution; match type of execution with context [app_step ?g ?h ?a] => rw (app_step_plain g h a I) in execution end;
     eapply (TemplateDeltaFreeApplications.lambda_dispatch_generic wfΣ hNorm hInj declarations P head_call);
      [exact typed|exact relevant|exact execution]
   | cbn [trans] in execution; match type of execution with context [app_step ?g ?h ?a] => rw (app_step_plain g h a I) in execution end;
     eapply (TemplateDeltaFreeApplications.fix_dispatch_generic wfΣ hNorm hInj declarations P head_call);
      [exact typed|exact relevant|exact execution]
   | exact (constant_dispatch _ _ _ _ _ _ typed relevant execution)
   | cbn [trans] in execution; match type of execution with context [app_step ?g ?h ?a] => rw (app_step_plain g h a I) in execution end;
     cbn [TemplatePartial.p_application_step] in execution;
     depelim execution; apply TemplateDeltaFreeApplications.result_spine_refl; exact typed]].
 destruct prim as [tag value]. destruct value;
 cbn [trans] in execution; match type of execution with context [app_step ?g ?h ?a] => rw (app_step_plain g h a I) in execution end;
 cbn [TemplatePartial.p_application_step] in execution;
 depelim execution; apply TemplateDeltaFreeApplications.result_spine_refl; exact typed.
Qed.
(** Pushing applied arity lifts exposes the annotated spine while preserving
    its translation. The caller therefore needs no plain-spine hypothesis. *)
Lemma application_dispatch_generic Γ source A raw_head raw_arguments raw
 (typed : Σ ⨾ Γ ⊢ source : A) (relevant : is_relevant typing Σ Γ A)
 (unlifted : match source with tUp _ _ _ => False | _ => True end)
 (ordinary : template_global_head raw_head = false)
 (decomposed : AstUtils.decompose_app (trans source) = (raw_head,raw_arguments)) :
 under invariant (app_step
   (trans_local Γ) raw_head raw_arguments) (Some raw) ->
 result (Σ:=Σ) Γ source A (Some raw).
Proof.
 intro execution.
 destruct (spine_normal wfΣ hNorm hInj source Γ A typed)
   as [normal [erased [converted plain]]].
 pose proof (snd (conv_typing wfΣ _ _ _ _ converted)) as checked_normal.
 eapply (result_conversion wfΣ); [exact converted|].
 eapply result_strip_lifts; [exact checked_normal|exact relevant|].
 intros B checked relevant_inner.
 eapply application_dispatch_plain_generic;
   [exact checked|exact relevant_inner| | |exact ordinary| |exact execution].
 - pose proof (strip_lifts_unlifted normal) as no_lift.
   destruct (strip_lifts normal); try exact I; contradiction.
 - rw decompose_app_head. exact plain.
 - rw trans_strip_lifts erased. exact decomposed.
Qed.

End Calls.

Section Source.
Context {pc : PositivityCriterion} {pst : PositivityStable}
 {cf : checker_flags} {gc : GuardChecker}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (declarations : Ast.Env.global_declarations)
 `{backend : template_split_backend declarations (template_universes Σ)}.
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation invariant := (call_invariant (Σ:=Σ) declarations).

Variable constant_dispatch : forall Γ name instance arguments A raw,
 typing Σ Γ (mkApps (tConst name instance) arguments) A ->
 is_relevant typing Σ Γ A ->
 under invariant (TemplateDeltaFree.application_step declarations universes
   (trans_local Γ) (trans (tConst name instance))
   (map (fun a => trans a.(aa_arg)) arguments)) (Some raw) ->
 result (Σ:=Σ) Γ (mkApps (tConst name instance) arguments) A (Some raw).

Lemma application_dispatch_plain Γ source A raw_head raw_arguments raw
 (typed : Σ ⨾ Γ ⊢ source : A) (relevant : is_relevant typing Σ Γ A)
 (unlifted : match source with tUp _ _ _ => False | _ => True end)
 (head_unraised : match (decompose_app source).1 with
                  | tUpA _ _ _ => False | _ => True end)
 (ordinary : template_global_head raw_head = false)
 (decomposed : AstUtils.decompose_app (trans source) = (raw_head,raw_arguments)) :
 under invariant (TemplateDeltaFree.application_step declarations universes
   (trans_local Γ) raw_head raw_arguments) (Some raw) ->
 result (Σ:=Σ) Γ source A (Some raw).
Proof. intros; eapply application_dispatch_plain_generic with (P := call_invariant (Σ:=Σ) declarations)
   (declarations := declarations)
   (app_step := TemplateDeltaFree.application_step declarations universes);
 first [exact (under_head_call declarations)|exact constant_dispatch|eassumption
  |intros ? [] ? plain; first [reflexivity|contradiction]]. Qed.

Lemma application_dispatch Γ source A raw_head raw_arguments raw
 (typed : Σ ⨾ Γ ⊢ source : A) (relevant : is_relevant typing Σ Γ A)
 (unlifted : match source with tUp _ _ _ => False | _ => True end)
 (ordinary : template_global_head raw_head = false)
 (decomposed : AstUtils.decompose_app (trans source) = (raw_head,raw_arguments)) :
 under invariant (TemplateDeltaFree.application_step declarations universes
   (trans_local Γ) raw_head raw_arguments) (Some raw) ->
 result (Σ:=Σ) Γ source A (Some raw).
Proof. intros; eapply application_dispatch_generic with (P := call_invariant (Σ:=Σ) declarations)
   (declarations := declarations)
   (app_step := TemplateDeltaFree.application_step declarations universes);
 first [exact (under_head_call declarations)|exact constant_dispatch|eassumption
  |intros ? [] ? plain; first [reflexivity|contradiction]]. Qed.

Lemma source_spine_is_app head arguments : arguments <> [] -> isApp (mkApps head arguments) = true.
Proof.
 revert head. induction arguments as [|a arguments ih]; intros head nonempty; [contradiction|].
 destruct arguments as [|b arguments]; [reflexivity|]. apply ih. discriminate.
Qed.
Lemma raw_spine_decomposes subject head prefix arguments
 (decomposed : AstUtils.decompose_app subject = (head,prefix)) :
 AstUtils.decompose_app (Ast.mkApps subject arguments) = (head,prefix ++ arguments).
Proof.
 destruct subject; cbn [AstUtils.decompose_app] in decomposed;
 injection decomposed as <- <-; destruct arguments; cbn [Ast.mkApps AstUtils.decompose_app];
 rw ?app_nil_r; reflexivity.
Qed.
Lemma application_head Γ head arguments A raw
 (typed : Σ ⨾ Γ ⊢ mkApps head arguments : A) (relevant : is_relevant typing Σ Γ A)
 (nonempty : arguments <> []) :
 under invariant (TemplateDeltaFree.whnf_application declarations universes
   (trans_local Γ) (trans head) (map (fun a => trans a.(aa_arg)) arguments)) (Some raw) ->
 result (Σ:=Σ) Γ (mkApps head arguments) A (Some raw).
Proof.
 intro execution. unfold TemplateDeltaFree.whnf_application, TemplatePartial.action_bind in execution.
 apply under_bind_inv in execution. destruct execution as [answer [first last]].
 destruct answer as [middle|]; cbn in last; [|depelim last].
 destruct (annotated_mkApps_head typed) as [X checked].
 pose proof (under_head_call declarations Γ head X (Some middle) checked
   (TemplateConversionPartialEndpoint.template_mkApps_head_relevant wfΣ hInj hNorm typed relevant checked)
   ltac:(discriminate) first) as prefix.
 destruct prefix as [[target [erased [checked' converted]]]]. injection erased as erased. subst middle.
 pose proof (ComputationalSoundness.mkApps_head_comparison_sound wfΣ Γ head target arguments
   (fun B assigned => conversion_retype wfΣ converted assigned) A typed) as whole.
 pose proof (snd (conv_typing wfΣ _ _ _ _ whole)) as typed'.
 destruct (AstUtils.decompose_app (trans target)) as [raw_head raw_prefix] eqn:decomposed.
 assert (shape : AstUtils.decompose_app (trans (mkApps target arguments)) =
   (raw_head,raw_prefix ++ map (fun a => trans a.(aa_arg)) arguments)).
 { rw trans_mkApps. exact (raw_spine_decomposes _ _ _ _ decomposed). }
 assert (source_shape : isApp (mkApps target arguments) = true).
 { exact (source_spine_is_app _ _ nonempty). }
 assert (ordinary : template_global_head raw_head = false).
 { pose proof (template_source_application_origin wfΣ hInj hNorm typed') as origin.
   destruct (template_global_head raw_head) eqn:global; [|reflexivity].
   pose proof (TemplateConversionSimulation.template_decomposed_global_not_ordinary
     _ _ _ shape global) as no_app.
   rw no_app in origin. destruct (mkApps target arguments); cbn [source_surface_core isApp] in *;
     try discriminate. }
 apply (result_conversion wfΣ _ _ _ _ _ whole).
 eapply application_dispatch; [exact typed'|exact relevant| |exact ordinary|exact shape|exact last].
 destruct (mkApps target arguments); cbn [isApp] in source_shape; try discriminate; exact I.
Qed.

Lemma application_source_plain Γ source A raw
 (typed : Σ ⨾ Γ ⊢ source : A) (relevant : is_relevant typing Σ Γ A)
 (application : isApp source = true)
 (head_unraised : match (decompose_app source).1 with
                  | tUpA _ _ _ => False | _ => True end) :
 under invariant (TemplateDeltaFree.step declarations universes
   (request_whnf (trans_local Γ) (trans source))) (Some raw) ->
 result (Σ:=Σ) Γ source A (Some raw).
Proof.
 intro execution. destruct (decompose_app source) as [head arguments] eqn:decomposed.
 pose proof (rebuilt := decompose_app_inv decomposed).
 pose proof (not_app := decompose_app_notApp _ _ _ decomposed).
 cbn in head_unraised.
 assert (nonempty : arguments <> []).
 { intro empty. subst arguments. cbn in rebuilt. subst source. congruence. }
 rw rebuilt in typed |- *.
 pose proof (no_prefix := template_application_spine_no_prefix wfΣ hInj hNorm nonempty typed head_unraised).
 rw rebuilt (template_trans_application_spine head arguments not_app no_prefix nonempty) in execution.
 exact (application_head _ _ _ _ _ typed relevant nonempty execution).
Qed.

Lemma application_source Γ source A raw
 (typed : Σ ⨾ Γ ⊢ source : A) (relevant : is_relevant typing Σ Γ A)
 (application : isApp source = true) :
 under invariant (TemplateDeltaFree.step declarations universes
   (request_whnf (trans_local Γ) (trans source))) (Some raw) ->
 result (Σ:=Σ) Γ source A (Some raw).
Proof.
 intro execution.
 assert (origin : template_ordinary_application (trans source) = true).
 { rw (template_source_application_origin wfΣ hInj hNorm typed).
   destruct source; cbn [isApp] in application; try discriminate; exact application. }
 destruct (spine_normal wfΣ hNorm hInj source Γ A typed)
   as [normal [erased [converted plain]]].
 pose proof (snd (conv_typing wfΣ _ _ _ _ converted)) as checked_normal.
 eapply (result_conversion wfΣ); [exact converted|].
 eapply (result_strip_lifts wfΣ hNorm hInj); [exact checked_normal|exact relevant|].
 intros B checked relevant_inner.
 eapply application_source_plain; [exact checked|exact relevant_inner| | |].
 - pose proof (template_source_application_origin wfΣ hInj hNorm checked) as origin_inner.
   assert (core : source_surface_core (strip_lifts normal) = strip_lifts normal).
   { pose proof (strip_lifts_unlifted normal) as no_lift.
     destruct (strip_lifts normal); try reflexivity; contradiction. }
   rw core trans_strip_lifts erased origin in origin_inner. symmetry. exact origin_inner.
 - rw decompose_app_head. exact plain.
 - rw trans_strip_lifts erased. exact execution.
Qed.

Lemma under_self_call raw_context raw_head answer
 (self : graph (TemplateDeltaFree.step declarations universes)
   (request_whnf raw_context raw_head) (Some raw_head)) :
 under invariant (TemplatePartial.call_whnf raw_context raw_head) answer -> answer = Some raw_head.
Proof.
 intro execution. cbn [TemplatePartial.call_whnf] in execution. depelim execution. depelim execution.
 symmetry. eapply (graph_functional (TemplateDeltaFree.step declarations universes)
   (request_whnf raw_context raw_head)); [exact self|exact (proj1 H)].
Qed.
Lemma inert_spine raw_context raw_head arguments answer
 (inert : match raw_head with Ast.tInd _ _ | Ast.tConstruct _ _ _ => True | _ => False end) :
 under invariant (TemplateDeltaFree.step declarations universes
   (request_whnf raw_context (Ast.mkApps raw_head arguments))) answer ->
 answer = Some (Ast.mkApps raw_head arguments).
Proof.
 destruct raw_head; try contradiction; intro execution;
 destruct arguments as [|a arguments]; cbn [Ast.mkApps TemplateDeltaFree.step] in execution |- *.
 all: try solve [depelim execution;reflexivity].
 all: unfold TemplateDeltaFree.whnf_application, TemplatePartial.action_bind in execution;
   apply under_bind_inv in execution; destruct execution as [value [first last]].
 all: lazymatch type of first with
   under _ (TemplatePartial.call_whnf _ ?term) _ =>
   assert (self : graph (TemplateDeltaFree.step declarations universes)
    (request_whnf raw_context term) (Some term)) by
     (apply orec_returns_graph; cbn [TemplateDeltaFree.step TemplatePartial.whnf_step]; constructor) end.
 all: pose proof (under_self_call _ _ _ self first) as value_eq; subst value;
   cbn [AstUtils.decompose_app TemplateDeltaFree.application_step TemplatePartial.p_application_step] in last;
   depelim last; reflexivity.
Qed.
Lemma result_retype Γ source A B answer (typed : Σ ⨾ Γ ⊢ source : B) :
 result (Σ:=Σ) Γ source A answer -> result (Σ:=Σ) Γ source B answer.
Proof.
 intros [[target [erased [checked converted]]]].
 pose proof (conversion_retype wfΣ converted typed) as retyped.
 apply sq. exists target. split;[exact erased|]. split;[|exact retyped].
 exact (snd (conv_typing wfΣ _ _ _ _ retyped)).
Qed.

Lemma primitive_follow Γ source middle A raw
 (typed : Σ ⨾ Γ ⊢ source : A) (relevant : is_relevant typing Σ Γ A)
 (step : PCUICDeepNormal.whred1 Σ Γ source middle) :
 under invariant (TemplatePartial.call_whnf (trans_local Γ) (trans middle)) (Some raw) ->
 result (Σ:=Σ) Γ source A (Some raw).
Proof.
 intro execution.
 destruct (ComputationalCertification.computation_step_sound wfΣ hNorm hInj hHeads step typed)
   as [checked converted].
 eapply (result_conversion wfΣ _ _ _ _ _ converted).
 exact (under_head_call declarations Γ middle A (Some raw) checked relevant ltac:(discriminate) execution).
Qed.
Context (environment : template_environment_view Σ declarations)
 (guard_sound : forall Δ X Y s,
 typing Σ Δ X (tSort s) -> typing Σ Δ Y (tSort s) ->
 template_execution_call (@template_split_body declarations universes backend)
  (request_compare (trans_local Δ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (trans X) (trans Y)) (Some true) ->
 ∥ convSpec0 typing Σ Δ X Y (tSort s) ∥).

Lemma step_head_success Γ source A raw
 (typed : Σ ⨾ Γ ⊢ source : A) (relevant : is_relevant typing Σ Γ A) :
 under invariant (TemplateDeltaFree.step declarations universes
   (request_whnf (trans_local Γ) (trans source))) (Some raw) ->
 result (Σ:=Σ) Γ source A (Some raw).
Proof.
 revert Γ A typed relevant. induction source; intros Γ A typed relevant execution.
 all: try solve [cbn [trans TemplateDeltaFree.step TemplatePartial.whnf_step] in execution;
   depelim execution; apply result_refl; exact typed].
 all: try solve [eapply application_source;[exact typed|exact relevant|reflexivity|exact execution]].
 all: try solve [exact (TemplateDeltaFreeApplications.projection_dispatch wfΣ hNorm hInj hHeads
   declarations _ _ _ _ _ _ _ _ typed relevant execution)].
 all: try solve [exact (TemplateDeltaFreeCaseSource.under_case wfΣ hNorm hInj
   environment guard_sound typed relevant execution)].
 - cbn [trans TemplateDeltaFree.step TemplatePartial.whnf_step] in execution.
   unfold trans_local in execution. rw nth_error_map in execution.
   destruct (nth_error Γ n) as [d|] eqn:selected; cbn in execution; [|depelim execution].
   unfold trans_decl in execution. cbn in execution.
   destruct d.(decl_body) as [value|] eqn:defined; cbn in execution.
   + eapply primitive_follow;[exact typed|exact relevant| |].
     * apply PCUICDeepNormal.dn_rel. rw selected. cbn. now rw defined.
     * rw trans_lift. exact execution.
   + depelim execution. apply result_refl. exact typed.
 - destruct (PCUICConversionBoundary.inversion_tUp typed) as [code rest].
   pose proof (IHsource Γ (tSort s) code
     (PCUICErasureNormalDeterminism.sort_relevant wfΣ code) execution) as prefix.
   change (result (Σ:=Σ) Γ (TemplateDeltaFocusSource.fill
     (TemplateDeltaFocusSource.lift_context s s' TemplateDeltaFocusSource.hole) source) A (Some raw)).
   eapply (result_context wfΣ
     (TemplateDeltaFocusSource.lift_context s s' TemplateDeltaFocusSource.hole) Γ source A raw);
     [exact typed|]. intros B checked.
   exact (result_retype _ _ _ _ _ checked prefix).
 - cbn [trans TemplateDeltaFree.step TemplatePartial.whnf_step] in execution.
   eapply primitive_follow;[exact typed|exact relevant|apply PCUICDeepNormal.dn_zeta|].
   rw trans_subst. cbn. exact execution.
 - cbn [trans] in execution.
   rw (inert_spine (trans_local Γ) (Ast.tInd ind ui) (map trans args) (Some raw) I execution).
   apply result_refl. exact typed.
 - cbn [trans] in execution.
   rw (inert_spine (trans_local Γ) (Ast.tConstruct ind n ui) (map trans args) (Some raw) I execution).
   apply result_refl. exact typed.
 - destruct prim as [tag value]. destruct value;
   cbn [trans TemplateDeltaFree.step TemplatePartial.whnf_step] in execution;
   depelim execution; apply result_refl; exact typed.
 - destruct (ComputationalSoundness.inversion_tUpA_parts typed)
     as (na & sa & sb & D & E & k & sT & sU & stored & inside & sorted & concl & rest).
   assert (arity : PCUICAst.arity_concl source1 = Some k).
   { rw stored. exact concl. }
   assert (relevant_inner : is_relevant typing Σ Γ source1).
   { eapply (TemplateConversionPartialEndpoint.template_arity_relevant wfΣ); eassumption. }
   pose proof (IHsource2 Γ source1 inside relevant_inner execution) as prefix.
   change (result (Σ:=Σ) Γ (TemplateDeltaFocusSource.fill
     (TemplateDeltaFocusSource.arity_lift_context source1 s' TemplateDeltaFocusSource.hole)
     source2) A (Some raw)).
   eapply (result_context wfΣ
     (TemplateDeltaFocusSource.arity_lift_context source1 s' TemplateDeltaFocusSource.hole)
     Γ source2 A raw); [exact typed|].
   intros B checked. exact (result_retype _ _ _ _ _ checked prefix).
 - cbn [trans TemplateDeltaFree.step TemplatePartial.whnf_step] in execution.
   eapply (primitive_follow Γ (tNat ind value) (nat_literal_view ind value));
     [exact typed|exact relevant|apply PCUICDeepNormal.dn_nat_literal|].
   change (under invariant (TemplatePartial.call_whnf (trans_local Γ)
     (trans (nat_literal_view ind value))) (Some raw)).
   unfold nat_literal_view, Ast.native_nat_constructor in *.
   destruct (NatLit.pred_view value); exact execution.
 - (* a string literal reduces to its expansion *)
   cbn [trans TemplateDeltaFree.step TemplatePartial.whnf_step] in execution.
   match goal with |- result _ (tStr ?n ?p ?x) _ _ =>
     eapply (primitive_follow Γ (tStr n p x) x);
       [exact typed|exact relevant|apply PCUICDeepNormal.dn_str_literal|exact execution] end.
Qed.

Lemma step_invariant q answer :
 under invariant (TemplateDeltaFree.step declarations universes q) answer -> invariant q answer.
Proof.
 intro execution. unfold call_invariant. split.
 - apply orec_returns_graph. eapply under_graph; [|exact execution].
   intros query value called. exact (proj1 called).
 - destruct q.
   + unfold head_preserves. intros Δ source A context_eq source_eq typed relevant.
     subst. destruct answer as [raw|]; [right|now left].
     exact (step_head_success _ _ _ _ typed relevant execution).
   + cbn [TemplateDeltaFree.step] in execution. depelim execution. depelim execution.
     exact (proj2_sig (computational_image (@template_split_body declarations universes backend) (split_local (request_infer Γ t)) h)).
   + cbn [TemplateDeltaFree.step] in execution. depelim execution. depelim execution.
     exact (proj2_sig (computational_image (@template_split_body declarations universes backend) (split_local (request_sort Γ t)) h)).
   + cbn [TemplateDeltaFree.step] in execution. depelim execution. depelim execution.
     exact (proj2_sig (computational_image (@template_split_body declarations universes backend) (split_compare Γ A s Γ A s t u) h)).
   + cbn [TemplateDeltaFree.step] in execution. depelim execution. depelim execution.
     exact (proj2_sig (computational_image (@template_split_body declarations universes backend) (split_neutral Γ Γ t u) h)).
Qed.
Theorem graph_sound q answer :
 graph (TemplateDeltaFree.step declarations universes) q answer -> invariant q answer.
Proof.
 exact (graph_induction (TemplateDeltaFree.step declarations universes) invariant step_invariant q answer).
Qed.
Theorem expose_sound Γ source A raw
 (typed : Σ ⨾ Γ ⊢ source : A) (relevant : is_relevant typing Σ Γ A) :
 TemplateDeltaFree.expose declarations universes (trans_local Γ) (trans source) ↦ Some raw ->
 result (Σ:=Σ) Γ source A (Some raw).
Proof.
 intro computed.
 pose proof (proj2 (computational_pfix_graph_iff (TemplateDeltaFree.step declarations universes)
   (request_whnf (trans_local Γ) (trans source)) (Some raw)) computed) as execution.
 destruct (proj2 (graph_sound _ _ execution) Γ source A eq_refl eq_refl typed relevant)
   as [failed|prefix]; [discriminate|exact prefix].
Qed.

End Source.
End TemplateDeltaFreeSteps.
