(* Distributed under the terms of the MIT license. *)
(** Source preservation for opaque weak-head exposure.  Recursive calls retain
    both their real execution graph and their source conversion invariant. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedSpine PCUICConversionBoundary PCUICWfUniverses PCUICClosedTyp.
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

Module TemplateDeltaFreeSource.

(** A semantic execution keeps call annotations independent of any chosen
    reference evaluator. *)
Inductive under (P : forall q, template_response q -> Prop) {X : Type} :
 orec template_request template_response X -> X -> Prop :=
| under_ret x : under P (o_ret x) x
| under_guard (Q : hProp) k result (h : Q) :
    under P (k h) result -> under P (o_grd Q k) result
| under_call q k value result :
    P q value -> under P (k value) result -> under P (o_rec q k) result.
Derive Signature for under.

Section SemanticGraph.
Context (body : forall q, orec template_request template_response (template_response q))
 (P : forall q, template_response q -> Prop).
Lemma under_graph {X} tree (result : X)
 (calls : forall q answer, P q answer -> graph body q answer) :
 under P tree result -> orec_returns body tree result.
Proof.
 intro execution. induction execution.
 - apply returns_ret.
 - econstructor. exact IHexecution.
 - econstructor; [apply calls; exact H|exact IHexecution].
Qed.
Lemma under_bind {X Y} (tree : orec template_request template_response X)
 (k : X -> orec template_request template_response Y) x result :
 under P tree x -> under P (k x) result -> under P (orec_bind tree k) result.
Proof.
 intros first. induction first; cbn; intro last.
 - exact last.
 - econstructor. exact (IHfirst last).
 - econstructor; [exact H|exact (IHfirst last)].
Qed.
Lemma under_bind_inv {X Y} (tree : orec template_request template_response X)
 (k : X -> orec template_request template_response Y) result :
 under P (orec_bind tree k) result ->
 exists x, under P tree x /\ under P (k x) result.
Proof.
 induction tree as [x|Q k' ih|q k' ih]; cbn; intro execution.
 - exists x. split; [constructor|exact execution].
 - depelim execution. destruct (ih h execution) as [x [first last]].
   exists x. split; [econstructor; exact first|exact last].
 - depelim execution. destruct (ih value execution) as [x [first last]].
   exists x. split; [econstructor; eassumption|exact last].
Qed.
Lemma graph_under
 (step_sound : forall q answer, under P (body q) answer -> P q answer)
 q tree answer : orec_graph body (a := q) tree answer -> under P tree answer.
Proof.
 intro execution. induction execution.
 - constructor.
 - econstructor. exact IHexecution.
 - econstructor; [exact (step_sound _ _ IHexecution1)|exact IHexecution2].
Qed.
Theorem graph_induction
 (step_sound : forall q answer, under P (body q) answer -> P q answer)
 q answer : graph body q answer -> P q answer.
Proof. intro execution. apply step_sound. exact (graph_under step_sound _ _ _ execution). Qed.
End SemanticGraph.

Section Runtime.
Context (declarations : Ast.Env.global_declarations)
 (universes : template_universe_comparison)
 `{backend : template_split_backend declarations universes}.
Local Abbreviation body := (TemplateDeltaFree.step declarations universes).
Lemma expose_graph Γ term answer :
 graph body (request_whnf Γ term) answer ->
 TemplateDeltaFree.expose declarations universes Γ term ↦ answer.
Proof. exact (proj1 (computational_pfix_graph_iff body _ answer)). Qed.
Lemma expose_retained_step Γ term answer
 (retained : match term with Ast.tConst _ _ | Ast.tApp _ _ => False | _ => True end) :
 orec_returns body (TemplatePartial.whnf_step declarations universes Γ term) answer ->
 graph body (request_whnf Γ term) answer.
Proof.
 intro execution. apply (orec_returns_graph body).
 destruct term; try contradiction; exact execution.
Qed.
Lemma reference_call q answer
 (not_head : match q with request_whnf _ _ => False | _ => True end) :
 TemplateDeltaFree.local_reference declarations universes q ↦ answer ->
 graph body q answer.
Proof.
 intros [ready computed]. apply (orec_returns_graph body).
 destruct q; try contradiction; cbn [TemplateDeltaFree.step].
 all: econstructor 2 with (h := ready); rewrite (computed ready); constructor.
Qed.
End Runtime.

Section Source.
Context {pc : PositivityCriterion} {pst : PositivityStable}
 {cf : checker_flags} {gc : GuardChecker}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ).

Definition result Γ source A (answer : option Ast.term) : Prop :=
 ∥ ∑ target, ((answer = Some (trans target)) * (typing Σ Γ target A *
   convSpec0 typing Σ Γ source target A))%type ∥.
Lemma result_refl Γ source A (typed : typing Σ Γ source A) :
 result Γ source A (Some (trans source)).
Proof. apply sq. exists source. split; [reflexivity|split; [exact typed|now apply conv_Refl]]. Qed.
Lemma result_conversion Γ source middle A answer
 (first : convSpec0 typing Σ Γ source middle A) :
 result Γ middle A answer -> result Γ source A answer.
Proof.
 intros [[target [erased [typed last]]]]. apply sq. exists target.
 split; [exact erased|split; [exact typed|]].
 eapply conv_Trans; [|exact first|exact last].
 exact (typing_closed_context (fst (conv_typing wfΣ _ _ _ _ first))).
Qed.
Lemma result_context inside Γ subject A raw
 (typed : typing Σ Γ (TemplateDeltaFocusSource.fill inside subject) A)
 (converted : forall B, typing Σ Γ subject B -> result Γ subject B (Some raw)) :
 result Γ (TemplateDeltaFocusSource.fill inside subject) A
   (Some (TemplateDeltaFocus.plug (TemplateDeltaFocusSource.erase inside) raw)).
Proof.
 destruct (TemplateDeltaFocusSource.hole_typed inside Γ subject A typed) as [B checked].
 destruct (converted B checked) as [[replacement [erased [checkedReplacement step]]]].
 injection erased as erased.
 assert (whole : convSpec0 typing Σ Γ
   (TemplateDeltaFocusSource.fill inside subject)
   (TemplateDeltaFocusSource.fill inside replacement) A).
 { apply (TemplateDeltaFocusSource.fill_conversion wfΣ); [|exact typed].
   intros T typedAtT. exact (conversion_retype wfΣ step typedAtT). }
 apply sq. exists (TemplateDeltaFocusSource.fill inside replacement).
 split; [rewrite TemplateDeltaFocusSource.erase_fill; now rewrite <- erased|].
 split; [exact (snd (conv_typing wfΣ _ _ _ _ whole))|exact whole].
Qed.

Context (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ).
Lemma result_step Γ source middle A answer
 (typed : typing Σ Γ source A) (step : PCUICDeepNormal.whred1 Σ Γ source middle) :
 result Γ middle A answer -> result Γ source A answer.
Proof.
 intro continued.
 destruct (ComputationalCertification.computation_step_sound wfΣ hNorm hInj hHeads step typed)
   as [checked converted].
 exact (result_conversion Γ source middle A answer converted continued).
Qed.

(** A non-global raw head has an annotated source spine when the annotated
    head contains no arity lift. Such a lift can erase an additional argument
    prefix, so this shape lemma records the head condition explicitly.
    Saturated source globals are excluded by the raw head, and typing excludes
    ordinary universe lifts in the function position. *)
Lemma ordinary_spine_origin Γ source A raw_head raw_arguments
 (typed : typing Σ Γ source A)
 (unlifted : match source with tUp _ _ _ => False | _ => True end)
 (head_unraised : match (decompose_app source).1 with
                  | tUpA _ _ _ => False | _ => True end)
 (ordinary : TemplateConversionSpine.template_global_head raw_head = false)
 (decomposed : AstUtils.decompose_app (trans source) = (raw_head,raw_arguments)) :
 ∑ head arguments,
   (source = mkApps head arguments) *
   ((trans head = raw_head) *
     (map (fun a => trans a.(aa_arg)) arguments = raw_arguments)).
Proof.
 destruct (decompose_app source) as [head arguments] eqn:source_spine.
 pose proof (rebuilt := decompose_app_inv source_spine).
 pose proof (not_app := decompose_app_notApp _ _ _ source_spine).
 cbn in head_unraised.
 assert (head_unlifted : match head with tUp _ _ _ => False | _ => True end).
 { destruct arguments as [|argument rest].
   - cbn in rebuilt. subst source. exact unlifted.
   - rewrite rebuilt in typed.
     exact (TemplateConversionSimulation.typed_spine_head_not_lift wfΣ hInj hNorm
       typed ltac:(discriminate)). }
 rewrite (TemplateConversionSpine.template_decompose_trans source_spine) in decomposed.
 injection decomposed as raw_head_eq raw_arguments_eq.
 assert (head_ordinary : TemplateConversionSpine.template_global_head
   (TemplateConversionSpine.template_origin_head head) = false).
 { now rewrite raw_head_eq. }
 assert (parts : TemplateConversionSpine.template_origin_prefix head = [] /\
   TemplateConversionSpine.template_origin_head head = trans head).
 { destruct head; cbn [TemplateConversionSpine.template_origin_prefix
     TemplateConversionSpine.template_origin_head TemplateConversionSpine.template_global_head
     isApp] in *; try contradiction; try discriminate; split; reflexivity. }
 destruct parts as [prefix origin].
 exists head, arguments. split; [exact rebuilt|]. split.
 - now rewrite <- origin.
 - now rewrite prefix in raw_arguments_eq.
Qed.

Lemma result_surface_step Γ source A raw
 (typed : typing Σ Γ source A)
 (computed : template_surface_step (trans source) = Some raw) :
 result Γ source A (Some raw).
Proof.
 rewrite TemplateConversionReduction.template_surface_step_trans in computed.
 destruct (TemplateConversionReduction.template_source_surface_step source) as [target|] eqn:stepped;
   cbn in computed; [|discriminate]. injection computed as <-.
 pose proof (converted := TemplateConversionReduction.template_source_surface_step_sound
   wfΣ hInj hNorm source Γ A typed target stepped).
 apply sq. exists target. split; [reflexivity|].
 split; [exact (snd (conv_typing wfΣ _ _ _ _ converted))|exact converted].
Qed.
Lemma result_projection Γ p u pars s subject A instance args raw
 (typed : typing Σ Γ (tProj p u pars s subject) A)
 (head : AstUtils.decompose_app (trans subject) = (Ast.tConstruct p.(proj_ind) 0 instance,args))
 (selected : nth_error args (p.(proj_npars) + p.(proj_arg)) = Some raw) :
 result Γ (tProj p u pars s subject) A (Some raw).
Proof.
 destruct (projection_source_sound wfΣ hNorm hInj hHeads typed head selected)
   as [target [erased [checked converted]]].
 apply sq. exists target. split; [now rewrite erased|now split].
Qed.
End Source.

Section CallInvariant.
Context {pc : PositivityCriterion} {pst : PositivityStable}
 {cf : checker_flags} {gc : GuardChecker}
 {Σ : global_env_ext} (declarations : Ast.Env.global_declarations)
 `{backend : template_split_backend declarations (template_universes Σ)}.

Definition head_preserves raw_context raw_source answer : Prop :=
 forall Γ source A, raw_context = trans_local Γ -> raw_source = trans source ->
 typing Σ Γ source A -> is_relevant typing Σ Γ A -> answer = None \/ result (Σ:=Σ) Γ source A answer.
Definition call_invariant (q : template_request) (answer : template_response q) : Prop :=
 graph (TemplateDeltaFree.step declarations (template_universes Σ)) q answer /\
 match q as query return template_response query -> Prop with
 | request_whnf Γ source => head_preserves Γ source
 | request_infer Γ source => template_execution_call (@template_split_body declarations (template_universes Σ) backend) (request_infer Γ source)
 | request_sort Γ source => template_execution_call (@template_split_body declarations (template_universes Σ) backend) (request_sort Γ source)
 | request_compare Γ A s t u => template_execution_call (@template_split_body declarations (template_universes Σ) backend) (request_compare Γ A s t u)
 | request_neutral Γ t u => template_execution_call (@template_split_body declarations (template_universes Σ) backend) (request_neutral Γ t u)
 end answer.

Lemma under_head_call Γ source A answer
 (typed : typing Σ Γ source A) (relevant : is_relevant typing Σ Γ A)
 (success : answer <> None) :
 under call_invariant (TemplatePartial.call_whnf (trans_local Γ) (trans source)) answer ->
 result (Σ:=Σ) Γ source A answer.
Proof.
 intro execution. cbn [TemplatePartial.call_whnf] in execution. depelim execution.
 depelim execution.
 destruct (proj2 H Γ source A eq_refl eq_refl typed relevant) as [failed|preserved].
 - contradiction.
 - exact preserved.
Qed.
Lemma under_reference_call q answer :
 under call_invariant (o_rec q o_ret) answer ->
 match q as query return template_response query -> Prop with
 | request_whnf _ _ => fun _ => True
 | request_infer Γ source => template_execution_call (@template_split_body declarations (template_universes Σ) backend) (request_infer Γ source)
 | request_sort Γ source => template_execution_call (@template_split_body declarations (template_universes Σ) backend) (request_sort Γ source)
 | request_compare Γ A s t u => template_execution_call (@template_split_body declarations (template_universes Σ) backend) (request_compare Γ A s t u)
 | request_neutral Γ t u => template_execution_call (@template_split_body declarations (template_universes Σ) backend) (request_neutral Γ t u)
 end answer.
Proof.
 intro execution. depelim execution. depelim execution.
 destruct q; cbn in *; [exact I|exact (proj2 H)..].
Qed.
End CallInvariant.
End TemplateDeltaFreeSource.
