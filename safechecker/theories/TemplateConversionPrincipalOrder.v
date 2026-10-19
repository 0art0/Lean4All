(* Distributed under the terms of the MIT license. *)
(** One certificate-forest order for comparison, head evaluation, principal
    inference and spine consumption. Reader steps are discharged by selecting
    retained traces, rather than restarting at a normal-form-size rank. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
 TemplateConversionRank TemplateConversionPartial TemplateConversionPartialOrder
 TemplateConversionPrincipalReaderOrder TemplateConversionPrincipalEta TemplateConversionTwoContextsOrder
 TemplateConversionApplicationProgress TemplateConversionTypeOrigins TemplateConversionOriginPrefixes
 PCUICSafeConversionComplete PCUICConversionCongruence PCUICCertifiedComparisonOrder PartialFixpointGraph.
From Partial Require Import Partial PFix.
From Stdlib Require Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Order.
Context {cf : checker_flags} {Σ : global_env_ext}.

Inductive template_principal_obligation :=
| principal_core (request : template_partial_obligation (Σ := Σ))
| principal_read Γ f T (source : template_principal_source (Σ := Σ) Γ f T)
| principal_apply Γ T args R (source : template_principal_spine (Σ := Σ) Γ T args R).

Definition template_principal_represents (request : template_principal_obligation)
 (evidence : template_partial_evidence (Σ := Σ)) : Prop :=
 match request with
 | principal_core q => template_partial_represents q evidence
 | principal_read Γ f T source => exists n A s (cert : C.deep_neutral Σ Γ f n A s),
     evidence = ([pack_comparison_certificate cert], 0)
 | principal_apply Γ T args R source => exists h n A (cert : C.deep_spine Σ Γ h T args n A),
     evidence = ([pack_comparison_certificate cert], 0)
 end.

Definition template_principal_obligation_lt :=
 supported_measured_request_lt template_principal_represents template_partial_evidence_lt.

Theorem template_principal_obligation_well_founded :
 well_founded template_principal_obligation_lt.
Proof.
 exact (supported_measured_request_well_founded template_principal_represents
   template_partial_evidence_lt template_partial_evidence_well_founded).
Qed.

(** Every existing comparison, head-frame and singleton-guard edge lifts
    unchanged to this order. *)
Lemma template_principal_core_lower child parent : template_partial_obligation_lt child parent ->
 template_principal_obligation_lt (principal_core child) (principal_core parent).
Proof.
 intros [supported selected]. split; [exact supported|exact selected].
Qed.

Lemma template_principal_read_select Γ f T source n A s
 (cert : C.deep_neutral Σ Γ f n A s) evidence
 (lower : certified_derivation_size _ cert < comparison_forest_size evidence.1) :
 exists residual, template_principal_represents (principal_read Γ f T source) residual /\
   template_partial_evidence_lt residual evidence.
Proof.
 exists ([pack_comparison_certificate cert], 0). split.
 - exists n, A, s, cert. reflexivity.
 - left. change (certified_derivation_size _ cert + 0 < comparison_forest_size evidence.1). lia.
Qed.

Lemma template_principal_apply_select Γ h T args n A R source
 (cert : C.deep_spine Σ Γ h T args n A) evidence
 (lower : certified_derivation_size _ cert < comparison_forest_size evidence.1) :
 exists residual, template_principal_represents (principal_apply Γ T args R source) residual /\
   template_partial_evidence_lt residual evidence.
Proof.
 exists ([pack_comparison_certificate cert], 0). split.
 - exists h, n, A, cert. reflexivity.
 - left. change (certified_derivation_size _ cert + 0 < comparison_forest_size evidence.1). lia.
Qed.

(** A neutral application's head reader is a child of its represented
    normalization certificate. The head may itself be a projection or an
    application. *)
Lemma template_principal_application_read_select (p : view_problem (Σ := Σ)) certificate
 na sa sb A B f arg T source
 (neutral : p.(problem_kind) = CompareNeutral)
 (shape : p.(problem_left) = tApp na sa sb A B f arg)
 (nonfix : C.isFixApp f = false)
 (represented : view_problem_represents p certificate) :
 exists residual,
   template_principal_represents (principal_read p.(problem_context) f T source) residual /\
   template_partial_evidence_lt residual ([certificate], 0).
Proof.
 unfold view_problem_represents in represented. rw neutral shape in represented.
 destruct represented as [n [U [s [cert ->]]]].
 destruct (template_retained_nonfix_application _ cert na sa sb A B f arg eq_refl nonfix)
   as [view lower].
 apply (template_principal_read_select _ _ _ _ _ _ _ view.(app_certificate_head)).
 change (certified_derivation_size _ view.(app_certificate_head) <
   certified_derivation_size _ cert + 0). lia.
Qed.

(** Select either operand's reader in its own context from the full paired
    comparison forest. *)
Lemma template_principal_comparison_read_select parent forest (p : view_problem (Σ := Σ))
 (side : p = simulation_left parent \/ p = simulation_right parent)
 na sa sb A B f arg T source
 (neutral : p.(problem_kind) = CompareNeutral)
 (shape : p.(problem_left) = tApp na sa sb A B f arg)
 (nonfix : C.isFixApp f = false)
 (represented : template_simulation_represents parent forest) :
 exists residual,
   template_principal_represents (principal_read p.(problem_context) f T source) residual /\
   template_partial_evidence_lt residual (forest, 0).
Proof.
 assert (selected : exists certificate, view_problem_represents p certificate /\
   comparison_certificate_size certificate <= comparison_forest_size forest).
 { destruct represented as [left [right [-> [left_rep right_rep]]]].
   destruct side as [same|same].
   - subst p. exists left. split; [exact left_rep|].
     change (comparison_certificate_size left <=
       comparison_certificate_size left + (comparison_certificate_size right + 0)). lia.
   - subst p. exists right. split; [exact right_rep|].
     change (comparison_certificate_size right <=
       comparison_certificate_size left + (comparison_certificate_size right + 0)). lia. }
 destruct selected as [certificate [rep bounded]].
 destruct (template_principal_application_read_select p certificate na sa sb A B f arg T source
   neutral shape nonfix rep) as [residual [reader lower]].
 exists residual. split; [exact reader|].
 destruct lower as [strict|[same impossible]].
 - left. change (comparison_forest_size residual.1 < comparison_certificate_size certificate + 0) in strict.
   change (comparison_forest_size residual.1 < comparison_forest_size forest). lia.
 - change (residual.2 < 0) in impossible. lia.
Qed.
End Order.

Section EtaSelection.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hNorm : C.DeepNormalizationIn Σ) (hInj : Property1 Σ).

(** A retained neutral eta body supports its reader in the same forest
    order, even when eta uses a different presentation of the product. *)
Lemma template_principal_eta_reader_select Γ f T na sa sb A B
 (source : template_principal_source (Σ := Σ) Γ f T)
 (inferred : typing Σ Γ f T)
 (function : typing Σ Γ f (tProd na sa sb A B))
 (nonfix : C.isFixApp f = false) n U s
 (cert : C.deep_neutral Σ (Γ ,, vass na sa A)
   (template_eta_source na sa sb A B f) n U s) evidence
 (lower : certified_derivation_size _ cert < comparison_forest_size evidence.1) :
 {R : term & {eta_source : template_principal_source (Σ := Σ) (Γ ,, vass na sa A)
   (template_eta_source na sa sb A B f) R &
   typing Σ (Γ ,, vass na sa A) (template_eta_source na sa sb A B f) R *
   (exists residual, template_principal_represents
     (principal_read (Γ ,, vass na sa A) (template_eta_source na sa sb A B f) R eta_source) residual /\
     template_partial_evidence_lt residual evidence)}}.
Proof.
 destruct (template_principal_function_eta wfΣ hNorm hInj Γ f T na sa sb A B
   source inferred function nonfix) as [R [eta_source eta_typed]].
 exists R, eta_source. split; [exact eta_typed|].
 exact (template_principal_read_select _ _ _ _ _ _ _ cert evidence lower).
Qed.
End EtaSelection.

Section Induction.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hNorm : C.DeepNormalizationIn Σ) (hInj : Property1 Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).
Let body := TemplatePartial.step declarations universes.
Variable core_progress : template_partial_obligation (Σ := Σ) -> Prop.

Definition template_principal_progress (request : template_principal_obligation (Σ := Σ)) : Prop :=
 match request with
 | principal_core q => core_progress q
 | principal_read Γ f T source =>
     graph body (request_infer (trans_local Γ) (trans f)) (Some (trans T))
 | principal_apply Γ T args R source =>
     orec_returns body (TemplatePartial.p_apply_type TemplatePartial.call_whnf
       (trans_local Γ) (trans T) (map (fun a => trans a.(aa_arg)) args)) (Some (trans R))
 end.

(** Only the core comparison/evaluation cases remain obligations of the
    caller. The inference and spine cases are proved here, using the same
    recursive hypothesis that handles singleton guards. *)
Theorem template_principal_simulation_induction
 (head_progress : forall Γ U (query : template_head_task (Σ := Σ) Γ U),
   core_progress (partial_evaluation (task_head Γ U query)) ->
   forall u, typing Σ Γ U (tSort u) ->
   graph body (request_whnf (trans_local Γ) (trans U)) (Some (trans query.(head_task_end))))
 (step : forall parent evidence, template_partial_represents parent evidence ->
   (forall child residual, template_principal_represents child residual ->
      template_partial_evidence_lt residual evidence -> template_principal_progress child) ->
   core_progress parent) :
 forall request, ∥ {evidence & template_principal_represents request evidence} ∥ ->
   template_principal_progress request.
Proof.
 assert (progress : forall evidence request,
   template_principal_represents request evidence -> template_principal_progress request).
 { intro evidence. induction (template_partial_evidence_well_founded evidence)
     as [evidence accessible earlier].
   intros request represented. destruct request as [parent|Γ f T source|Γ T args R source].
   - apply (step parent evidence represented). intros child residual selected lower.
     exact (earlier residual lower child selected).
   - cbn [template_principal_represents] in represented.
     destruct represented as [n [A [s [cert ->]]]].
     destruct (template_principal_reader wfΣ hNorm hInj translated universes _ cert _ source)
       as [trace [[sorted smaller] read]].
     apply (read (certified_derivation_size _ cert)); [lia|].
     intros Δ U query lower u typed. apply (head_progress Δ U query) with (u := u); [|exact typed].
     assert (child_lower : template_partial_evidence_lt
       (template_task_forest (task_head Δ U query), template_task_syntax (task_head Δ U query))
       ([pack_comparison_certificate cert], 0)).
     { left. cbn [fst]. rw template_task_forest_size.
       change (template_head_task_size query < certified_derivation_size _ cert + 0). lia. }
     exact (earlier _ child_lower (principal_core (partial_evaluation (task_head Δ U query))) eq_refl).
   - cbn [template_principal_represents] in represented.
     destruct represented as [h [n [A [cert ->]]]].
     destruct (template_principal_spine_reader wfΣ hNorm hInj (declarations := declarations) universes _ cert _ source)
       as [same run].
     apply (run (certified_derivation_size _ cert)); [lia|].
     intros Δ U query lower u typed. apply (head_progress Δ U query) with (u := u); [|exact typed].
     assert (child_lower : template_partial_evidence_lt
       (template_task_forest (task_head Δ U query), template_task_syntax (task_head Δ U query))
       ([pack_comparison_certificate cert], 0)).
     { left. cbn [fst]. rw template_task_forest_size.
       change (template_head_task_size query < certified_derivation_size _ cert + 0). lia. }
     exact (earlier _ child_lower (principal_core (partial_evaluation (task_head Δ U query))) eq_refl). }
 intros request [[evidence represented]]. exact (progress evidence request represented).
Qed.
End Induction.
