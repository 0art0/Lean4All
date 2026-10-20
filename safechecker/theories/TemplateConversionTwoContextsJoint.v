(* Distributed under the terms of the MIT license. *)
(** Inference and comparison share the retained certificate forest. Readers
    keep their own contexts and all head queries use the same induction. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICSize.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionRank
 TemplateConversionPartial TemplateConversionPartialOrder TemplateConversionPrincipalOrder
 TemplateConversionPrincipalReaderOrder TemplateConversionCertifiedReader PCUICCertifiedComparisonOrder
 TemplateConversionTwoContexts TemplateConversionTwoContextsReader PartialFixpointGraph
 TemplateConversionLocalModel TemplateConversionTwoContextsLocalModel TemplateConversionTwoContextsGraph
 TemplateConversionPartialHeadProgress TemplateConversionPartialTypes TemplateConversionTypeOrigins
 TemplateConversionTwoContextsProgress TemplateConversionTwoContextsArgumentAgreement
 TemplateConversionTwoContextsTypeValues TemplateConversionTwoContextsNeutralAgreement TemplateConversionTwoContextsNeutralValues TemplateConversionTwoContextsFunctionAgreement TemplateConversionTwoContextsApplications TemplateConversionTwoContextsOrdinarySpines
 TemplateConversionPartialSoundness TemplateConversionTwoContextsShortcuts TemplateConversionTwoContextsConstructors TemplateConversionTwoContextsRecords TemplateConversionTwoContextsNeutralMismatch TemplateConversionTwoContextsFixAgreement TemplateConversionTwoContextsCofixAgreement TemplateConversionTwoContextsRecursiveSpines TemplateConversionTwoContextsCofixSpines TemplateConversionTwoContextsAppliedMismatch TemplateConversionTwoContextsOpaqueValues TemplateConversionTwoContextsMixedTypes
 TemplateConversionTwoContextsMixedTypeValues TemplateConversionTwoContextsTypeReduction TemplateConversionTwoContextsCases TemplateConversionTwoContextsNeutralCoverage TemplateConversionTwoContextsValueTypeReduction TemplateConversionTwoContextsValueReduction TemplateConversionTwoContextsFunctionReduction TemplateConversionTwoContextsEtaCoverage TemplateConversionTwoContextsConstructorMismatch TemplateConversionTwoContextsValueCoverage PCUICSafeConversionComplete.
From Partial Require Import Partial PFix.
From Stdlib Require Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Induction.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hNorm : C.DeepNormalizationIn Σ) (hInj : Property1 Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).
Let body := TemplateSplit.step declarations universes.
Variable core_progress : template_partial_obligation (Σ := Σ) -> Prop.

Definition template_split_principal_progress (request : template_principal_obligation (Σ := Σ)) : Prop :=
 match request with
 | principal_core q => core_progress q
 | principal_read Γ f =>
     exists T, ∥ template_principal_source (Σ := Σ) Γ f T * typing Σ Γ f T ∥ /\
       graph body (split_local (request_infer (trans_local Γ) (trans f))) (Some (trans T))
 | principal_apply Γ T args =>
     exists R, ∥ template_principal_spine (Σ := Σ) Γ T args R ∥ /\
       orec_returns body (template_split_import (TemplatePartial.p_apply_type TemplatePartial.call_whnf
         (trans_local Γ) (trans T) (map (fun a => trans a.(aa_arg)) args))) (Some (trans R))
 end.

(** Only the core comparison/evaluation cases remain obligations of the
    caller. The inference and spine cases are proved here, using the same
    recursive hypothesis that handles singleton guards. *)
Theorem template_split_principal_simulation_induction
 (head_progress : forall Γ U (query : template_head_task (Σ := Σ) Γ U),
   core_progress (partial_evaluation (task_head Γ U query)) ->
   forall u, typing Σ Γ U (tSort u) ->
   graph body (split_local (request_whnf (trans_local Γ) (trans U))) (Some (trans query.(head_task_end))))
 (step : forall parent evidence, template_partial_represents parent evidence ->
   (forall child residual, template_principal_represents child residual ->
      template_partial_evidence_lt residual evidence -> template_split_principal_progress child) ->
   core_progress parent) :
 forall request, ∥ {evidence & template_principal_represents request evidence} ∥ ->
   template_split_principal_progress request.
Proof.
 assert (progress : forall evidence request,
   template_principal_represents request evidence -> template_split_principal_progress request).
 { intro evidence. induction (template_partial_evidence_well_founded evidence)
     as [evidence accessible earlier].
   intros request represented. destruct request as [parent|Γ f|Γ T args].
   - apply (step parent evidence represented). intros child residual selected lower.
     exact (earlier residual lower child selected).
   - cbn [template_principal_represents] in represented.
     destruct represented as [n [A [s [cert ->]]]].
     destruct (template_split_certified_neutral_reader wfΣ hNorm hInj translated universes Γ f n A s cert)
       as [T [source [typed [trace [[sorted smaller] read]]]]].
     exists T. split; [exact (sq (source, typed))|].
     apply (read ([pack_comparison_certificate cert], 0));
       [change (certified_derivation_size _ cert <= certified_derivation_size _ cert + 0); lia|].
     intros Δ U query lower u typedU. apply (head_progress Δ U query) with (u := u); [|exact typedU].
     exact (earlier _ lower (principal_core (partial_evaluation (task_head Δ U query))) eq_refl).
   - cbn [template_principal_represents] in represented.
     destruct represented as [h [n [A [cert ->]]]].
     exists A. split; [exact (sq (template_certified_spine_source _ cert))|].
     apply (template_split_certified_spine_reader wfΣ hNorm hInj translated universes Γ h T args n A cert
       ([pack_comparison_certificate cert], 0));
       [change (certified_derivation_size _ cert <= certified_derivation_size _ cert + 0); lia|].
     intros Δ U query lower u typed. apply (head_progress Δ U query) with (u := u); [|exact typed].
     exact (earlier _ lower (principal_core (partial_evaluation (task_head Δ U query))) eq_refl). }
 intros request [[evidence represented]]. exact (progress evidence request represented).
Qed.
End Induction.

Section Joint.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).

Definition template_split_joint_core (request : template_partial_obligation (Σ := Σ)) : Prop :=
 match request with
 | partial_evaluation task => template_partial_head_call_progress (declarations := declarations) (model := template_split_local_model declarations universes) task
 | partial_comparison (simulation_types p) =>
     template_split_type_agreement wfΣ hInj hNorm hComparison declarations p
 | partial_comparison (simulation_value p) =>
     match p.(origin_request).(problem_kind) with
     | CompareValue => template_split_value_agreement declarations p
     | CompareNeutral => template_split_neutral_agreement (Σ := Σ) declarations
         p.(origin_request).(problem_context) p.(request_origin).(origin_context)
         p.(origin_request).(problem_left) p.(origin_request).(problem_right)
     end
 | partial_neutral Γ t u => template_split_neutral_agreement (Σ := Σ) declarations Γ Γ t u
 | partial_neutral_between Γ Δ t u => template_split_neutral_agreement (Σ := Σ) declarations Γ Δ t u
 end.

Definition template_split_request_shortcut (request : template_partial_obligation (Σ := Σ)) : bool :=
 match request with
 | partial_evaluation _ => false
 | partial_comparison (simulation_value p) =>
     template_partial_shortcut (trans p.(origin_request).(problem_left)) (trans p.(origin_request).(problem_right))
 | partial_comparison (simulation_types p) =>
     template_partial_shortcut (trans p.(types_left).(problem_left)) (trans p.(types_right).(problem_left))
 | partial_neutral _ t u | partial_neutral_between _ _ t u =>
     template_partial_shortcut (trans t) (trans u)
 end.

Lemma template_split_shortcut_core_agreement request
 (accepted : template_split_request_shortcut request = true) : template_split_joint_core request.
Proof.
 destruct request as [[p|p]|task|Γ t u|Γ Δ t u]; try discriminate accepted.
 - cbn [template_split_joint_core]. destruct p.(origin_request).(problem_kind).
   + exact (template_split_shortcut_value_agreement wfΣ hInj hNorm declarations p accepted).
   + exact (template_split_shortcut_neutral_agreement wfΣ hInj hNorm declarations _ _ _ _ accepted).
 - exact (template_split_shortcut_type_agreement wfΣ hInj hNorm declarations hComparison p accepted).
 - exact (template_split_shortcut_neutral_agreement wfΣ hInj hNorm declarations _ _ _ _ accepted).
 - exact (template_split_shortcut_neutral_agreement wfΣ hInj hNorm declarations _ _ _ _ accepted).
Qed.

Lemma template_split_joint_value p (value : p.(origin_request).(problem_kind) = CompareValue) :
 template_split_joint_core (partial_comparison (simulation_value p)) ->
 template_split_value_agreement declarations p.
Proof. unfold template_split_joint_core. now rw value. Qed.


(** Every type request is covered, including reduction to mixed or neutral
    heads. Recursive calls use only the original retained forest. *)
Lemma template_split_types_dispatch (p : template_type_origin (Σ := Σ)) evidence
 (represented : template_partial_represents (partial_comparison (simulation_types p)) evidence)
 (earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
   forall T, typing Σ Γ t T ->
   graph (TemplateSplit.step declarations universes)
     (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end))))
 (earlier_types : forall child residual,
   template_partial_represents (partial_comparison (simulation_types child)) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_type_agreement wfΣ hInj hNorm hComparison declarations child)
 (earlier_values : forall child residual, child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child)
 (earlier_neutrals : forall Γ Δ t u residual,
   template_partial_represents (Σ := Σ) (partial_neutral_between Γ Δ t u) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_neutral_agreement (Σ := Σ) declarations Γ Δ t u) :
 template_split_type_agreement wfΣ hInj hNorm hComparison declarations p.
Proof.
 destruct (template_partial_shortcut (trans p.(types_left).(problem_left))
   (trans p.(types_right).(problem_left))) eqn:probe.
 { exact (template_split_shortcut_type_agreement wfΣ hInj hNorm declarations hComparison p probe). }
 destruct (template_split_exposed_type_heads p.(types_left).(problem_left)
   p.(types_right).(problem_left)) eqn:heads.
 { exact (template_split_exposed_types_agreement wfΣ hInj hNorm hComparison translated
     p heads evidence represented earlier_types earlier_values). }
 destruct (template_split_neutral_type_view wfΣ hInj hNorm hComparison p)
   as [[left_head right_head]|] eqn:neutral.
 { exact (template_split_neutral_types_agreement wfΣ hInj hNorm hComparison declarations
     p evidence represented left_head right_head earlier_heads earlier_neutrals). }
 destruct (template_split_mixed_type_view wfΣ hInj hNorm hComparison p)
   as [mixed_frame|] eqn:mixed.
 { exact (template_split_mixed_types_agreement wfΣ hInj hNorm hComparison declarations
     p mixed_frame evidence represented earlier_heads). }
 apply (template_split_reducing_types_agreement wfΣ hInj hNorm hComparison declarations
   p evidence represented probe); [|exact earlier_heads|exact earlier_types].
 intros left right.
 destruct (template_split_stopped_types_covered wfΣ hInj hNorm hComparison p left right)
   as [covered|[covered|covered]]; congruence.
Qed.

Lemma template_split_neutral_dispatch Γ Δ t u evidence
 (represented : template_partial_represents (Σ := Σ) (partial_neutral_between Γ Δ t u) evidence)
 (shortcut : template_partial_shortcut (trans t) (trans u) = false)
 (earlier_heads : forall Ξ V (query : template_head_task (Σ := Σ) Ξ V),
   template_partial_evidence_lt
     (template_task_forest (task_head Ξ V query), template_task_syntax (task_head Ξ V query)) evidence ->
   forall S, typing Σ Ξ V S ->
   graph (TemplateSplit.step declarations universes)
     (split_local (request_whnf (trans_local Ξ) (trans V))) (Some (trans query.(head_task_end))))
 (earlier_types : forall child residual,
   template_partial_represents (partial_comparison (simulation_types child)) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_type_agreement wfΣ hInj hNorm hComparison declarations child)
 (earlier_values : forall child residual, child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child)
 (earlier : forall Ξ Ω x y residual,
   template_partial_represents (Σ := Σ) (partial_neutral_between Ξ Ω x y) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_neutral_agreement (Σ := Σ) declarations Ξ Ω x y) :
 template_split_neutral_agreement (Σ := Σ) declarations Γ Δ t u.
Proof.
 pose (sorted_heads := fun Ξ V query lower v typed => earlier_heads Ξ V query lower (tSort v) typed).
 destruct (template_split_neutral_metadata_mismatch t u) eqn:mismatch.
 { exact (template_split_neutral_metadata_rejection declarations Γ Δ t u shortcut mismatch). }
 destruct (template_split_applied_head_mismatch t u) eqn:applied_mismatch.
 { exact (template_split_applied_head_rejection wfΣ declarations Γ Δ t u shortcut applied_mismatch). }
 destruct (template_split_bare_fixpoints t u) eqn:recursive.
 { exact (template_split_retained_fix_agreement wfΣ hInj hNorm hComparison declarations
     Γ Δ t u evidence represented shortcut recursive mismatch earlier_types earlier_values). }
 destruct (template_split_case_heads t u) eqn:cases.
 { exact (template_split_retained_cases_agreement wfΣ hInj hNorm hComparison declarations translated
     Γ Δ t u evidence represented shortcut cases mismatch earlier_heads earlier_types earlier_values earlier). }
 destruct (template_split_applied_fixpoints t u) eqn:recursive_spines.
 { exact (template_split_retained_fix_spines_agreement wfΣ hInj hNorm hComparison declarations
     Γ Δ t u evidence represented recursive_spines sorted_heads earlier_types earlier_values). }
 destruct (template_split_simple_neutrals t u) eqn:heads.
 - unfold template_split_simple_neutrals in heads.
   destruct t; try discriminate heads; destruct u; try discriminate heads.
   all: try solve [eapply template_split_atomic_neutral_mismatch;
     [reflexivity|reflexivity|discriminate]].
   + apply template_split_relative_agreement.
   + apply template_split_constant_agreement. exact wfΣ.
   + eapply (template_split_retained_projection_agreement wfΣ hInj declarations
       Γ Δ _ _ _ _ _ _ _ _ _ _ evidence represented). exact earlier.
 - destruct (template_split_ordinary_applications t u) eqn:applications.
   + exact (template_split_ordinary_spines_agreement wfΣ hInj hNorm translated Γ Δ t u evidence
       applications represented sorted_heads earlier_values earlier).
   + destruct (template_split_retained_neutrals_covered Γ Δ t u evidence represented)
       as [covered|[covered|[covered|[covered|[covered|[covered|covered]]]]]]; congruence.
Qed.

Lemma template_split_neutral_mode_represents p evidence
 (neutral : p.(origin_request).(problem_kind) = CompareNeutral)
 (represented : template_partial_represents (partial_comparison (simulation_value p)) evidence) :
 template_partial_represents (Σ := Σ) (partial_neutral_between
   p.(origin_request).(problem_context) p.(request_origin).(origin_context)
   p.(origin_request).(problem_left) p.(origin_request).(problem_right)) evidence.
Proof.
 destruct represented as [[left [right [forest [left_rep right_rep]]]] syntax].
 split; [|exact syntax].
 cbn [simulation_left simulation_right] in left_rep, right_rep.
 unfold view_problem_represents in left_rep, right_rep.
 cbn [origin_problem problem_kind problem_context problem_left] in right_rep.
 rw neutral in left_rep, right_rep.
 destruct left_rep as [n [A [s [left_cert left_same]]]].
 destruct right_rep as [m [B [r [right_cert right_same]]]].
 exists n, m, A, B, s, r, left_cert, right_cert. now rw -left_same -right_same.
Qed.

(** Head evaluation, principal inference, application of inferred types,
    SProp values, assigned-type reduction, and type comparison including reduction
    (also for value requests at sorts), and neutral variables/constants/projections
    are proved by the induction itself. Recognized neutral values at positive
    types descend to the neutral cases. Exposed function requests descend to
    their own eta bodies, including exact-erasure shortcuts. Ordinary application spines and pairs of neutral types descend through
    their retained certificates. Record eta and exposed nonrecord constructors
    compose their dependent argument comparisons; all successful structural shortcuts are sound in every mode.
    Neutral cases compare parameters, scrutinees, returns and branches under
    their two original contexts. Bare and applied fix/cofix heads use their original recursive blocks and
    dependent spines. Incompatible opaque heads reject before inference.
    Every retained neutral shape is covered; neutral-mode requests use the neutral runtime entry point.
    Assigned types reduce through retained traces, and subjects reduce to
    smaller endpoint forests at types without function or record eta.
    Value classifiers cover all residual exposed subjects. *)
Theorem template_split_joint_induction :
 forall request, ∥ {evidence & template_principal_represents request evidence} ∥ ->
 template_split_principal_progress (declarations := declarations) universes template_split_joint_core request.
Proof.
 apply (template_split_principal_simulation_induction wfΣ hNorm hInj translated universes
   template_split_joint_core).
 - intros Γ U query ready u typed. exact (ready (tSort u) typed).
 - intros parent evidence represented earlier.
   assert (neutral_ready : forall Γ Δ t u,
     template_partial_represents (Σ := Σ) (partial_neutral_between Γ Δ t u) evidence ->
     template_split_neutral_agreement (Σ := Σ) declarations Γ Δ t u).
   { intros Γ Δ t u selected.
     destruct (template_partial_shortcut (trans t) (trans u)) eqn:probe.
     { exact (template_split_shortcut_neutral_agreement wfΣ hInj hNorm declarations Γ Δ t u probe). }
     apply (template_split_neutral_dispatch Γ Δ t u evidence selected probe).
     - intros Ξ V query smaller S typed.
       exact (earlier (principal_core (partial_evaluation (task_head Ξ V query)))
         (template_task_forest (task_head Ξ V query), template_task_syntax (task_head Ξ V query))
         eq_refl smaller S typed).
     - intros child residual selected' smaller.
       exact (earlier (principal_core (partial_comparison (simulation_types child))) residual selected' smaller).
     - intros child residual kind selected' smaller. apply (template_split_joint_value child kind).
       exact (earlier (principal_core (partial_comparison (simulation_value child))) residual selected' smaller).
     - intros Ξ Ω x y residual selected' smaller.
       exact (earlier (principal_core (partial_neutral_between Ξ Ω x y)) residual selected' smaller).
   }
   destruct (template_split_request_shortcut parent) eqn:probe.
   { exact (template_split_shortcut_core_agreement parent probe). }
   destruct parent as [request|task|Γ t u|Γ Δ t u].
   + destruct request as [p|p].
     * cbn [template_split_joint_core]. destruct p.(origin_request).(problem_kind) eqn:value.
       -- destruct (Sort.is_sprop p.(origin_request).(problem_sort)) eqn:proof_sort.
          ++ exact (template_split_irrelevant_value_agreement wfΣ hInj hNorm declarations p proof_sort).
          ++ apply (template_split_value_assigned_types_agreement wfΣ hInj hNorm hComparison declarations
               p evidence represented value proof_sort probe).
             { intros Γ t query smaller T typed.
               exact (earlier (principal_core (partial_evaluation (task_head Γ t query)))
                 (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query))
                 eq_refl smaller T typed). }
             { intros child residual kind selected smaller. apply (template_split_joint_value child kind).
               exact (earlier (principal_core (partial_comparison (simulation_value child))) residual selected smaller). }
             intros assigned_left_head assigned_right_head.
             apply (template_split_value_subjects_agreement wfΣ hInj hNorm declarations p evidence
               represented value proof_sort probe assigned_left_head assigned_right_head).
             { intros Γ t query smaller T typed.
               exact (earlier (principal_core (partial_evaluation (task_head Γ t query)))
                 (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query))
                 eq_refl smaller T typed). }
             { intros child residual kind selected smaller. apply (template_split_joint_value child kind).
               exact (earlier (principal_core (partial_comparison (simulation_value child))) residual selected smaller). }
             intro subjects_ready.
             destruct (template_split_sorted_value p) eqn:heads.
             ** unfold template_split_sorted_value in heads. rw value in heads.
                destruct p.(origin_request).(problem_type) eqn:shape; try discriminate heads;
                  destruct p.(request_origin).(origin_type) eqn:own_shape; try discriminate heads.
                apply (template_split_sorted_value_from_types wfΣ hInj hNorm hComparison
                  p _ _ value shape own_shape).
                apply (template_split_types_dispatch
                  (template_split_value_type_origin p _ _ value shape own_shape) evidence represented).
                --- intros Γ t query smaller T typed.
                    exact (earlier (principal_core (partial_evaluation (task_head Γ t query)))
                      (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query))
                      eq_refl smaller T typed).
                --- intros child residual selected smaller.
                    exact (earlier (principal_core (partial_comparison (simulation_types child)))
                      residual selected smaller).
                --- intros child residual kind selected smaller.
                    apply (template_split_joint_value child kind).
                    exact (earlier (principal_core (partial_comparison (simulation_value child)))
                      residual selected smaller).
                --- intros Γ Δ x y residual selected smaller.
                    exact (earlier (principal_core (partial_neutral_between Γ Δ x y)) residual selected smaller).
             ** destruct (template_split_value_neutral_frame wfΣ hInj hNorm hComparison p evidence represented)
                  as [frame|] eqn:framed.
                --- apply (template_split_positive_neutral_value_agreement wfΣ hInj hNorm hComparison translated
                      p evidence represented value frame).
                    +++ intros Γ t query smaller T typed.
                        exact (earlier (principal_core (partial_evaluation (task_head Γ t query)))
                          (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query))
                          eq_refl smaller T typed).
                    +++ intros Γ Δ t u residual selected smaller.
                        exact (earlier (principal_core (partial_neutral_between Γ Δ t u)) residual selected smaller).
                --- destruct (template_split_function_view p)
                      as [function_frame|] eqn:functions.
                    +++ apply (template_split_function_frame_agreement wfΣ hInj hNorm hComparison declarations
                          p evidence represented value proof_sort function_frame).
                        *** intros Γ t query smaller T typed.
                            exact (earlier (principal_core (partial_evaluation (task_head Γ t query)))
                              (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query))
                              eq_refl smaller T typed).
                        *** intros child residual kind selected smaller.
                            apply (template_split_joint_value child kind).
                            exact (earlier (principal_core (partial_comparison (simulation_value child)))
                              residual selected smaller).
                    +++ destruct (template_split_record_view p)
                          as [record_frame|] eqn:records.
                        { apply (template_split_record_frame_agreement wfΣ hInj hNorm hComparison translated
                            p record_frame value proof_sort probe evidence represented).
                          - intros Γ t query smaller T typed.
                            exact (earlier (principal_core (partial_evaluation (task_head Γ t query)))
                              (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query))
                              eq_refl smaller T typed).
                          - intros child residual kind selected smaller.
                            apply (template_split_joint_value child kind).
                            exact (earlier (principal_core (partial_comparison (simulation_value child)))
                              residual selected smaller). }
                        destruct (template_split_residual_subjects_stopped wfΣ hInj hNorm hComparison translated p
                          (sq assigned_left_head) (sq assigned_right_head) functions records subjects_ready)
                          as [subject_left_head subject_right_head].
                        destruct (template_split_constructor_view p) as [constructor_frame|] eqn:constructors.
                        { apply (template_split_constructor_frame_agreement wfΣ hInj hNorm hComparison translated
                            p value proof_sort constructor_frame evidence represented).
                          intros child residual kind selected smaller.
                          apply (template_split_joint_value child kind).
                          exact (earlier (principal_core (partial_comparison (simulation_value child)))
                            residual selected smaller). }
                        destruct (template_split_constructor_mismatch_view wfΣ hInj hNorm hComparison p)
                          as [constructor_mismatch_frame|] eqn:constructor_mismatch.
                        { apply (template_split_constructor_mismatch_frame_agreement wfΣ hInj hNorm hComparison translated
                            p evidence represented value proof_sort probe constructor_mismatch_frame).
                          intros Γ t query smaller T typed.
                          exact (earlier (principal_core (partial_evaluation (task_head Γ t query)))
                            (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query))
                            eq_refl smaller T typed). }
                        destruct (template_split_cofix_view wfΣ hInj hNorm hComparison p)
                          as [cofix_frame|] eqn:cofixpoints.
                        { apply (template_split_cofix_frame_agreement wfΣ hInj hNorm hComparison translated
                            p value proof_sort probe cofix_frame evidence represented).
                          - intros Γ t query smaller T typed.
                            exact (earlier (principal_core (partial_evaluation (task_head Γ t query)))
                              (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query))
                              eq_refl smaller T typed).
                          - intros child residual selected smaller.
                            exact (earlier (principal_core (partial_comparison (simulation_types child)))
                              residual selected smaller).
                          - intros child residual kind selected smaller.
                            apply (template_split_joint_value child kind).
                            exact (earlier (principal_core (partial_comparison (simulation_value child)))
                              residual selected smaller). }
                        destruct (template_split_cofix_spines_view wfΣ hInj hNorm hComparison p)
                          as [cofix_spines_frame|] eqn:cofix_spines.
                        { apply (template_split_cofix_spines_frame_agreement wfΣ hInj hNorm hComparison translated
                            p value proof_sort probe cofix_spines_frame evidence represented).
                          - intros Γ t query smaller T typed.
                            exact (earlier (principal_core (partial_evaluation (task_head Γ t query)))
                              (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query))
                              eq_refl smaller T typed).
                          - intros child residual selected smaller.
                            exact (earlier (principal_core (partial_comparison (simulation_types child)))
                              residual selected smaller).
                          - intros child residual kind selected smaller.
                            apply (template_split_joint_value child kind).
                            exact (earlier (principal_core (partial_comparison (simulation_value child)))
                              residual selected smaller). }
                        destruct (template_split_opaque_mismatch_view wfΣ hInj hNorm hComparison p)
                          as [opaque_frame|] eqn:opaque_mismatch.
                        { apply (template_split_opaque_mismatch_frame_agreement wfΣ hInj hNorm hComparison translated
                            p value proof_sort probe opaque_frame evidence represented).
                          intros Γ t query smaller T typed.
                          exact (earlier (principal_core (partial_evaluation (task_head Γ t query)))
                            (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query))
                            eq_refl smaller T typed). }
                        exfalso.
                        exact (template_split_value_classifiers_exhaustive wfΣ hInj hNorm hComparison
                          p evidence represented value proof_sort (sq assigned_left_head) (sq assigned_right_head)
                          subject_left_head subject_right_head heads framed functions records constructors
                          constructor_mismatch cofixpoints cofix_spines opaque_mismatch).
       -- pose proof (selected := template_split_neutral_mode_represents p evidence value represented).
          exact (neutral_ready _ _ _ _ selected).
     * apply (template_split_types_dispatch p evidence represented).
       -- intros Γ t query smaller T typed.
          exact (earlier (principal_core (partial_evaluation (task_head Γ t query)))
            (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query))
            eq_refl smaller T typed).
       -- intros child residual selected smaller.
          exact (earlier (principal_core (partial_comparison (simulation_types child)))
            residual selected smaller).
       -- intros child residual kind selected smaller.
          apply (template_split_joint_value child kind).
          exact (earlier (principal_core (partial_comparison (simulation_value child)))
            residual selected smaller).
       -- intros Γ Δ t u residual selected smaller.
          exact (earlier (principal_core (partial_neutral_between Γ Δ t u)) residual selected smaller).
   + destruct task as [Γ t parent|Γ A B s parent|Γ t u A s parent].
     * cbn [template_partial_represents] in represented. subst evidence.
       apply (template_partial_head_body wfΣ hInj hNorm hComparison translated (model := template_split_local_model declarations universes)).
       intros child lower.
       apply (earlier (principal_core (partial_evaluation child))
         (template_task_forest child, template_task_syntax child) eq_refl).
       unfold template_partial_evidence_lt. cbv beta iota zeta delta [fst snd].
       rw !template_task_forest_size.
       exact lower.
     * cbn [template_partial_represents] in represented. subst evidence.
       destruct parent as [n m left right].
       pose (p := template_partial_guard_origin wfΣ Γ A B s s
         (sq (C.deep_type_has_type Σ _ _ _ _ left))
         (sq (C.deep_type_has_type Σ _ _ _ _ right))).
       assert (selected : template_principal_represents
         (principal_core (partial_comparison (simulation_types p)))
         ([pack_comparison_certificate left; pack_comparison_certificate right], 0)).
       { split; [apply template_partial_guard_represents|reflexivity]. }
       assert (lower : template_partial_evidence_lt
         ([pack_comparison_certificate left; pack_comparison_certificate right], 0)
         (template_task_forest (task_types Γ A B s
           {| type_task_left := left; type_task_right := right |}),
          template_task_syntax (task_types Γ A B s
           {| type_task_left := left; type_task_right := right |}))).
       { right. split; [reflexivity|].
         change (0 < size A + size B). destruct A; cbn [size]; lia. }
       pose proof (ready := earlier _ _ selected lower).
       change (template_split_type_agreement wfΣ hInj hNorm hComparison declarations p) in ready.
       unfold template_split_type_agreement in ready.
       rw (template_partial_guard_answer wfΣ hInj hNorm hComparison
         Γ A B n m s s left right) in ready.
       apply template_split_local_compare. exact ready.
     * exact I.
   + exact (neutral_ready Γ Γ t u represented).
   + exact (neutral_ready Γ Δ t u represented).
Qed.
End Joint.
