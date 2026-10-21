(* Distributed under the terms of the MIT license. *)
(** Function eta compares the bodies of the retained weak-head endpoints.
    Neither source needs to be weak-head normal before the comparison. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction PCUICNormalComplete.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTranslation TemplateConversionContexts TemplateConversionComparison
 TemplateConversionPositive TemplateConversionOriginPrefixes TemplateConversionRank
 TemplateConversionTypeOrigins TemplateConversionPartialOrder PCUICCertifiedComparisonOrder
 PCUICSafeConversionView PCUICSafeConversionComplete TemplateConversionTwoContexts
 TemplateConversionTwoContextsGraph TemplateConversionTwoContextsRelevance TemplateConversionTwoContextsFunctions
 TemplateConversionTwoContextsArgumentAgreement TemplateConversionTwoContextsProgress
 TemplateConversionTwoContextsFunctionAgreement TemplateConversionTwoContextsValueEndpoints
 TemplateConversionTwoContextsValueReduction TemplateConversionTwoContextsShortcuts PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section FunctionReduction.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations).
Let universes := template_constraint_universes Σ.
Let body := TemplateSplit.step declarations universes.

Theorem template_split_function_subjects_agreement (parent : origin_view_problem (Σ := Σ)) evidence
 na sa sb A B nb sa' sb' A' B'
 (shape : parent.(origin_request).(problem_type) = tProd na sa sb A B)
 (own_shape : parent.(request_origin).(origin_type) = tProd nb sa' sb' A' B')
 (annots : eq_binder_annot na nb) (sortsA : compare_sort Σ Conv sa sa')
 (wsA : wf_sort Σ sa) (wsA' : wf_sort Σ sa')
 (sortsB : compare_sort Σ Conv sb sb') (wsB' : wf_sort Σ sb')
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (shortcut : template_partial_shortcut (trans parent.(origin_request).(problem_left))
   (trans parent.(origin_request).(problem_right)) = false)
 (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence)
 (earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
   forall T, typing Σ Γ t T ->
   graph body (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end))))
 (earlier_values : forall child residual,
   child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child) :
 template_split_value_agreement declarations parent.
Proof.
 pose proof represented as retained.
 destruct represented as [[left [right [forest [repL repR]]]] syntax].
 assert (own_nonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
 { rw (origin_relevance (sq wfΣ) (sq hInj) (sq hNorm) parent.(request_origin)). exact nonproof. }
 destruct (template_partial_problem_head parent.(origin_request) left value nonproof repL) as [queryL smallerL].
 destruct (template_partial_problem_head (origin_problem parent.(request_origin)) right value own_nonproof repR) as [queryR smallerR].
 destruct (template_split_retained_value_endpoints wfΣ hInj hNorm parent evidence retained value nonproof queryL queryR)
   as [typedL [typedR [convertedR endpoints]]].
 cbn zeta in endpoints. destruct endpoints as [residual [selected [bounded [strict conversion]]]].
 pose (endpoint := template_split_value_endpoints wfΣ parent queryL.(head_task_end) queryR.(head_task_end) typedL typedR convertedR).
 pose (child := origin_function_body (sq wfΣ) (sq hInj) endpoint
   na sa sb A B nb sa' sb' A' B' shape own_shape annots sortsA wsA wsA' sortsB wsB').
 assert (supported : origin_forest_supported endpoint).
 { apply sq. exists residual. exact (proj1 selected). }
 pose proof (origin_function_body_lower (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) endpoint
   na sa sb A B nb sa' sb' A' B' shape own_shape annots sortsA wsA wsA' sortsB wsB'
   eq_refl nonproof (sq queryL.(head_task_stop)) (sq queryR.(head_task_stop)) supported)
   as [_ select].
 destruct (select residual (proj1 selected)) as [body_forest [body_selected body_smaller]].
 assert (lower : template_partial_evidence_lt (body_forest,0) evidence).
 { left. change (comparison_forest_size body_forest < comparison_forest_size evidence.1).
   unfold comparison_forest_lt in body_smaller. lia. }
 destruct (earlier_values child (body_forest,0) eq_refl (conj body_selected eq_refl) lower)
   as [answer [computed correct]].
 assert (head_lower : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_head_task_size query < comparison_certificate_size left \/
   template_head_task_size query < comparison_certificate_size right ->
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence).
 { intros Γ t query small. left. cbn [fst]. rw template_task_forest_size forest.
   change (template_head_task_size query < comparison_certificate_size left + (comparison_certificate_size right + 0)). lia. }
 destruct parent.(origin_request).(problem_left_typed) as [sourceL].
 destruct parent.(request_origin).(origin_right_typed) as [sourceR].
 pose proof (runL := earlier_heads _ _ queryL (head_lower _ _ queryL (or_introl smallerL)) _ sourceL).
 pose proof (runR := earlier_heads _ _ queryR (head_lower _ _ queryR (or_intror smallerR)) _ sourceR).
 assert (left_flag : Sort.is_sprop parent.(origin_request).(problem_sort) = Sort.is_sprop sb).
 { destruct parent.(origin_request).(problem_type_sorted) as [sorted]. rw shape in sorted.
   exact (template_product_relevance wfΣ hInj sorted). }
 assert (right_flag : Sort.is_sprop parent.(request_origin).(origin_sort) = Sort.is_sprop sb').
 { destruct parent.(request_origin).(origin_type_sorted) as [sorted]. rw own_shape in sorted.
   exact (template_product_relevance wfΣ hInj sorted). }
 exists answer. split.
 - change (graph body (split_compare
     (trans_local (parent.(origin_request).(problem_context) ,, vass na sa A)) (trans B) sb
     (trans_local (parent.(request_origin).(origin_context) ,, vass nb sa' A')) (trans B') sb'
     (trans (template_eta_source na sa sb A B queryL.(head_task_end)))
     (trans (template_eta_source nb sa' sb' A' B' queryR.(head_task_end)))) (Some answer)) in computed.
   unfold template_eta_source in computed. rw !template_trans_eta !trans_local_assumption in computed.
   rw shape own_shape. cbn [trans].
   eapply template_split_function_eta.
   + exact shortcut.
   + now rw nonproof.
   + apply template_split_whnf_product.
   + apply template_split_whnf_product.
   + change (na.(binder_relevance) = nb.(binder_relevance)) in annots. now rw annots ReflectEq.eqb_refl.
   + exact runL.
   + exact runR.
   + eapply template_split_compare_relevance; [symmetry; exact left_flag|symmetry; exact right_flag|exact computed].
 - pose proof (body_conversion := template_split_function_conversion_iff wfΣ hInj endpoint
     na sa sb A B nb sa' sb' A' B' shape own_shape annots sortsA wsA wsA' sortsB wsB').
   exact (iff_trans correct (iff_trans body_conversion (iff_sym conversion))).
Qed.
End FunctionReduction.

Theorem template_split_function_frame_agreement {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 declarations (parent : origin_view_problem (Σ := Σ)) evidence
 (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence)
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (frame : template_split_function_frame parent)
 (earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
   forall T, typing Σ Γ t T ->
   graph (TemplateSplit.step declarations (template_constraint_universes Σ))
     (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end))))
 (earlier_values : forall child residual,
   child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child) :
 template_split_value_agreement declarations parent.
Proof.
 destruct (template_partial_shortcut (trans parent.(origin_request).(problem_left))
   (trans parent.(origin_request).(problem_right))) eqn:shortcut.
 - exact (template_split_shortcut_value_agreement wfΣ hInj hNorm declarations parent shortcut).
 - destruct frame as [na sa sb A B nb sa' sb' A' B' shape own_shape annots sortsA wsA wsA' sortsB wsB'].
   exact (template_split_function_subjects_agreement wfΣ hInj hNorm hComparison declarations parent evidence
     na sa sb A B nb sa' sb' A' B' shape own_shape annots sortsA wsA wsA' sortsB wsB'
     value nonproof shortcut represented earlier_heads earlier_values).
Qed.
