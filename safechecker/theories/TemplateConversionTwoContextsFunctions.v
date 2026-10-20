(* Distributed under the terms of the MIT license. *)
(** Function comparison follows each source's own eta-body certificate.
    Operands are exposed before entering the two binder contexts. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction PCUICNormalComplete.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
 TemplateConversionContexts TemplateConversionRank TemplateConversionPartial TemplateConversionPartialOrder
 TemplateConversionTypeOrigins TemplateConversionComparison TemplateConversionOriginPrefixes
 TemplateConversionPositive TemplateConversionSingletonProgress PCUICSafeConversionComplete PCUICConversionCongruence
 PCUICCertifiedComparisonOrder TemplateConversionTwoContexts TemplateConversionTwoContextsGraph
 TemplateConversionTwoContextsRelevance.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Definition template_split_value_progress {cf : checker_flags} {Σ : global_env_ext}
 (declarations : Ast.Env.global_declarations) (p : origin_view_problem (Σ := Σ)) : Prop :=
 exists answer, graph (TemplateSplit.step declarations (template_constraint_universes Σ))
   (split_compare (trans_local p.(origin_request).(problem_context))
     (trans p.(origin_request).(problem_type)) p.(origin_request).(problem_sort)
     (trans_local p.(request_origin).(origin_context))
     (trans p.(request_origin).(origin_type)) p.(request_origin).(origin_sort)
     (trans p.(origin_request).(problem_left)) (trans p.(origin_request).(problem_right))) (Some answer).

Section Functions.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations).
Local Abbreviation universes := (template_constraint_universes Σ).
Let body := TemplateSplit.step declarations universes.

Lemma template_split_retained_stopped_head (p : view_problem (Σ := Σ)) certificate evidence
 (value : p.(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop p.(problem_sort) = false)
 (represented : view_problem_represents p certificate)
 (bounded : comparison_certificate_size certificate <= comparison_forest_size evidence.1)
 (normal : ∥ C.whnf Σ p.(problem_context) p.(problem_left) ∥)
 (earlier : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
   forall T, typing Σ Γ t T ->
   graph body (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end)))) :
 graph body (split_local (request_whnf (trans_local p.(problem_context)) (trans p.(problem_left))))
   (Some (trans p.(problem_left))).
Proof.
 destruct (template_partial_problem_head p certificate value nonproof represented) as [query smaller].
 assert (lower : template_partial_evidence_lt
   (template_task_forest (task_head _ _ query), template_task_syntax (task_head _ _ query)) evidence).
 { left. cbn [fst]. rw template_task_forest_size. cbn [template_task_certificate]. lia. }
 destruct p.(problem_left_typed) as [typed].
 pose proof (execution := earlier _ _ query lower _ typed).
 destruct normal as [normal].
 pose proof (same := whnf_reduct_unique wfΣ hNorm hInj query.(head_task_red) query.(head_task_stop)
   (C.dn_red_refl Σ _ _) normal).
 now rw same in execution.
Qed.

Lemma template_split_function_body_graph (parent : origin_view_problem (Σ := Σ)) forest
 na sa sb A B nb sa' sb' A' B'
 (shape : parent.(origin_request).(problem_type) = tProd na sa sb A B)
 (own_shape : parent.(request_origin).(origin_type) = tProd nb sa' sb' A' B')
 (annots : eq_binder_annot na nb) (sortsA : compare_sort Σ Conv sa sa')
 (wsA : wf_sort Σ sa) (wsA' : wf_sort Σ sa')
 (sortsB : compare_sort Σ Conv sb sb') (wsB' : wf_sort Σ sb')
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (left_head : ∥ C.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) ∥)
 (right_head : ∥ C.whnf Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) ∥)
 (represented : template_simulation_represents (simulation_value parent) forest)
 (earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) (forest, 0) ->
   forall T, typing Σ Γ t T ->
   graph body (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end))))
 answer
 (shortcut : template_partial_shortcut (trans parent.(origin_request).(problem_left))
   (trans parent.(origin_request).(problem_right)) = false)
 (execution : graph body (split_compare
   (trans_local (parent.(origin_request).(problem_context) ,, vass na sa A)) (trans B) sb
   (trans_local (parent.(request_origin).(origin_context) ,, vass nb sa' A')) (trans B') sb'
   (trans (template_eta_source na sa sb A B parent.(origin_request).(problem_left)))
   (trans (template_eta_source nb sa' sb' A' B' parent.(origin_request).(problem_right)))) (Some answer)) :
 graph body (split_compare (trans_local parent.(origin_request).(problem_context))
   (trans parent.(origin_request).(problem_type)) parent.(origin_request).(problem_sort)
   (trans_local parent.(request_origin).(origin_context))
   (trans parent.(request_origin).(origin_type)) parent.(request_origin).(origin_sort)
   (trans parent.(origin_request).(problem_left)) (trans parent.(origin_request).(problem_right))) (Some answer).
Proof.
   assert (own_nonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
   { rw (origin_relevance (sq wfΣ) (sq hInj) (sq hNorm) parent.(request_origin)). exact nonproof. }
   destruct represented as [left [right [-> [left_rep right_rep]]]].
   assert (left_bound : comparison_certificate_size left <=
     comparison_forest_size ([left;right], 0).1).
   { change (comparison_certificate_size left <=
       comparison_certificate_size left + (comparison_certificate_size right + 0)). lia. }
   assert (right_bound : comparison_certificate_size right <=
     comparison_forest_size ([left;right], 0).1).
   { change (comparison_certificate_size right <=
       comparison_certificate_size left + (comparison_certificate_size right + 0)). lia. }
   pose proof (left_ready := template_split_retained_stopped_head parent.(origin_request) left _
     value nonproof left_rep left_bound left_head earlier_heads).
   pose proof (right_ready := template_split_retained_stopped_head (origin_problem parent.(request_origin)) right _
     value own_nonproof right_rep right_bound right_head earlier_heads).
   assert (left_flag : Sort.is_sprop parent.(origin_request).(problem_sort) = Sort.is_sprop sb).
   { destruct parent.(origin_request).(problem_type_sorted) as [sorted]. rw shape in sorted.
     exact (template_product_relevance wfΣ hInj sorted). }
   assert (right_flag : Sort.is_sprop parent.(request_origin).(origin_sort) = Sort.is_sprop sb').
   { destruct parent.(request_origin).(origin_type_sorted) as [sorted]. rw own_shape in sorted.
     exact (template_product_relevance wfΣ hInj sorted). }
   unfold template_eta_source in execution. rw !template_trans_eta !trans_local_assumption in execution.
   rw shape own_shape. cbn [trans].
   eapply template_split_function_eta.
   + exact shortcut.
   + now rw nonproof.
   + apply template_split_whnf_product.
   + apply template_split_whnf_product.
   + change (na.(binder_relevance) = nb.(binder_relevance)) in annots.
     now rw annots ReflectEq.eqb_refl.
   + exact left_ready.
   + exact right_ready.
   + eapply template_split_compare_relevance; [symmetry; exact left_flag|symmetry; exact right_flag|exact execution].
Qed.

Theorem template_split_function_progress (parent : origin_view_problem (Σ := Σ)) forest
 na sa sb A B nb sa' sb' A' B'
 (shape : parent.(origin_request).(problem_type) = tProd na sa sb A B)
 (own_shape : parent.(request_origin).(origin_type) = tProd nb sa' sb' A' B')
 (annots : eq_binder_annot na nb) (sortsA : compare_sort Σ Conv sa sa')
 (wsA : wf_sort Σ sa) (wsA' : wf_sort Σ sa')
 (sortsB : compare_sort Σ Conv sb sb') (wsB' : wf_sort Σ sb')
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (left_head : ∥ C.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) ∥)
 (right_head : ∥ C.whnf Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) ∥)
 (represented : template_simulation_represents (simulation_value parent) forest)
 (earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) (forest, 0) ->
   forall T, typing Σ Γ t T ->
   graph body (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end))))
 (earlier_values : forall child, origin_forest_lt child parent ->
   template_split_value_progress declarations child) :
 template_split_value_progress declarations parent.
Proof.
 destruct (template_partial_shortcut (trans parent.(origin_request).(problem_left))
   (trans parent.(origin_request).(problem_right))) eqn:shortcut.
 - exists true. now apply template_split_compare_shortcut.
 - assert (supported : origin_forest_supported parent).
   { apply sq. exists forest. exact represented. }
   pose (child := origin_function_body (sq wfΣ) (sq hInj) parent
     na sa sb A B nb sa' sb' A' B' shape own_shape annots sortsA wsA wsA' sortsB wsB').
   pose (lower := origin_function_body_lower (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) parent
     na sa sb A B nb sa' sb' A' B' shape own_shape annots sortsA wsA wsA' sortsB wsB'
     value nonproof left_head right_head supported).
   destruct (earlier_values child lower) as [answer execution].
   exists answer. exact (template_split_function_body_graph parent forest
     na sa sb A B nb sa' sb' A' B' shape own_shape annots sortsA wsA wsA' sortsB wsB'
     value nonproof left_head right_head represented earlier_heads answer shortcut execution).
Qed.
End Functions.
