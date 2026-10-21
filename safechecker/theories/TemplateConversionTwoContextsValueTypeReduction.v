(* Distributed under the terms of the MIT license. *)
(** Reducing an assigned type preserves the comparison of its subjects.
    Both type readers follow traces retained by the original certificates. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
 PCUICAnnotatedCumulTyping PCUICConversionBoundary PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction PCUICNormalComplete PCUICNormalSound PCUICComputationalNormalCertification.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionRank TemplateConversionTypeOrigins TemplateConversionPartialOrder
 PCUICCertifiedComparisonOrder PCUICSafeConversionView PCUICSafeConversionComplete
 PCUICCertifiedHeadComputation PCUICCertifiedNormalComputation
 TemplateConversionTwoContexts TemplateConversionTwoContextsGraph
 TemplateConversionTwoContextsRelevance TemplateConversionTwoContextsArgumentAgreement
 TemplateConversionTwoContextsTypeReduction PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Lemma template_partial_problem_type_head {cf : checker_flags} {Σ : global_env_ext}
 (p : view_problem (Σ := Σ)) certificate
 (kind : p.(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop p.(problem_sort) = false)
 (represented : view_problem_represents p certificate) :
 exists query : template_head_task (Σ := Σ) p.(problem_context) p.(problem_type),
   template_head_task_size query < comparison_certificate_size certificate.
Proof.
 unfold view_problem_represents in represented. rw kind in represented.
 destruct represented as [[ns [n [nA [normal [relevance ->]]]]]|[S [shape [n [normal ->]]]]].
 - destruct (template_retained_value_heads _ normal (eq_trans relevance nonproof))
     as [[query lower] _]. exists query. exact lower.
 - destruct (template_retained_type_head _ normal) as [query lower].
   pose proof (certified_derivation_size_positive _ query.(head_task_red)).
   pose proof (certified_derivation_size_positive _ query.(head_task_stop)).
   rw shape. exists {| head_task_end := tSort S; head_task_red := C.dn_red_refl Σ _ _;
     head_task_stop := C.dn_whnf_sort Σ _ S |}.
   change (2 < certified_derivation_size _ normal).
   unfold template_head_task_size in lower. lia.
Qed.

Lemma template_split_head_first_step {cf : checker_flags} {Σ : global_env_ext} Γ A
 (query : template_head_task (Σ := Σ) Γ A)
 (reduces : C.whnf Σ Γ A -> False) :
 exists B (step : C.whred1 Σ Γ A B) (tail : template_head_task (Σ := Σ) Γ B),
   tail.(head_task_end) = query.(head_task_end) /\
   template_head_task_size tail < template_head_task_size query.
Proof.
 destruct query as [endpoint trace stopped]. unfold C.whred in trace. depelim trace.
 - contradiction (reduces stopped).
 - exists u, trace1, {| head_task_end := endpoint; head_task_red := trace2; head_task_stop := stopped |}.
   split; [reflexivity|].
   change (certified_derivation_size _ trace2 + certified_derivation_size _ stopped <
     S (certified_derivation_size _ trace1 + certified_derivation_size _ trace2) +
       certified_derivation_size _ stopped). lia.
Qed.

Section Execution.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Let body := TemplateSplit.step declarations universes.
Local Abbreviation exec := (orec_returns body).

Lemma template_split_type_head_left_prefix Γ Δ A B C s r t u endpoint answer
 (shortcut : template_partial_shortcut t u = false)
 (nonproof : Sort.is_sprop s && Sort.is_sprop r = false)
 (original : graph body (split_local (request_whnf Γ A)) (Some endpoint))
 (residual : graph body (split_local (request_whnf Γ C)) (Some endpoint))
 (compared : graph body (split_compare Γ C s Δ B r t u) (Some answer)) :
 graph body (split_compare Γ A s Δ B r t u) (Some answer).
Proof.
 apply orec_graph_returns in compared.
 change (exec (TemplateSplit.compare_step declarations universes Γ C s Δ B r t u) (Some answer)) in compared.
 apply (orec_returns_graph body (split_compare _ _ _ _ _ _ _ _)).
 change (exec (TemplateSplit.compare_step declarations universes Γ A s Δ B r t u) (Some answer)).
 unfold TemplateSplit.compare_step in compared |- *. rw shortcut nonproof in compared |- *.
 destruct (template_split_bind_inv declarations universes _ _ _ compared)
   as [[failed impossible]|[exposed [read tail]]]; [discriminate impossible|].
 pose proof (same := graph_functional body (split_local (request_whnf Γ C)) _ _
   (template_split_call_inv declarations universes (split_local (request_whnf Γ C)) _ read) residual).
 injection same as ->. eapply template_split_bind; [apply template_split_head; exact original|exact tail].
Qed.

Lemma template_split_type_head_right_prefix Γ Δ A B C s r t u endpoint answer
 (shortcut : template_partial_shortcut t u = false)
 (nonproof : Sort.is_sprop s && Sort.is_sprop r = false)
 (original : graph body (split_local (request_whnf Δ B)) (Some endpoint))
 (residual : graph body (split_local (request_whnf Δ C)) (Some endpoint))
 (compared : graph body (split_compare Γ A s Δ C r t u) (Some answer)) :
 graph body (split_compare Γ A s Δ B r t u) (Some answer).
Proof.
 apply orec_graph_returns in compared.
 change (exec (TemplateSplit.compare_step declarations universes Γ A s Δ C r t u) (Some answer)) in compared.
 apply (orec_returns_graph body (split_compare _ _ _ _ _ _ _ _)).
 change (exec (TemplateSplit.compare_step declarations universes Γ A s Δ B r t u) (Some answer)).
 unfold TemplateSplit.compare_step in compared |- *. rw shortcut nonproof in compared |- *.
 destruct (template_split_bind_inv declarations universes _ _ _ compared)
   as [[failed impossible]|[exposed [read tail]]]; [discriminate impossible|].
 eapply template_split_bind; [exact read|].
 destruct (template_split_bind_inv declarations universes _ _ _ tail)
   as [[failed impossible]|[exposed' [read' worker]]]; [discriminate impossible|].
 pose proof (same := graph_functional body (split_local (request_whnf Δ C)) _ _
   (template_split_call_inv declarations universes (split_local (request_whnf Δ C)) _ read') residual).
 injection same as ->. eapply template_split_bind; [apply template_split_head; exact original|exact worker].
Qed.
End Execution.

Section Agreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations)
 (parent : origin_view_problem (Σ := Σ)) evidence
 (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence)
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (shortcut : template_partial_shortcut (trans parent.(origin_request).(problem_left))
   (trans parent.(origin_request).(problem_right)) = false).
Let universes := template_constraint_universes Σ.
Let body := TemplateSplit.step declarations universes.
Variable earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
 template_partial_evidence_lt
   (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
 forall T, typing Σ Γ t T ->
 graph body (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end))).
Variable earlier_values : forall child residual,
 child.(origin_request).(problem_kind) = CompareValue ->
 template_partial_represents (partial_comparison (simulation_value child)) residual ->
 template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child.

Lemma template_split_earlier_type_reduct child
 (lower : origin_forest_lt child parent)
 (kind : child.(origin_request).(problem_kind) = CompareValue) :
 template_split_value_agreement declarations child.
Proof.
 destruct lower as [_ select]. destruct (select evidence.1 (proj1 represented)) as [forest [selected smaller]].
 exact (earlier_values child (forest,0) kind (conj selected eq_refl) (or_introl smaller)).
Qed.

Lemma template_split_type_query_graph Γ A (query : template_head_task (Σ := Σ) Γ A)
 (bound : template_head_task_size query < comparison_forest_size evidence.1)
 T (typed : typing Σ Γ A T) :
 graph body (split_local (request_whnf (trans_local Γ) (trans A))) (Some (trans query.(head_task_end))).
Proof.
 apply (earlier_heads Γ A query) with (T := T); [|exact typed].
 left. cbn [fst]. now rw template_task_forest_size.
Qed.

Lemma template_split_reducing_left_assigned_type
 (query : template_head_task (Σ := Σ) parent.(origin_request).(problem_context)
   parent.(origin_request).(problem_type))
 (bound : template_head_task_size query < comparison_forest_size evidence.1)
 (reduces : C.whnf Σ parent.(origin_request).(problem_context)
   parent.(origin_request).(problem_type) -> False) :
 template_split_value_agreement declarations parent.
Proof.
 destruct (template_split_head_first_step _ _ query reduces) as [A [step [tail [same smaller]]]].
 destruct parent.(origin_request).(problem_type_sorted) as [source].
 pose proof (computational := certified_head_derivation_computation wfΣ hNorm hInj
   (certified_type_computation wfΣ hNorm hInj hComparison) _ step _ source).
 destruct (ComputationalCertification.computation_step_sound wfΣ hInj computational source)
   as [target conversion].
 pose (sorted := sq target). pose (converted := sq conversion).
 assert (left : ∥ typing Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) A ∥).
 { destruct parent.(origin_request).(problem_left_typed) as [subject]. apply sq.
   exact (type_Cumul Σ _ _ _ _ _ subject target conversion). }
 assert (right : ∥ typing Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_right) A ∥).
 { destruct parent.(origin_request).(problem_right_typed) as [subject]. apply sq.
   exact (type_Cumul Σ _ _ _ _ _ subject target conversion). }
 pose (child := origin_after_left_type_step parent A left right sorted).
 assert (supported : origin_forest_supported parent).
 { apply sq. exists evidence.1. exact (proj1 represented). }
 pose (lower := origin_after_left_type_step_lower (sq wfΣ) (sq hInj) (sq hNorm) parent A left right sorted
   (sq step) converted value nonproof supported).
 destruct (template_split_earlier_type_reduct child lower eq_refl) as [answer [computed correct]].
 pose proof (run := template_split_type_query_graph _ _ query bound _ source).
 assert (tail_bound : template_head_task_size tail < comparison_forest_size evidence.1) by lia.
 pose proof (run_tail := template_split_type_query_graph _ _ tail tail_bound _ target).
 rw same in run_tail.
 assert (flags : Sort.is_sprop parent.(origin_request).(problem_sort) &&
   Sort.is_sprop parent.(request_origin).(origin_sort) = false) by now rw nonproof.
 exists answer. split.
 - exact (template_split_type_head_left_prefix declarations universes _ _ _ _ _ _ _ _ _ _ answer
     shortcut flags run run_tail computed).
 - rw correct. split; intros [comparison].
   + destruct parent.(origin_request).(problem_left_typed) as [subject].
     apply sq. exact (conversion_retype wfΣ comparison subject).
   + destruct left as [subject]. apply sq. exact (conversion_retype wfΣ comparison subject).
Qed.

Lemma template_split_reducing_right_assigned_type
 (query : template_head_task (Σ := Σ) parent.(request_origin).(origin_context)
   parent.(request_origin).(origin_type))
 (bound : template_head_task_size query < comparison_forest_size evidence.1)
 (reduces : C.whnf Σ parent.(request_origin).(origin_context)
   parent.(request_origin).(origin_type) -> False) :
 template_split_value_agreement declarations parent.
Proof.
 destruct (template_split_head_first_step _ _ query reduces) as [A [step [tail [same smaller]]]].
 destruct parent.(request_origin).(origin_type_sorted) as [source].
 pose proof (computational := certified_head_derivation_computation wfΣ hNorm hInj
   (certified_type_computation wfΣ hNorm hInj hComparison) _ step _ source).
 destruct (ComputationalCertification.computation_step_sound wfΣ hInj computational source)
   as [target conversion].
 pose (sorted := sq target). pose (converted := sq conversion).
 assert (typed : ∥ typing Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) A ∥).
 { destruct parent.(request_origin).(origin_right_typed) as [subject]. apply sq.
   exact (type_Cumul Σ _ _ _ _ _ subject target conversion). }
 pose (child := origin_after_right_type_step parent A typed sorted).
 assert (supported : origin_forest_supported parent).
 { apply sq. exists evidence.1. exact (proj1 represented). }
 pose (lower := origin_after_right_type_step_lower (sq wfΣ) (sq hInj) (sq hNorm) parent A typed sorted
   (sq step) converted value nonproof supported).
 destruct (template_split_earlier_type_reduct child lower value) as [answer [computed correct]].
 pose proof (run := template_split_type_query_graph _ _ query bound _ source).
 assert (tail_bound : template_head_task_size tail < comparison_forest_size evidence.1) by lia.
 pose proof (run_tail := template_split_type_query_graph _ _ tail tail_bound _ target).
 rw same in run_tail.
 assert (flags : Sort.is_sprop parent.(origin_request).(problem_sort) &&
   Sort.is_sprop parent.(request_origin).(origin_sort) = false) by now rw nonproof.
 exists answer. split.
 - exact (template_split_type_head_right_prefix declarations universes _ _ _ _ _ _ _ _ _ _ answer
     shortcut flags run run_tail computed).
 - exact correct.
Qed.

Theorem template_split_value_assigned_types_agreement
 (stopped : C.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ->
   C.whnf Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ->
   template_split_value_agreement declarations parent) :
 template_split_value_agreement declarations parent.
Proof.
 destruct represented as [[left [right [forest [repL repR]]]] syntax].
 destruct (template_partial_problem_type_head parent.(origin_request) left value nonproof repL)
   as [queryL boundL].
 assert (own_nonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
 { rw (origin_relevance (sq wfΣ) (sq hInj) (sq hNorm) parent.(request_origin)). exact nonproof. }
 destruct (template_partial_problem_type_head (origin_problem parent.(request_origin)) right value own_nonproof repR)
   as [queryR boundR].
 assert (left_bound : template_head_task_size queryL < comparison_forest_size evidence.1).
 { rw forest. change (template_head_task_size queryL <
     comparison_certificate_size left + (comparison_certificate_size right + 0)). lia. }
 assert (right_bound : template_head_task_size queryR < comparison_forest_size evidence.1).
 { rw forest. change (template_head_task_size queryR <
     comparison_certificate_size left + (comparison_certificate_size right + 0)). lia. }
 destruct (eq_dec parent.(origin_request).(problem_type) queryL.(head_task_end)) as [sameL|differentL].
 - destruct (eq_dec parent.(request_origin).(origin_type) queryR.(head_task_end)) as [sameR|differentR].
   + apply stopped; [rw sameL; exact queryL.(head_task_stop)|rw sameR; exact queryR.(head_task_stop)].
   + apply (template_split_reducing_right_assigned_type queryR right_bound).
     intro normal. apply differentR.
     exact (whnf_reduct_unique wfΣ hNorm hInj (C.dn_red_refl Σ _ _) normal queryR.(head_task_red) queryR.(head_task_stop)).
 - apply (template_split_reducing_left_assigned_type queryL left_bound).
   intro normal. apply differentL.
   exact (whnf_reduct_unique wfΣ hNorm hInj (C.dn_red_refl Σ _ _) normal queryL.(head_task_red) queryL.(head_task_stop)).
Qed.
End Agreement.
