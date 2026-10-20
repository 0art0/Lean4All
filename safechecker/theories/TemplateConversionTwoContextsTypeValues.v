(* Distributed under the terms of the MIT license. *)
(** Type-valued requests reuse exposed type comparison with their original
    certificates. Changing the assigned sorts does not change the decision. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTypeOrigins TemplateConversionPartialOrder PCUICCertifiedComparisonOrder
 PCUICSafeConversionView PCUICSafeConversionComplete TemplateConversionTwoContexts
 TemplateConversionTwoContextsGraph TemplateConversionTwoContextsRelevance
 TemplateConversionTwoContextsProgress TemplateConversionTwoContextsArgumentAgreement
 TemplateConversionTwoContextsInductiveTypes PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Sorts.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Let body := TemplateSplit.step declarations universes.
Local Abbreviation exec := (orec_returns body).

Lemma template_split_head_sort_result Γ s result
 (computed : exec (TemplateSplit.head Γ (Ast.tSort s)) result) :
 result = Some (Ast.tSort s).
Proof.
 pose proof (called := template_split_call_inv declarations universes
   (split_local (request_whnf Γ (Ast.tSort s))) result computed).
 exact (graph_functional body _ _ _ called
   (template_split_whnf_sort declarations universes Γ s)).
Qed.

Lemma template_split_compare_assigned_sorts Γ S s Δ R r t u result S' R'
 (computed : graph body (split_compare Γ (Ast.tSort S) s Δ (Ast.tSort R) r t u) result) :
 graph body (split_compare Γ (Ast.tSort S') s Δ (Ast.tSort R') r t u) result.
Proof.
 apply orec_graph_returns in computed.
 change (exec (TemplateSplit.compare_step declarations universes Γ (Ast.tSort S) s
   Δ (Ast.tSort R) r t u) result) in computed.
 apply (orec_returns_graph body (split_compare _ _ _ _ _ _ _ _)).
 change (exec (TemplateSplit.compare_step declarations universes Γ (Ast.tSort S') s
   Δ (Ast.tSort R') r t u) result).
 unfold TemplateSplit.compare_step in computed |- *.
 destruct (template_partial_shortcut t u); [exact computed|].
 destruct (Sort.is_sprop s && Sort.is_sprop r); [exact computed|].
 destruct (template_split_bind_inv declarations universes _ _ _ computed)
   as [[failed _]|[left [left_run rest]]].
 - discriminate (template_split_head_sort_result Γ S None failed).
 - pose proof (same := template_split_head_sort_result Γ S _ left_run). injection same as ->.
   eapply template_split_bind; [apply template_split_head, template_split_whnf_sort|].
   destruct (template_split_bind_inv declarations universes _ _ _ rest)
     as [[failed _]|[right [right_run tail]]].
   + discriminate (template_split_head_sort_result Δ R None failed).
   + pose proof (same := template_split_head_sort_result Δ R _ right_run). injection same as ->.
     eapply template_split_bind; [apply template_split_head, template_split_whnf_sort|].
     exact tail.
Qed.
End Sorts.

(** All pairings of the three exposed type constructors, including their
    no-confusion cases. *)
Definition template_split_exposed_type_heads (t u : term) : bool :=
 match t, u with
 | tSort _, tSort _ | tProd _ _ _ _ _, tProd _ _ _ _ _
 | tSort _, tProd _ _ _ _ _ | tProd _ _ _ _ _, tSort _
 | tInd _ _ _, tInd _ _ _
 | tInd _ _ _, tSort _ | tSort _, tInd _ _ _
 | tInd _ _ _, tProd _ _ _ _ _ | tProd _ _ _ _ _, tInd _ _ _ => true
 | _, _ => false
 end.

Section ExposedTypes.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).

Theorem template_split_exposed_types_agreement (parent : template_type_origin (Σ := Σ))
 (heads : template_split_exposed_type_heads parent.(types_left).(problem_left)
   parent.(types_right).(problem_left) = true)
 evidence (represented : template_partial_represents (partial_comparison (simulation_types parent)) evidence)
 (earlier_types : forall child residual,
   template_partial_represents (partial_comparison (simulation_types child)) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_type_agreement wfΣ hInj hNorm hComparison declarations child)
 (earlier_values : forall child residual,
   child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_value_agreement declarations child) :
 template_split_type_agreement wfΣ hInj hNorm hComparison declarations parent.
Proof.
 destruct (template_split_type_heads parent.(types_left).(problem_left)
   parent.(types_right).(problem_left)) eqn:simple.
 - apply (template_split_type_heads_agreement wfΣ hInj hNorm hComparison declarations parent simple).
   + apply sq. exists evidence.1. exact (proj1 represented).
   + intros child lower.
     destruct (template_partial_comparison_lower _ _ lower) as [_ select].
     destruct (select evidence represented) as [residual [selected smaller]].
     exact (earlier_types child residual selected smaller).
 - unfold template_split_exposed_type_heads in heads.
   destruct parent.(types_left).(problem_left) eqn:left_shape; try discriminate heads;
     destruct parent.(types_right).(problem_left) eqn:right_shape; try discriminate heads; try discriminate simple.
   all: try solve [eapply (template_split_type_inductive_other_agreement
     wfΣ hInj hNorm hComparison declarations parent _ _ _ _ false);
     [|exact left_shape|exact right_shape]; reflexivity].
   all: try solve [eapply (template_split_type_inductive_other_agreement
     wfΣ hInj hNorm hComparison declarations parent _ _ _ _ true);
     [|exact left_shape|exact right_shape]; reflexivity].
   exact (template_split_type_inductives_agreement wfΣ hInj hNorm hComparison translated
     parent _ _ _ _ _ _ left_shape right_shape evidence represented earlier_values).
Qed.
End ExposedTypes.

Section TypeValues.
Context {cf : checker_flags} {Σ : global_env_ext}.

Definition template_split_value_type_origin (parent : origin_view_problem (Σ := Σ)) S R
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (shape : parent.(origin_request).(problem_type) = tSort S)
 (own_shape : parent.(request_origin).(origin_type) = tSort R) : template_type_origin :=
 {| types_left := parent.(origin_request);
    types_right := origin_problem parent.(request_origin);
    types_left_sort := S; types_right_sort := R;
    types_left_kind := value; types_right_kind := value;
    types_left_shape := shape; types_right_shape := own_shape;
    types_contexts := parent.(request_origin).(origin_contexts) |}.

Definition template_split_exposed_type_value (parent : origin_view_problem (Σ := Σ)) : bool :=
 match parent.(origin_request).(problem_kind), parent.(origin_request).(problem_type),
   parent.(request_origin).(origin_type) with
 | CompareValue, tSort _, tSort _ => template_split_exposed_type_heads
     parent.(origin_request).(problem_left) parent.(origin_request).(problem_right)
 | _, _, _ => false
 end.

Context (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).

Lemma template_split_sorted_value_from_types (parent : origin_view_problem (Σ := Σ)) S R
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (shape : parent.(origin_request).(problem_type) = tSort S)
 (own_shape : parent.(request_origin).(origin_type) = tSort R)
 (computed : template_split_type_agreement wfΣ hInj hNorm hComparison declarations
   (template_split_value_type_origin parent S R value shape own_shape)) :
 template_split_value_agreement declarations parent.
Proof.
 pose (types := template_split_value_type_origin parent S R value shape own_shape).
 change (template_split_type_agreement wfΣ hInj hNorm hComparison declarations types) in computed.
 pose proof (left_flag := template_sorted_problem_nonproof wfΣ hInj hNorm _ _ shape).
 pose proof (right_flag := template_sorted_problem_nonproof wfΣ hInj hNorm
   (origin_problem parent.(request_origin)) _ own_shape).
 exists (conversion_answer (template_type_origin_decide wfΣ hInj hNorm hComparison types)). split.
 - unfold template_split_type_agreement in computed.
   pose proof (at_sorts := template_split_compare_assigned_sorts declarations universes
     _ _ _ _ _ _ _ _ _ S R computed).
   unfold template_split_value_type_origin, types in at_sorts.
   cbn [types_left types_right problem_left problem_context] in at_sorts.
   rw shape own_shape. cbn [trans].
   eapply template_split_compare_relevance; [| |exact at_sorts].
   + cbn [Sort.super Sort.is_sprop]. symmetry. exact left_flag.
   + cbn [Sort.super Sort.is_sprop]. symmetry. exact right_flag.
 - change (conversion_answer (template_type_origin_decide wfΣ hInj hNorm hComparison types) = true <->
     ∥ cumulSpec0 typing Σ parent.(origin_request).(problem_context) Conv
       parent.(origin_request).(problem_left) parent.(origin_request).(problem_right)
       parent.(origin_request).(problem_type) ∥).
   rw shape. change (conversion_answer (template_type_origin_decide wfΣ hInj hNorm hComparison types) = true <->
     template_type_origin_conversion types).
   destruct (template_type_origin_decide wfΣ hInj hNorm hComparison types) as [yes|error no].
   + split; [intro accepted; exact yes|reflexivity].
   + split; [discriminate|intro yes; contradiction].
Qed.

Theorem template_split_sorted_value_agreement (parent : origin_view_problem (Σ := Σ)) S R
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (shape : parent.(origin_request).(problem_type) = tSort S)
 (own_shape : parent.(request_origin).(origin_type) = tSort R)
 (heads : template_split_exposed_type_heads parent.(origin_request).(problem_left)
   parent.(origin_request).(problem_right) = true)
 evidence (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence)
 (earlier_types : forall child residual,
   template_partial_represents (partial_comparison (simulation_types child)) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_type_agreement wfΣ hInj hNorm hComparison declarations child)
 (earlier_values : forall child residual,
   child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_value_agreement declarations child) :
 template_split_value_agreement declarations parent.
Proof.
 pose (types := template_split_value_type_origin parent S R value shape own_shape).
 assert (selected : template_partial_represents (partial_comparison (simulation_types types)) evidence).
 { exact represented. }
 pose proof (computed := template_split_exposed_types_agreement wfΣ hInj hNorm hComparison translated
   types heads evidence selected earlier_types earlier_values).
 exact (template_split_sorted_value_from_types parent S R value shape own_shape computed).
Qed.

Corollary template_split_exposed_type_value_agreement (parent : origin_view_problem (Σ := Σ))
 (heads : template_split_exposed_type_value parent = true)
 evidence (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence)
 (earlier_types : forall child residual,
   template_partial_represents (partial_comparison (simulation_types child)) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_type_agreement wfΣ hInj hNorm hComparison declarations child)
 (earlier_values : forall child residual,
   child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_value_agreement declarations child) :
 template_split_value_agreement declarations parent.
Proof.
 unfold template_split_exposed_type_value in heads.
 destruct parent.(origin_request).(problem_kind) eqn:value; try discriminate heads;
   destruct parent.(origin_request).(problem_type) eqn:shape; try discriminate heads;
   destruct parent.(request_origin).(origin_type) eqn:own_shape; try discriminate heads.
 exact (template_split_sorted_value_agreement parent _ _ value shape own_shape heads
   evidence represented earlier_types earlier_values).
Qed.
End TypeValues.
