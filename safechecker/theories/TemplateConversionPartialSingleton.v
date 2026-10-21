(* Distributed under the terms of the MIT license. *)
(** Singleton reduction follows the same retained comparison as the annotated
    rule. Rejection never evaluates the scrutinee or the branch reduct. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalCertificate
 PCUICComputationalNormalCertification PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
 PCUICSafeConversionComplete TemplateSyntaxEquality TemplateConversionCase TemplateConversionEnvironment TemplateConversionSingleton TemplateConversionPartial
 PartialFixpointGraph TemplateConversionPartialGraph TemplateConversionPartialReduction
 TemplateConversionPartialOrder TemplateConversionPartialTypes TemplateConversionRank
 TemplateConversionTypeOrigins PCUICCertifiedComparisonOrder PCUICCertifiedHeadComputation TemplateConversionHeadOrder.
From MetaRocq.SafeChecker Require Import TemplateConversionLocalModel.
From Partial Require Import Partial PFix.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module D := PCUICDeepNormal.
Module C := TypingCertificates.

Section Simulation.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).
Context `{model : template_local_model declarations universes}.

Theorem template_partial_singleton_simulation Γ ci p c brs T
 (d : D.irrelevant_case_data Σ Γ ci p c brs)
 (typed : typing Σ Γ (tCase ci p c brs) T) guard result
 (compared : template_local_call (request_compare (trans_local (D.ic_context d))
   (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (trans (D.ic_left d)) (trans (D.ic_right d))) (Some guard))
 (continued : constructor_fields_are_proofs d.(D.ic_cdecl) && guard = true -> template_local_call
   (request_whnf (trans_local Γ) (trans (D.ic_reduct d))) (Some result)) :
 template_local_call (request_whnf (trans_local Γ) (trans (tCase ci p c brs)))
   (if constructor_fields_are_proofs d.(D.ic_cdecl) && guard then Some result else Some (trans (tCase ci p c brs))).
Proof.
 destruct (constructor_fields_are_proofs d.(D.ic_cdecl) && guard) eqn:answer.
 - apply Bool.andb_true_iff in answer as [fields accepted].
   subst guard.
   destruct (eqb_template_term (trans (D.ic_reduct d)) (trans (tCase ci p c brs))) eqn:same.
   + change (eqb (trans (D.ic_reduct d)) (trans (tCase ci p c brs)) = true) in same.
     apply ReflectEq.eqb_eq in same. rw -same. exact (continued eq_refl).
   +
     apply template_generic_whnf_case.
     destruct (template_declared_inductive wfΣ translated d.(D.ic_declared))
       as [rawmd [rawid [[block metadata] lookup]]].
     pose proof (raw_branches := f_equal (map template_erased_branch) d.(D.ic_one_branch)).
     unfold TemplatePartial.p_case_step.
     cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
     rw lookup (template_translated_relevance _ _ _ _ _ _ metadata) d.(D.ic_relevance)
       (template_translated_inductive_constructors _ _ _ _ _ _ metadata)
       d.(D.ic_one_constructor) raw_branches (template_singleton_permission d rawid metadata).
     cbn [map Ast.pinvert TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
     rw (template_singleton_motive_application wfΣ d typed block metadata).
     cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind template_erased_branch].
     rw (template_singleton_branch_application wfΣ d typed block metadata).
     cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
     eapply template_generic_bind.
     * apply template_generic_compare.
       rw -(template_singleton_context_trans d) trans_local_length -trans_lift.
       exact compared.
     * rw template_constructor_proof_fields fields. cbn.
       unfold TemplatePartial.p_singleton_finish.
       cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
       destruct (template_singleton_reduct_trans d) as [values [computed reduct]].
       rw trans_local_length in computed.
       rw trans_local_length computed reduct.
       change (eqb_template_term (trans (D.ic_reduct d))
         (Ast.tCase ci (template_erased_predicate p) (trans c)
           (map template_erased_branch brs)) = false) in same.
       rw raw_branches in same.
       rw same. apply template_generic_head. exact (continued eq_refl).
 - apply template_generic_whnf_case.
   destruct (template_declared_inductive wfΣ translated d.(D.ic_declared))
     as [rawmd [rawid [[block metadata] lookup]]].
   pose proof (raw_branches := f_equal (map template_erased_branch) d.(D.ic_one_branch)).
   unfold TemplatePartial.p_case_step.
   cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
   rw lookup (template_translated_relevance _ _ _ _ _ _ metadata) d.(D.ic_relevance)
     (template_translated_inductive_constructors _ _ _ _ _ _ metadata)
     d.(D.ic_one_constructor) raw_branches (template_singleton_permission d rawid metadata).
   cbn [map Ast.pinvert TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
   rw (template_singleton_motive_application wfΣ d typed block metadata).
   cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind template_erased_branch].
   rw (template_singleton_branch_application wfΣ d typed block metadata).
   cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
   eapply template_generic_bind.
   + apply template_generic_compare.
     rw -(template_singleton_context_trans d) trans_local_length -trans_lift.
     exact compared.
   + rw template_constructor_proof_fields answer.
     pose proof (shape := f_equal trans
       (f_equal (fun branches => tCase ci p c branches) d.(D.ic_one_branch))).
     rw shape. template_local_constructor.
Qed.

Corollary template_partial_certified_singleton Γ ci p c brs
 (d : C.irrelevant_case_data Σ Γ ci p c brs) guard result
 (compared : template_local_call (request_compare (trans_local (C.ic_context d))
   (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (trans (C.ic_left d)) (trans (C.ic_right d))) (Some guard))
 (continued : constructor_fields_are_proofs d.(C.ic_cdecl) && guard = true -> template_local_call
   (request_whnf (trans_local Γ) (trans (C.ic_reduct d))) (Some result)) :
 template_local_call (request_whnf (trans_local Γ) (trans (tCase ci p c brs)))
   (if constructor_fields_are_proofs d.(C.ic_cdecl) && guard then Some result else Some (trans (tCase ci p c brs))).
Proof.
 exact (template_partial_singleton_simulation Γ ci p c brs _
   (computational_case_data wfΣ Γ ci p c brs d) d.(C.ic_case_typing)
   guard result compared continued).
Qed.
Section Ranked.
Context (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ).

Let local_type_agreement (p : template_type_origin (Σ := Σ)) : Prop :=
 template_local_call (template_partial_type_request p)
   (Some (conversion_answer (template_type_origin_decide wfΣ hInj hNorm hComparison p))).

Theorem template_partial_ranked_singleton_step Γ ci p c brs
 (d : C.irrelevant_case_data Σ Γ ci p c brs) nl nr
 (left : C.deep_type Σ (C.ic_context d) (C.ic_left d) nl d.(C.ic_sort))
 (right : C.deep_type Σ (C.ic_context d) (C.ic_right d) nr d.(C.ic_sort))
 (equal : normal_case_guard Σ d.(C.ic_cdecl) nl nr = true) w (rest : C.whred Σ Γ (C.ic_reduct d) w)
 (stop : C.whnf Σ Γ w) :
 let parent := task_head Γ (tCase ci p c brs)
   {| head_task_end := w; head_task_red := C.dn_red_step Σ Γ _ _ w
      (C.dn_iota_irrel Σ Γ ci p c brs d nl nr left right equal) rest;
      head_task_stop := stop |} in
 (forall child, template_partial_obligation_lt
    (partial_comparison (simulation_types child)) (partial_evaluation parent) ->
    local_type_agreement child) ->
 (forall Δ t (query : template_head_task (Σ := Σ) Δ t),
    template_partial_obligation_lt (partial_evaluation (task_head Δ t query))
      (partial_evaluation parent) ->
    forall A, typing Σ Δ t A -> template_local_call (request_whnf (trans_local Δ) (trans t))
      (Some (trans query.(head_task_end)))) ->
 template_local_call (request_whnf (trans_local Γ) (trans (tCase ci p c brs))) (Some (trans w)).
Proof.
 cbn zeta. intros earlier_comparisons earlier_heads.
 pose proof (compared := earlier_comparisons _
   (template_partial_step_guard_lower wfΣ Γ ci p c brs d nl nr left right equal w rest stop)).
 unfold local_type_agreement in compared.
 rw (template_partial_guard_answer wfΣ hInj hNorm hComparison _ _ _ _ _ _ _ left right)
   (normal_case_guard_comparison _ _ _ _ equal) in compared.
 replace (Some (trans w)) with
   (if constructor_fields_are_proofs d.(C.ic_cdecl) && true then Some (trans w)
    else Some (trans (tCase ci p c brs)))
   by (rw (normal_case_guard_fields _ _ _ _ equal); reflexivity).
 apply (template_partial_certified_singleton Γ ci p c brs d true (trans w) compared).
 intro accepted.
 pose (query := ({| head_task_end := w; head_task_red := rest; head_task_stop := stop |}
   : template_head_task (Σ := Σ) Γ (C.ic_reduct d))).
 eapply (earlier_heads Γ (C.ic_reduct d) query).
 - apply template_partial_evaluation_lower, template_head_reduct_smaller.
 - exact (template_head_step_preserves_typing wfΣ hInj hNorm hComparison d.(C.ic_case_typing)
     (C.dn_iota_irrel Σ Γ ci p c brs d nl nr left right equal)).
Qed.

Theorem template_partial_ranked_singleton_stop Γ ci p c brs
 (d : C.irrelevant_case_data Σ Γ ci p c brs) nl nr
 (left : C.deep_type Σ (C.ic_context d) (C.ic_left d) nl d.(C.ic_sort))
 (right : C.deep_type Σ (C.ic_context d) (C.ic_right d) nr d.(C.ic_sort))
 (different : normal_case_guard Σ d.(C.ic_cdecl) nl nr = false)
 (red : C.whred Σ Γ (tCase ci p c brs) (tCase ci p c brs)) :
 let parent := task_head Γ (tCase ci p c brs)
   {| head_task_end := tCase ci p c brs; head_task_red := red;
      head_task_stop := C.dn_whnf_ne Σ Γ _
        (C.dn_whne_case_irrel Σ Γ ci p c brs d nl nr left right different) |} in
 (forall child, template_partial_obligation_lt
    (partial_comparison (simulation_types child)) (partial_evaluation parent) ->
    local_type_agreement child) ->
 template_local_call (request_whnf (trans_local Γ) (trans (tCase ci p c brs)))
   (Some (trans (tCase ci p c brs))).
Proof.
 cbn zeta. intro earlier.
 pose proof (compared := earlier _
   (template_partial_stuck_guard_lower wfΣ Γ ci p c brs d nl nr left right different red)).
 unfold local_type_agreement in compared.
 rw (template_partial_guard_answer wfΣ hInj hNorm hComparison _ _ _ _ _ _ _ left right) in compared.
 pose proof (run := template_partial_certified_singleton Γ ci p c brs d
   (normal_form_eqb Σ nl nr) (trans (tCase ci p c brs)) compared
   ltac:(intro accepted; change (normal_case_guard Σ d.(C.ic_cdecl) nl nr = true) in accepted;
     rw different in accepted; discriminate)).
 now destruct (constructor_fields_are_proofs d.(C.ic_cdecl) && normal_form_eqb Σ nl nr) in run.
Qed.
End Ranked.
End Simulation.
