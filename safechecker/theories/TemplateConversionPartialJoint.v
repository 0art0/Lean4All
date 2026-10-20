(* Distributed under the terms of the MIT license. *)
(** Joint induction with head evaluation and type readers discharged.
    The remaining premises are local comparison steps under the same
    strictly smaller-certificate hypothesis. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICSize.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
 PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionRank TemplateConversionPartialOrder TemplateConversionPartialHeadProgress
 TemplateConversionPrincipalOrder TemplateConversionPartialTypes TemplateConversionTypeOrigins
 PCUICCertifiedComparisonOrder PartialFixpointGraph.
From MetaRocq.SafeChecker Require Import TemplateConversionLocalModel.
From Partial Require Import Partial PFix.
From Stdlib Require Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Joint.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).

Variable comparison_progress : template_partial_obligation (Σ := Σ) -> Prop.

Definition template_partial_joint_core (request : template_partial_obligation (Σ := Σ)) : Prop :=
 match request with
 | partial_evaluation task => template_partial_head_call_progress (declarations := declarations) (model := template_partial_local_model declarations universes) task
 | partial_comparison (simulation_types p) =>
     template_partial_type_agreement wfΣ hInj hNorm hComparison declarations p
 | _ => comparison_progress request
 end.

Definition template_partial_comparison_branch (request : template_partial_obligation (Σ := Σ)) : Prop :=
 match request with
 | partial_evaluation _ => False
 | _ => True
 end.

(** Head evaluation, principal inference and application of inferred types
    are proved by the induction itself. Only comparison branches are passed
    to [step]; their recursive hypothesis includes all these operations. *)
Theorem template_partial_joint_induction
 (step : forall parent evidence,
   template_partial_comparison_branch parent -> template_partial_represents parent evidence ->
   (forall child residual, template_principal_represents child residual ->
     template_partial_evidence_lt residual evidence ->
     template_principal_progress (declarations := declarations) universes template_partial_joint_core child) ->
   template_partial_joint_core parent) :
 forall request, ∥ {evidence & template_principal_represents request evidence} ∥ ->
 template_principal_progress (declarations := declarations) universes template_partial_joint_core request.
Proof.
 apply (template_principal_simulation_induction wfΣ hNorm hInj translated universes
   template_partial_joint_core).
 - intros Γ U query ready u typed. exact (ready (tSort u) typed).
 - intros parent evidence represented earlier.
   destruct parent as [request|task|Γ t u|Γ Δ t u].
   + exact (step (partial_comparison request) evidence I represented earlier).
   + destruct task as [Γ t parent|Γ A B s parent|Γ t u A s parent].
     * cbn [template_partial_represents] in represented. subst evidence.
       apply (template_partial_head_body wfΣ hInj hNorm hComparison translated (model := template_partial_local_model declarations universes)).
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
       change (template_partial_type_agreement wfΣ hInj hNorm hComparison declarations p) in ready.
       unfold template_partial_type_agreement in ready.
       rw (template_partial_guard_answer wfΣ hInj hNorm hComparison
         Γ A B n m s s left right) in ready.
       exact ready.
     * exact I.
   + exact (step (partial_neutral Γ t u) evidence I represented earlier).
   + exact (step (partial_neutral_between Γ Δ t u) evidence I represented earlier).
Qed.
End Joint.
