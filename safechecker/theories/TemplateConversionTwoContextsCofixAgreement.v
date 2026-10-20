(* Distributed under the terms of the MIT license. *)
(** Cofixpoint values compare their retained recursive blocks at positive
    types. Both passes descend in the same certificate forest. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
 PCUICAnnotatedCumulTyping PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction PCUICNormalSound.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionPartialOrder TemplateConversionTypeOrigins TemplateConversionContexts
 PCUICCertifiedComparisonOrder PCUICSafeConversionView PCUICSafeConversionComplete PCUICConversionCongruence
 TemplateConversionTwoContexts TemplateConversionTwoContextsGraph TemplateConversionTwoContextsNeutralAgreement
 TemplateConversionTwoContextsProgress TemplateConversionTwoContextsArgumentAgreement
 TemplateConversionTwoContextsBlockAgreement TemplateConversionTwoContextsNeutralMismatch
 TemplateConversionTwoContextsNeutralValues TemplateConversionPartialSimulation
 TemplateConversionTwoContextsLocalModel TemplateConversionRank PartialFixpointGraph.
From Partial Require Import Partial PFix.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Cofixpoints.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Let body := TemplateSplit.step declarations (template_constraint_universes Σ).
Local Abbreviation csize c := (certified_derivation_size _ c).

Theorem template_split_cofix_agreement (parent : origin_view_problem (Σ := Σ)) ds es idx idx'
 (shape : parent.(origin_request).(problem_left) = tCoFix ds idx)
 (right_shape : parent.(origin_request).(problem_right) = tCoFix es idx')
 (positive : ∥ declarative_positive_type Σ parent.(origin_request).(problem_context)
   parent.(origin_request).(problem_type) ∥)
 (own_positive : ∥ declarative_positive_type Σ parent.(request_origin).(origin_context)
   parent.(request_origin).(origin_type) ∥)
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (shortcut : template_partial_shortcut (trans parent.(origin_request).(problem_left))
   (trans parent.(origin_request).(problem_right)) = false)
 evidence (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence)
 (earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
   forall T, typing Σ Γ t T ->
   graph body (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end))))
 (earlier_types : forall child residual,
   template_partial_represents (partial_comparison (simulation_types child)) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_type_agreement wfΣ hInj hNorm hComparison declarations child)
 (earlier_values : forall child residual, child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child) :
 template_split_value_agreement declarations parent.
Proof.
 pose proof parent.(origin_request).(problem_left_typed) as [left]. rw shape in left.
 pose proof parent.(origin_request).(problem_right_typed) as [common]. rw right_shape in common.
 pose proof parent.(request_origin).(origin_right_typed) as [own]. rw right_shape in own.
 pose proof (contexts := parent.(request_origin).(origin_contexts)).
 destruct (positive_type_head (sq wfΣ) positive) as [headL [nonfunctionL nonrecordL]].
 destruct (positive_type_head (sq wfΣ) own_positive) as [headR [nonfunctionR nonrecordR]].
 assert (own_nonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
 { rw (origin_relevance (sq wfΣ) (sq hInj) (sq hNorm) parent.(request_origin)). exact nonproof. }
 destruct represented as [[certL [certR [forest [representedL representedR]]]] syntax].
 assert (left_bound : comparison_certificate_size certL <= comparison_forest_size evidence.1).
 { rw forest. change (comparison_certificate_size certL <=
     comparison_certificate_size certL + (comparison_certificate_size certR + 0)). lia. }
 assert (right_bound : comparison_certificate_size certR <= comparison_forest_size evidence.1).
 { rw forest. change (comparison_certificate_size certR <=
     comparison_certificate_size certL + (comparison_certificate_size certR + 0)). lia. }
 pose proof (type_left := template_split_retained_stopped_type wfΣ hInj hNorm declarations
   parent.(origin_request) certL evidence value nonproof representedL left_bound headL earlier_heads).
 pose proof (type_right := template_split_retained_stopped_type wfΣ hInj hNorm declarations
   (origin_problem parent.(request_origin)) certR evidence value own_nonproof representedR right_bound headR earlier_heads).
 assert (block : exists answer,
   graph body (split_neutral (trans_local parent.(origin_request).(problem_context))
     (trans_local parent.(request_origin).(origin_context)) (trans (tCoFix ds idx)) (trans (tCoFix es idx')))
     (Some answer) /\
   (answer = true <-> ∥ cumulSpec0 typing Σ parent.(origin_request).(problem_context) Conv
     (tCoFix ds idx) (tCoFix es idx') parent.(origin_request).(problem_type) ∥)).
 { rw shape right_shape in shortcut.
   assert (agrees : ∥ cumulSpec0 typing Σ parent.(origin_request).(problem_context) Conv
     (tCoFix ds idx) (tCoFix es idx') parent.(origin_request).(problem_type) ∥ ->
     ∥ declarative_neutral_agree Σ parent.(origin_request).(problem_context) (tCoFix ds idx) (tCoFix es idx') ∥).
   { intros [converted]. destruct positive as [positive]. apply sq.
     exact (comparison_neutral_injectivity hComparison _ _ _ _ positive
       (doh_cofix Σ _ ds idx []) (doh_cofix Σ _ es idx' []) converted). }
   destruct (Nat.eqb idx idx') eqn:indices.
   - apply Nat.eqb_eq in indices. subst idx'.
     destruct (cofix_block_data (sq wfΣ) (sq left)) as [[typesL bodiesL]].
     destruct (cofix_block_data (sq wfΣ) (sq own)) as [[typesR bodiesR]].
     destruct (cofix_block_data (sq wfΣ) (sq common)) as [[commonTypes commonBodies]].
     destruct (cofix_block_context_wf (sq wfΣ) (sq left)) as [localL].
     destruct (cofix_block_context_wf (sq wfΣ) (sq common)) as [localR].
     assert (traceL : ∥ C.whred Σ parent.(origin_request).(problem_context)
       parent.(origin_request).(problem_left) (tCoFix ds idx) ∥).
     { rw shape. apply sq. constructor. }
     assert (traceR : ∥ C.whred Σ parent.(request_origin).(origin_context)
       parent.(origin_request).(problem_right) (tCoFix es idx) ∥).
     { rw right_shape. apply sq. constructor. }
     destruct (proj1 (retained_cofix_walks (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) parent.(origin_request) (tCoFix ds idx)
       ds idx [] eq_refl value nonproof traceL headL nonfunctionL nonrecordL certL representedL))
       as [nfL [blockL smallerL]].
     destruct (proj1 (retained_cofix_walks (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) (origin_problem parent.(request_origin)) (tCoFix es idx)
       es idx [] eq_refl value own_nonproof traceR headR nonfunctionR nonrecordR certR representedR))
       as [nfR [blockR smallerR]].
     assert (bounded : csize blockL + csize blockR <= comparison_forest_size evidence.1).
     { rw forest. change (csize blockL + csize blockR <=
         comparison_certificate_size certL + (comparison_certificate_size certR + 0)).
       change (csize blockL < comparison_certificate_size certL) in smallerL.
       change (csize blockR < comparison_certificate_size certR) in smallerR. lia. }
     destruct (template_split_recursive_block_agreement wfΣ hInj hNorm hComparison declarations
       _ _ ds es nfL nfR blockL blockR typesL typesR commonTypes commonBodies localL localR contexts
       evidence bounded earlier_types earlier_values) as [answer [computed correct]].
     exists answer. split.
     + apply (orec_returns_graph _ (split_neutral _ _ _ _)).
       change (orec_returns body (TemplateSplit.neutral_step declarations (template_constraint_universes Σ)
         (trans_local parent.(origin_request).(problem_context))
         (trans_local parent.(request_origin).(origin_context)) (trans (tCoFix ds idx)) (trans (tCoFix es idx))) (Some answer)).
       unfold TemplateSplit.neutral_step. rw shortcut. cbn [trans]. rw Nat.eqb_refl. exact computed.
     + split.
       * intro accepted. exact (cofix_conversion (sq wfΣ) eq_refl (sq left) (sq common) (proj1 correct accepted)).
       * intro converted. destruct (agrees converted) as [agreement]. depelim agreement.
         exact (proj2 correct (sq c)).
   - exists false. split.
     + apply (orec_returns_graph _ (split_neutral _ _ _ _)).
       change (orec_returns body (TemplateSplit.neutral_step declarations (template_constraint_universes Σ)
         (trans_local parent.(origin_request).(problem_context))
         (trans_local parent.(request_origin).(origin_context)) (trans (tCoFix ds idx)) (trans (tCoFix es idx'))) (Some false)).
       unfold TemplateSplit.neutral_step. rw shortcut. cbn [trans]. rw indices. constructor.
     + split; [discriminate|]. intro converted. destruct (agrees converted) as [agreement].
       depelim agreement. rw Nat.eqb_refl in indices. discriminate. }
 destruct block as [answer [computed correct]].
 exists answer. split.
 - rw shape right_shape.
   destruct positive as [positive], own_positive as [own_positive].
   destruct (template_split_positive_type_shape wfΣ translated _ _ positive) as [nonprod nonrecord].
   destruct (template_split_positive_type_shape wfΣ translated _ _ own_positive) as [own_nonprod own_nonrecord].
   eapply template_split_neutral_value_step.
   + now rw nonproof.
   + exact nonprod.
   + exact own_nonprod.
   + exact nonrecord.
   + exact own_nonrecord.
   + exact I.
   + exact I.
   + exact type_left.
   + exact type_right.
   + exact (template_partial_simulate_cofix declarations (template_constraint_universes Σ)
       (model := template_split_local_model declarations (template_constraint_universes Σ)) _ ds idx []).
   + exact (template_partial_simulate_cofix declarations (template_constraint_universes Σ)
       (model := template_split_local_model declarations (template_constraint_universes Σ)) _ es idx' []).
   + exact computed.
 - rw shape right_shape. exact correct.
Qed.
End Cofixpoints.

Record template_split_cofix_frame {cf : checker_flags} {Σ : global_env_ext}
 (parent : origin_view_problem (Σ := Σ)) : Type := {
 split_cofix_left_block : mfixpoint;
 split_cofix_right_block : mfixpoint;
 split_cofix_left_index : nat;
 split_cofix_right_index : nat;
 split_cofix_left_shape : parent.(origin_request).(problem_left) =
   tCoFix split_cofix_left_block split_cofix_left_index;
 split_cofix_right_shape : parent.(origin_request).(problem_right) =
   tCoFix split_cofix_right_block split_cofix_right_index;
 split_cofix_positive : ∥ declarative_positive_type Σ parent.(origin_request).(problem_context)
   parent.(origin_request).(problem_type) ∥;
 split_cofix_own_positive : ∥ declarative_positive_type Σ parent.(request_origin).(origin_context)
   parent.(request_origin).(origin_type) ∥
}.

Definition template_split_cofix_view {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (parent : origin_view_problem (Σ := Σ)) : option (template_split_cofix_frame parent).
Proof.
 pose (guards := complete_view_attempt (isconv_view_well_founded (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison))).
 refine (match parent.(origin_request).(problem_left) as t return
   parent.(origin_request).(problem_left) = t -> _ with
 | tCoFix ds idx => fun shape => _ | _ => fun _ => None end eq_refl).
 refine (match parent.(origin_request).(problem_right) as t return
   parent.(origin_request).(problem_right) = t -> _ with
 | tCoFix es idx' => fun right_shape => _ | _ => fun _ => None end eq_refl).
 destruct (decide_positive_type_typed_using (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) guards
   parent.(origin_request).(problem_type_sorted)) as [positive|]; [|exact None].
 destruct (decide_positive_type_typed_using (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) guards
   parent.(request_origin).(origin_type_sorted)) as [own_positive|]; [|exact None].
 exact (Some {| split_cofix_left_shape := shape; split_cofix_right_shape := right_shape;
   split_cofix_positive := positive; split_cofix_own_positive := own_positive |}).
Defined.

Theorem template_split_cofix_frame_agreement {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (parent : origin_view_problem (Σ := Σ))
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (shortcut : template_partial_shortcut (trans parent.(origin_request).(problem_left))
   (trans parent.(origin_request).(problem_right)) = false)
 (frame : template_split_cofix_frame parent)
 evidence (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence)
 (earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
   forall T, typing Σ Γ t T ->
   graph (TemplateSplit.step declarations (template_constraint_universes Σ))
     (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end))))
 (earlier_types : forall child residual,
   template_partial_represents (partial_comparison (simulation_types child)) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_type_agreement wfΣ hInj hNorm hComparison declarations child)
 (earlier_values : forall child residual, child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child) :
 template_split_value_agreement declarations parent.
Proof. destruct frame. eapply template_split_cofix_agreement; eassumption. Qed.
