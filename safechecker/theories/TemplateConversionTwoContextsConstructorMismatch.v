(* Distributed under the terms of the MIT license. *)
(** A constructor and an opaque value reject before reading arguments. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction PCUICNormalComplete.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionRank TemplateConversionTypeOrigins TemplateConversionPartialOrder TemplateConversionSpine TemplateSyntaxEquality
 TemplateConversionNeutralProgress PCUICCertifiedComparisonOrder PCUICSafeConversionView PCUICSafeConversionComplete
 TemplateConversionTwoContexts TemplateConversionTwoContextsGraph TemplateConversionTwoContextsNeutral
 TemplateConversionTwoContextsApplications TemplateConversionTwoContextsAppliedMismatch
 TemplateConversionTwoContextsMixedTypes TemplateConversionTwoContextsSpineAgreement
 TemplateConversionTwoContextsFunctions TemplateConversionTwoContextsArgumentAgreement
 TemplateConversionTwoContextsNeutralValues TemplateConversionTwoContextsOpaqueValues PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section RawMismatch.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Let body := TemplateSplit.step declarations universes.

Lemma template_split_constructor_opaque_spine_graph Γ Δ reverse i k inst args h bs
 (opaque : template_split_opaque_spine_head h = true)
 (shortcut : template_partial_shortcut
   (if reverse then trans (mkApps h bs) else trans (tConstruct i k inst args))
   (if reverse then trans (tConstruct i k inst args) else trans (mkApps h bs)) = false) :
 graph body (split_neutral Γ Δ
   (if reverse then trans (mkApps h bs) else trans (tConstruct i k inst args))
   (if reverse then trans (tConstruct i k inst args) else trans (mkApps h bs))) (Some false).
Proof.
 destruct reverse; rw trans_mkApps in shortcut |- *;
 destruct h; try discriminate opaque; destruct args as [|a args]; destruct bs as [|b bs];
 cbn [trans map Ast.mkApps] in shortcut |- *.
 all: try solve [lazymatch goal with |- graph _ (split_neutral ?G ?D ?x ?y) _ =>
   apply (orec_returns_graph body (split_neutral G D x y));
   change (orec_returns body (TemplateSplit.neutral_step declarations universes G D x y) (Some false));
   unfold TemplateSplit.neutral_step; rw shortcut; constructor end].
 all: eapply template_split_application_heads_false; [exact shortcut|].
 all: apply (orec_returns_graph body (split_neutral _ _ _ _));
   cbn [TemplateSplit.step TemplateSplit.neutral_step template_partial_shortcut eqb_template_term template_surface_step]; constructor.
Qed.

Theorem template_split_constructor_opaque_graph {cf : checker_flags} {Σ : global_env_ext}
 Γ Δ reverse Ξ i k inst args t (opaque : ∥ declarative_opaque_head Σ Ξ t ∥)
 (shortcut : template_partial_shortcut
   (if reverse then trans t else trans (tConstruct i k inst args))
   (if reverse then trans (tConstruct i k inst args) else trans t) = false) :
 graph body (split_neutral Γ Δ
   (if reverse then trans t else trans (tConstruct i k inst args))
   (if reverse then trans (tConstruct i k inst args) else trans t)) (Some false).
Proof.
 destruct opaque as [opaque]. destruct opaque as [t neutral|ds idx bs].
 - pose proof (template_certified_source_neutral_head _ _ neutral) as source.
   unfold template_source_neutral_type_head, head in source.
   destruct (decompose_app t) as [h bs] eqn:spine. cbn [fst] in source.
   rw (decompose_app_inv spine) in shortcut |- *.
   apply template_split_constructor_opaque_spine_graph; [destruct h; reflexivity || contradiction source|exact shortcut].
 - apply template_split_constructor_opaque_spine_graph; [reflexivity|exact shortcut].
Qed.
End RawMismatch.

Lemma template_split_opaque_source_tag {cf : checker_flags} {Σ : global_env_ext} Γ t
 (opaque : ∥ declarative_opaque_head Σ Γ t ∥) : source_head_tag t = 5 \/ source_head_tag t = 6.
Proof.
 destruct opaque as [opaque]. destruct opaque as [t neutral|ds idx args].
 - right. exact (neutral_source_head_tag _ _ neutral).
 - left. apply cofix_source_head_tag.
Qed.

Section Rejection.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Let universes := template_constraint_universes Σ.
Let body := TemplateSplit.step declarations universes.

Lemma template_split_exposed_positive_rejection (parent : origin_view_problem (Σ := Σ)) evidence
 (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence)
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (positive : ∥ declarative_positive_type Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ∥)
 (own_positive : ∥ declarative_positive_type Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ∥)
 (headL : ∥ C.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) ∥)
 (headR : ∥ C.whnf Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) ∥)
 (shapeL : match trans parent.(origin_request).(problem_left) with Ast.tSort _ | Ast.tProd _ _ _ => False | _ => True end)
 (shapeR : match trans parent.(origin_request).(problem_right) with Ast.tSort _ | Ast.tProd _ _ _ => False | _ => True end)
 (computed : graph body (split_neutral (trans_local parent.(origin_request).(problem_context))
   (trans_local parent.(request_origin).(origin_context)) (trans parent.(origin_request).(problem_left))
   (trans parent.(origin_request).(problem_right))) (Some false))
 (rejected : ∥ cumulSpec0 typing Σ parent.(origin_request).(problem_context) Conv
   parent.(origin_request).(problem_left) parent.(origin_request).(problem_right) parent.(origin_request).(problem_type) ∥ -> False)
 (earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
   forall T, typing Σ Γ t T ->
   graph body (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end)))) :
 template_split_value_agreement declarations parent.
Proof.
 destruct represented as [[left [right [forest [left_rep right_rep]]]] syntax].
 assert (left_bound : comparison_certificate_size left <= comparison_forest_size evidence.1).
 { rw forest. change (comparison_certificate_size left <= comparison_certificate_size left + (comparison_certificate_size right + 0)). lia. }
 assert (right_bound : comparison_certificate_size right <= comparison_forest_size evidence.1).
 { rw forest. change (comparison_certificate_size right <= comparison_certificate_size left + (comparison_certificate_size right + 0)). lia. }
 assert (own_nonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
 { rw (origin_relevance (sq wfΣ) (sq hInj) (sq hNorm) parent.(request_origin)). exact nonproof. }
 pose proof (left_type_head := proj1 (positive_type_head (sq wfΣ) positive)).
 pose proof (right_type_head := proj1 (positive_type_head (sq wfΣ) own_positive)).
 pose proof (type_left := template_split_retained_stopped_type wfΣ hInj hNorm declarations
   parent.(origin_request) left evidence value nonproof left_rep left_bound left_type_head earlier_heads).
 pose proof (type_right := template_split_retained_stopped_type wfΣ hInj hNorm declarations
   (origin_problem parent.(request_origin)) right evidence value own_nonproof right_rep right_bound right_type_head earlier_heads).
 pose proof (term_left := template_split_retained_stopped_head wfΣ hInj hNorm declarations
   parent.(origin_request) left evidence value nonproof left_rep left_bound headL earlier_heads).
 pose proof (term_right := template_split_retained_stopped_head wfΣ hInj hNorm declarations
   (origin_problem parent.(request_origin)) right evidence value own_nonproof right_rep right_bound headR earlier_heads).
 exists false. split.
 - destruct positive as [positive], own_positive as [own_positive].
   destruct (template_split_positive_type_shape wfΣ translated _ _ positive) as [nonproduct nonrecord].
   destruct (template_split_positive_type_shape wfΣ translated _ _ own_positive) as [own_nonproduct own_nonrecord].
   eapply template_split_neutral_value_step; try eassumption. now rw nonproof.
 - split; [discriminate|]. intro converted. contradiction (rejected converted).
Qed.
End Rejection.

Inductive template_split_constructor_mismatch_frame {cf : checker_flags} {Σ : global_env_ext}
 (parent : origin_view_problem (Σ := Σ)) : Type :=
| split_constructor_left_mismatch i k inst args :
    parent.(origin_request).(problem_left) = tConstruct i k inst args ->
    ∥ declarative_positive_type Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ∥ ->
    ∥ declarative_positive_type Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ∥ ->
    ∥ declarative_opaque_head Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) ∥ ->
    template_split_constructor_mismatch_frame parent
| split_constructor_right_mismatch i k inst args :
    parent.(origin_request).(problem_right) = tConstruct i k inst args ->
    ∥ declarative_positive_type Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ∥ ->
    ∥ declarative_positive_type Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ∥ ->
    ∥ declarative_opaque_head Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) ∥ ->
    template_split_constructor_mismatch_frame parent.

Definition template_split_constructor_mismatch_view {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (parent : origin_view_problem (Σ := Σ)) : option (template_split_constructor_mismatch_frame parent).
Proof.
 pose (guards := complete_view_attempt (isconv_view_well_founded (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison))).
 destruct (decide_positive_type_typed_using (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) guards
   parent.(origin_request).(problem_type_sorted)) as [positive|]; [|exact None].
 destruct (decide_positive_type_typed_using (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) guards
   parent.(request_origin).(origin_type_sorted)) as [own_positive|]; [|exact None].
 assert (right_view : option (template_split_constructor_mismatch_frame parent)).
 { refine (match parent.(origin_request).(problem_right) as t return parent.(origin_request).(problem_right) = t -> _ with
   | tConstruct i k inst args => fun shape => _ | _ => fun _ => None end eq_refl).
   destruct (guarded_opaque_head_using (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) guards
     _ parent.(origin_request).(problem_left_typed)) as [opaque|]; [|exact None].
   exact (Some (split_constructor_right_mismatch parent i k inst args shape positive own_positive opaque)). }
 refine (match parent.(origin_request).(problem_left) as t return parent.(origin_request).(problem_left) = t -> _ with
 | tConstruct i k inst args => fun shape => _ | _ => fun _ => right_view end eq_refl).
 destruct (guarded_opaque_head_using (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) guards
   _ parent.(request_origin).(origin_right_typed)) as [opaque|]; [|exact None].
 exact (Some (split_constructor_left_mismatch parent i k inst args shape positive own_positive opaque)).
Defined.

Theorem template_split_constructor_mismatch_frame_agreement {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (parent : origin_view_problem (Σ := Σ)) evidence
 (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence)
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (shortcut : template_partial_shortcut (trans parent.(origin_request).(problem_left))
   (trans parent.(origin_request).(problem_right)) = false)
 (frame : template_split_constructor_mismatch_frame parent)
 (earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
   forall T, typing Σ Γ t T ->
   graph (TemplateSplit.step declarations (template_constraint_universes Σ))
     (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end)))) :
 template_split_value_agreement declarations parent.
Proof.
 destruct frame as [i k inst args shape positive own_positive opaque|i k inst args shape positive own_positive opaque].
 - destruct (template_split_opaque_shape _ _ opaque) as [headR shapeR].
   assert (headL : ∥ C.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) ∥).
   { rw shape. apply sq. apply C.dn_whnf_construct. }
   assert (shapeL : match trans parent.(origin_request).(problem_left) with Ast.tSort _ | Ast.tProd _ _ _ => False | _ => True end).
   { rw shape. cbn [trans]. destruct args; exact I. }
   assert (computed : graph (TemplateSplit.step declarations (template_constraint_universes Σ))
     (split_neutral (trans_local parent.(origin_request).(problem_context)) (trans_local parent.(request_origin).(origin_context))
       (trans parent.(origin_request).(problem_left)) (trans parent.(origin_request).(problem_right))) (Some false)).
   { rw shape in shortcut |- *. exact (template_split_constructor_opaque_graph declarations (template_constraint_universes Σ)
       _ _ false parent.(request_origin).(origin_context) i k inst args _ opaque shortcut). }
   eapply (template_split_exposed_positive_rejection wfΣ hInj hNorm translated parent evidence represented value nonproof
     positive own_positive headL headR shapeL shapeR computed); [|exact earlier_heads].
   intro converted.
   pose proof (commonR := origin_whnf_common (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) parent nonproof own_positive headR).
   pose proof (tags := positive_head_tags_agree (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
     _ _ _ _ _ parent.(origin_request).(problem_left_typed) parent.(origin_request).(problem_right_typed)
     parent.(origin_request).(problem_type_sorted) nonproof positive headL commonR converted).
   rw shape in tags. change (4 = source_head_tag parent.(origin_request).(problem_right)) in tags.
   destruct (template_split_opaque_source_tag _ _ opaque) as [other|other]; rw other in tags; discriminate.
 - destruct (template_split_opaque_shape _ _ opaque) as [headL shapeL].
   assert (headR : ∥ C.whnf Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) ∥).
   { rw shape. apply sq. apply C.dn_whnf_construct. }
   assert (shapeR : match trans parent.(origin_request).(problem_right) with Ast.tSort _ | Ast.tProd _ _ _ => False | _ => True end).
   { rw shape. cbn [trans]. destruct args; exact I. }
   assert (computed : graph (TemplateSplit.step declarations (template_constraint_universes Σ))
     (split_neutral (trans_local parent.(origin_request).(problem_context)) (trans_local parent.(request_origin).(origin_context))
       (trans parent.(origin_request).(problem_left)) (trans parent.(origin_request).(problem_right))) (Some false)).
   { rw shape in shortcut |- *. exact (template_split_constructor_opaque_graph declarations (template_constraint_universes Σ)
       _ _ true parent.(origin_request).(problem_context) i k inst args _ opaque shortcut). }
   eapply (template_split_exposed_positive_rejection wfΣ hInj hNorm translated parent evidence represented value nonproof
     positive own_positive headL headR shapeL shapeR computed); [|exact earlier_heads].
   intro converted.
   pose proof (commonR := origin_whnf_common (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) parent nonproof own_positive headR).
   pose proof (tags := positive_head_tags_agree (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
     _ _ _ _ _ parent.(origin_request).(problem_left_typed) parent.(origin_request).(problem_right_typed)
     parent.(origin_request).(problem_type_sorted) nonproof positive headL commonR converted).
   rw shape in tags. change (source_head_tag parent.(origin_request).(problem_left) = 4) in tags.
   destruct (template_split_opaque_source_tag _ _ opaque) as [other|other]; rw other in tags; discriminate.
Qed.
