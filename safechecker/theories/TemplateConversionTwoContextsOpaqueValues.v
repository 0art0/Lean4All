(* Distributed under the terms of the MIT license. *)
(** Opaque values include cofixpoints. Head mismatch proofs lift to value
    comparisons using only the retained weak-head queries. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICWfUniverses.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction PCUICNormalComplete.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTypeOrigins TemplateConversionPartialOrder TemplateConversionRank
 TemplateConversionNeutralProgress TemplateConversionEnvironment TemplateConversionRecordTelescope
 PCUICCertifiedComparisonOrder PCUICSafeConversionView PCUICSafeConversionComplete
 TemplateConversionTwoContexts TemplateConversionTwoContextsGraph TemplateConversionTwoContextsNeutral
 TemplateConversionTwoContextsFunctions TemplateConversionTwoContextsProgress TemplateConversionTwoContextsArgumentAgreement
 TemplateConversionTwoContextsNeutralAgreement TemplateConversionTwoContextsNeutralValues
 TemplateConversionTwoContextsAppliedMismatch TemplateConversionTwoContextsNeutralMismatch
 TemplateConversionTranslation PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Lemma template_split_opaque_shape {cf : checker_flags} {Σ : global_env_ext} Γ t
 (opaque : ∥ declarative_opaque_head Σ Γ t ∥) :
 ∥ C.whnf Σ Γ t ∥ /\
 (match trans t with Ast.tSort _ | Ast.tProd _ _ _ => False | _ => True end).
Proof.
 destruct opaque as [opaque]. destruct opaque as [t neutral|ds idx args].
 - split; [exact (sq (C.dn_whnf_ne Σ Γ t neutral))|].
   exact (template_neutral_type_head_not_former _ (template_certified_neutral_type_head_only _ _ neutral)).
 - split; [apply sq; apply C.dn_whnf_cofix_app|].
   rw trans_mkApps. cbn [trans]. destruct args; exact I.
Qed.

Section OpaqueValues.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Let body := TemplateSplit.step declarations (template_constraint_universes Σ).

Theorem template_split_positive_opaque_value_agreement (parent : origin_view_problem (Σ := Σ)) evidence
 (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence)
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (positive : ∥ declarative_positive_type Σ parent.(origin_request).(problem_context)
   parent.(origin_request).(problem_type) ∥)
 (own_positive : ∥ declarative_positive_type Σ parent.(request_origin).(origin_context)
   parent.(request_origin).(origin_type) ∥)
 (opaque : ∥ declarative_opaque_head Σ parent.(origin_request).(problem_context)
   parent.(origin_request).(problem_left) ∥)
 (own_opaque : ∥ declarative_opaque_head Σ parent.(request_origin).(origin_context)
   parent.(origin_request).(problem_right) ∥)
 (neutral : template_split_neutral_agreement (Σ := Σ) declarations
   parent.(origin_request).(problem_context) parent.(request_origin).(origin_context)
   parent.(origin_request).(problem_left) parent.(origin_request).(problem_right))
 (earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
   forall T, typing Σ Γ t T ->
   graph body (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end)))) :
 template_split_value_agreement declarations parent.
Proof.
 destruct (neutral parent.(request_origin).(origin_contexts)) as [answer [computed [accepts rejects]]].
 destruct represented as [[left [right [forest [left_rep right_rep]]]] syntax].
 assert (left_bound : comparison_certificate_size left <= comparison_forest_size evidence.1).
 { rw forest. change (comparison_certificate_size left <=
     comparison_certificate_size left + (comparison_certificate_size right + 0)). lia. }
 assert (right_bound : comparison_certificate_size right <= comparison_forest_size evidence.1).
 { rw forest. change (comparison_certificate_size right <=
     comparison_certificate_size left + (comparison_certificate_size right + 0)). lia. }
 assert (own_nonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
 { rw (origin_relevance (sq wfΣ) (sq hInj) (sq hNorm) parent.(request_origin)). exact nonproof. }
 pose proof (left_type_head := proj1 (positive_type_head (sq wfΣ) positive)).
 pose proof (right_type_head := proj1 (positive_type_head (sq wfΣ) own_positive)).
 destruct (template_split_opaque_shape _ _ opaque) as [left_normal left_shape].
 destruct (template_split_opaque_shape _ _ own_opaque) as [right_normal right_shape].
 pose proof (type_left := template_split_retained_stopped_type wfΣ hInj hNorm declarations
   parent.(origin_request) left evidence value nonproof left_rep left_bound left_type_head earlier_heads).
 pose proof (type_right := template_split_retained_stopped_type wfΣ hInj hNorm declarations
   (origin_problem parent.(request_origin)) right evidence value own_nonproof right_rep right_bound right_type_head earlier_heads).
 pose proof (term_left := template_split_retained_stopped_head wfΣ hInj hNorm declarations
   parent.(origin_request) left evidence value nonproof left_rep left_bound left_normal earlier_heads).
 pose proof (term_right := template_split_retained_stopped_head wfΣ hInj hNorm declarations
   (origin_problem parent.(request_origin)) right evidence value own_nonproof right_rep right_bound right_normal earlier_heads).
 exists answer. split.
 - destruct positive as [positive], own_positive as [own_positive].
   destruct (template_split_positive_type_shape wfΣ translated _ _ positive) as [nonproduct nonrecord].
   destruct (template_split_positive_type_shape wfΣ translated _ _ own_positive) as [own_nonproduct own_nonrecord].
   eapply template_split_neutral_value_step; try eassumption. now rw nonproof.
 - split.
   + intro yes. destruct parent.(origin_request).(problem_left_typed) as [typed_left].
     destruct parent.(origin_request).(problem_right_typed) as [typed_right].
     exact (accepts yes _ _ typed_left typed_right).
   + intro converted. destruct answer; [reflexivity|]. exfalso. apply (rejects eq_refl).
     pose proof (common := origin_opaque_common (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
       parent nonproof own_positive own_opaque).
     destruct positive as [positive], opaque as [opaque], common as [common], converted as [converted].
     exact (sq (comparison_neutral_injectivity hComparison _ _ _ _ positive opaque common converted)).
Qed.
End OpaqueValues.

Record template_split_opaque_mismatch_frame {cf : checker_flags} {Σ : global_env_ext}
 (parent : origin_view_problem (Σ := Σ)) : Type := {
 split_opaque_positive : ∥ declarative_positive_type Σ parent.(origin_request).(problem_context)
   parent.(origin_request).(problem_type) ∥;
 split_opaque_own_positive : ∥ declarative_positive_type Σ parent.(request_origin).(origin_context)
   parent.(request_origin).(origin_type) ∥;
 split_opaque_head : ∥ declarative_opaque_head Σ parent.(origin_request).(problem_context)
   parent.(origin_request).(problem_left) ∥;
 split_opaque_own_head : ∥ declarative_opaque_head Σ parent.(request_origin).(origin_context)
   parent.(origin_request).(problem_right) ∥;
 split_opaque_mismatch :
   template_split_neutral_metadata_mismatch parent.(origin_request).(problem_left) parent.(origin_request).(problem_right) ||
   template_split_applied_head_mismatch parent.(origin_request).(problem_left) parent.(origin_request).(problem_right) = true
}.

Definition template_split_opaque_mismatch_view {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (parent : origin_view_problem (Σ := Σ)) : option (template_split_opaque_mismatch_frame parent).
Proof.
 destruct (template_split_neutral_metadata_mismatch parent.(origin_request).(problem_left) parent.(origin_request).(problem_right) ||
   template_split_applied_head_mismatch parent.(origin_request).(problem_left) parent.(origin_request).(problem_right))
   eqn:mismatch; [|exact None].
 pose (guards := complete_view_attempt (isconv_view_well_founded (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison))).
 destruct (decide_positive_type_typed_using (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) guards
   parent.(origin_request).(problem_type_sorted)) as [positive|]; [|exact None].
 destruct (decide_positive_type_typed_using (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) guards
   parent.(request_origin).(origin_type_sorted)) as [own_positive|]; [|exact None].
 destruct (guarded_opaque_head_using (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) guards
   _ parent.(origin_request).(problem_left_typed)) as [opaque|]; [|exact None].
 destruct (guarded_opaque_head_using (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) guards
   _ parent.(request_origin).(origin_right_typed)) as [own_opaque|]; [|exact None].
 exact (Some {| split_opaque_positive := positive; split_opaque_own_positive := own_positive;
   split_opaque_head := opaque; split_opaque_own_head := own_opaque; split_opaque_mismatch := mismatch |}).
Defined.

Theorem template_split_opaque_mismatch_frame_agreement {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (parent : origin_view_problem (Σ := Σ))
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (shortcut : template_partial_shortcut (trans parent.(origin_request).(problem_left))
   (trans parent.(origin_request).(problem_right)) = false)
 (frame : template_split_opaque_mismatch_frame parent)
 evidence (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence)
 (earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
   forall T, typing Σ Γ t T ->
   graph (TemplateSplit.step declarations (template_constraint_universes Σ))
     (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end)))) :
 template_split_value_agreement declarations parent.
Proof.
 destruct frame as [positive own_positive opaque own_opaque mismatch].
 apply (template_split_positive_opaque_value_agreement wfΣ hInj hNorm hComparison translated
   parent evidence represented value nonproof positive own_positive opaque own_opaque); [|exact earlier_heads].
 apply Bool.orb_true_iff in mismatch as [metadata|applications].
 - exact (template_split_neutral_metadata_rejection declarations _ _ _ _ shortcut metadata).
 - exact (template_split_applied_head_rejection wfΣ declarations _ _ _ _ shortcut applications).
Qed.
