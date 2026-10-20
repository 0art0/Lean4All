(* Distributed under the terms of the MIT license. *)
(** Mixed type-head rejection also applies to values assigned sort types. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICWfUniverses.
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
 TemplateConversionTranslation TemplateConversionSpine TemplateSyntaxEquality
 TemplateConversionTwoContextsProgress TemplateConversionTwoContextsMixedTypes
 TemplateConversionTwoContextsTypeValues PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Record template_split_mixed_type_value_frame {cf : checker_flags} {Σ : global_env_ext}
 (p : origin_view_problem (Σ := Σ)) : Type := {
 split_mixed_value_sort : sort;
 split_mixed_value_own_sort : sort;
 split_mixed_value_kind : p.(origin_request).(problem_kind) = CompareValue;
 split_mixed_value_type : p.(origin_request).(problem_type) = tSort split_mixed_value_sort;
 split_mixed_value_own_type : p.(request_origin).(origin_type) = tSort split_mixed_value_own_sort;
 split_mixed_value_heads : template_split_mixed_type_frame
   (template_split_value_type_origin p split_mixed_value_sort split_mixed_value_own_sort
     split_mixed_value_kind split_mixed_value_type split_mixed_value_own_type)
}.

Definition template_split_mixed_type_value_view {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ) (p : origin_view_problem (Σ := Σ)) :
 option (template_split_mixed_type_value_frame p).
Proof.
 refine (match p.(origin_request).(problem_kind) as kind return
   p.(origin_request).(problem_kind) = kind -> _ with
 | CompareValue => fun value => _ | _ => fun _ => None end eq_refl).
 refine (match p.(origin_request).(problem_type) as A return
   p.(origin_request).(problem_type) = A -> _ with
 | tSort universe_left => fun shape => _ | _ => fun _ => None end eq_refl).
 refine (match p.(request_origin).(origin_type) as B return
   p.(request_origin).(origin_type) = B -> _ with
 | tSort universe_right => fun own_shape => _ | _ => fun _ => None end eq_refl).
 destruct (template_split_mixed_type_view wfΣ hInj hNorm hComparison
   (template_split_value_type_origin p universe_left universe_right value shape own_shape)) as [frame|]; [|exact None].
 exact (Some {| split_mixed_value_heads := frame |}).
Defined.

Theorem template_split_mixed_type_value_agreement {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ) declarations
 (p : origin_view_problem (Σ := Σ)) (frame : template_split_mixed_type_value_frame p) evidence
 (represented : template_partial_represents (partial_comparison (simulation_value p)) evidence)
 (earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
   forall T, typing Σ Γ t T ->
   graph (TemplateSplit.step declarations (template_constraint_universes Σ))
     (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end)))) :
 template_split_value_agreement declarations p.
Proof.
 destruct frame as [S R value shape own_shape heads].
 pose (types := template_split_value_type_origin p S R value shape own_shape).
 apply (template_split_sorted_value_from_types wfΣ hInj hNorm hComparison p S R value shape own_shape).
 exact (template_split_mixed_types_agreement wfΣ hInj hNorm hComparison declarations
   types heads evidence represented earlier_heads).
Qed.
