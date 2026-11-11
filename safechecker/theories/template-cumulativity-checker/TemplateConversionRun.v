(* Distributed under the terms of the MIT license. *)
(** Public split comparison dispatch. Assigned types and the right-hand context
    retain their source-origin role; comparison retypes both operands in the
    common left context. Local metadata operations and neutral-only comparison
    retain their reference interfaces. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree PCUICAst PCUICTyping
 PCUICCumulativitySpec PCUICConversionChain PCUICGlobalEnv.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction.
From MetaRocq.Template Require Import Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateConversionBackend TemplateConversionOrigins
 PCUICSafeConversionView.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedSource
 UntypedRecursiveCompleteness.
From Partial Require Import Util Partial PFix.
Local Open Scope type_scope.

Definition template_recursive_split_run declarations universes
 `{backend : template_split_backend declarations universes}
 (q : template_split_request) : partial (template_split_response q) :=
 match q as request return partial (template_split_response request) with
 | split_compare Γ A s Δ B r t u =>
     @untyped_conversion declarations universes backend Γ t u
 | split_local (request_compare Γ A s t u) =>
     @untyped_conversion declarations universes backend Γ t u
 | request => @template_backend_run declarations universes backend request
 end.

Definition isconv_template_split declarations universes
 `{backend : template_split_backend declarations universes} Γ A s t u :=
 @template_recursive_split_run declarations universes backend
   (split_compare Γ A s Γ A s t u).

Import PCUICAst PCUICEnvironment TemplateConversionTypeOrigins.
Section SourceContracts.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : PCUICEnvironment.global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 `{backend : template_split_backend declarations (template_universes Σ)}
 (source : untyped_source_contract Σ declarations backend).

(** Source-origin callers transport their right source term into [Γ] before
    applying this contract. Runtime right-context/type fields need not coincide
    syntactically with the left ones. *)
Theorem template_recursive_split_value_total Γ t u A s
 (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (sorted : typing Σ Γ A (tSort s))
 (runtime_left_type : Ast.term) (runtime_left_sort : sort)
 (runtime_right_context : Ast.Env.context) (runtime_right_type : Ast.term)
 (runtime_right_sort : sort) :
 exists answer,
 @template_recursive_split_run declarations (template_universes Σ) backend
   (split_compare (trans_local Γ) runtime_left_type runtime_left_sort
     runtime_right_context runtime_right_type runtime_right_sort (trans t) (trans u))
     ↦ Some answer /\
 (answer = true <-> ∥ convSpec0 typing Σ Γ t u A ∥).
Proof.
 exact (UntypedRecursiveCompleteness.untyped_complete
   wfΣ hInj hHeads hNorm hComparison source Γ t u A s left right sorted).
Qed.

Theorem template_recursive_split_types_total Γ X Y a b
 (left : typing Σ Γ X (tSort a)) (right : typing Σ Γ Y (tSort b))
 (runtime_left_type : Ast.term) (runtime_left_sort : sort)
 (runtime_right_context : Ast.Env.context) (runtime_right_type : Ast.term)
 (runtime_right_sort : sort) :
 exists answer,
 @template_recursive_split_run declarations (template_universes Σ) backend
   (split_compare (trans_local Γ) runtime_left_type runtime_left_sort
     runtime_right_context runtime_right_type runtime_right_sort (trans X) (trans Y))
     ↦ Some answer /\
 (answer = true <-> ∥ Chain Σ Γ X Y ∥).
Proof.
 exact (UntypedRecursiveCompleteness.untyped_types_complete
   wfΣ hInj hHeads hNorm hComparison source Γ X Y a b left right).
Qed.
(** The retained origin already provides the right operand's typing in the
    common context, in addition to its separate runtime provenance. *)
Theorem template_recursive_split_origin_total (p : origin_view_problem (Σ := Σ)) :
 exists answer,
 @template_recursive_split_run declarations (template_universes Σ) backend
   (split_compare (trans_local p.(origin_request).(problem_context))
     (trans p.(origin_request).(problem_type)) p.(origin_request).(problem_sort)
     (trans_local p.(request_origin).(origin_context))
     (trans p.(request_origin).(origin_type)) p.(request_origin).(origin_sort)
     (trans p.(origin_request).(problem_left)) (trans p.(origin_request).(problem_right)))
     ↦ Some answer /\
 (answer = true <-> ∥ convSpec0 typing Σ p.(origin_request).(problem_context)
   p.(origin_request).(problem_left) p.(origin_request).(problem_right)
   p.(origin_request).(problem_type) ∥).
Proof.
 destruct p.(origin_request).(problem_left_typed) as [left].
 destruct p.(origin_request).(problem_right_typed) as [right].
 destruct p.(origin_request).(problem_type_sorted) as [sorted].
 exact (template_recursive_split_value_total _ _ _ _ _ left right sorted _ _ _ _ _).
Qed.
(** The raw type-origin protocol compares codes up to [Chain]; its separate
    decision adapter retains the sort-agreement check for left-sort conversion. *)
Theorem template_recursive_split_type_origin_total (p : template_type_origin (Σ := Σ)) :
 exists answer,
 @template_recursive_split_run declarations (template_universes Σ) backend
   (split_compare (trans_local p.(types_left).(problem_context))
     (Ast.tSort Sort.type0) (Sort.super Sort.type0)
     (trans_local p.(types_right).(problem_context))
     (Ast.tSort Sort.type0) (Sort.super Sort.type0)
     (trans p.(types_left).(problem_left)) (trans p.(types_right).(problem_left)))
     ↦ Some answer /\
 (answer = true <-> ∥ Chain Σ p.(types_left).(problem_context)
      p.(types_left).(problem_left) p.(types_right).(problem_left) ∥).
Proof.
 destruct (template_type_origin_left p) as [left].
 destruct (template_type_origin_right_common wfΣ p) as [right].
 exact (template_recursive_split_types_total _ _ _ _ _ left right _ _ _ _ _).
Qed.

End SourceContracts.
