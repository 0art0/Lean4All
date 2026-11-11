(* Distributed under the terms of the MIT license. *)
(** Soundness of the retained type-equality guard used by singleton exposure.
    The runtime's dummy sort is a service annotation, not the source sort. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGlobalEnv
  PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICWfUniverses PCUICConversionChain.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  TemplateConversionTwoContexts TemplateConversionBackend TemplateConversionExecution
  TemplateConversionEnvironmentModel TemplateConversionOrigins TemplateConversionHeadRanks TemplateConversionPartialProofs
  TemplateConversionSplitTypes TemplateConversionSplitInferred
  TemplateConversionLazyDeltaCorrectness PCUICSafeConversionElChains.
From MetaRocq.UntypedSafeChecker Require Import UntypedSource.
From Partial Require Import Util Partial PFix.
Import ssreflect.
Import PCUICAst PCUICEnvironment PCUICTyping.
Import TemplateConversionTypeOrigins TemplateConversionTwoContextsInferredTotal.
Import TemplateConversionHeadRanks.TemplateConversionRank.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Section Guards.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : PCUICEnvironment.global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ)
 (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 {backend : template_split_backend declarations (template_universes Σ)}
 (source : untyped_source_contract Σ declarations backend).
Let body := @template_split_body declarations (template_universes Σ) backend.
Local Instance guard_reader : template_split_source_reader Σ declarations (template_universes Σ) backend
 := source_reader Σ declarations backend source.

Lemma source_chain_at_common_sort Γ X Y s
 (left : typing Σ Γ X (tSort s)) (right : typing Σ Γ Y (tSort s)) :
 ∥ Chain Σ Γ X Y ∥ -> ∥ convSpec0 typing Σ Γ X Y (tSort s) ∥.
Proof.
 intro related.
 have sorted : typing Σ Γ (tSort s) (tSort (Sort.super s)).
 { constructor; [exact (typing_wf_local left)|exact (typing_wf_sort wfΣ left)]. }
 destruct (source_types_total Σ declarations backend source Γ X Y s s left right) as [a [runA types]].
 destruct (source_common_total Σ declarations backend source Γ X Y (tSort s) (Sort.super s) left right sorted)
   as [b [runB values]].
 have equal : Some a = Some b by (eapply TemplateLazyDeltaCorrectness.hasdef_unique; eassumption).
 injection equal as <-.
 exact (proj1 values (proj2 types related)).
Qed.

Theorem source_singleton_guard Γ X Y s
 (left : typing Σ Γ X (tSort s)) (right : typing Σ Γ Y (tSort s))
 (computed : template_execution_call body
   (request_compare (trans_local Γ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
      (trans X) (trans Y)) (Some true)) :
 ∥ convSpec0 typing Σ Γ X Y (tSort s) ∥.
Proof.
 pose (parent := {| types_left := template_type_self wfΣ Γ X s (sq left);
                   types_right := template_type_self wfΣ Γ Y s (sq right);
                   types_left_sort := s; types_right_sort := s;
                   types_left_kind := eq_refl; types_right_kind := eq_refl;
                   types_left_shape := eq_refl; types_right_shape := eq_refl;
                   types_contexts := sq (PCUICSafeConversionElChains.ctx_moves_refl
                                          (typing_wf_local left)) |}).
 destruct (template_backend_types_total wfΣ hInj hHeads hNorm hComparison
   (source_environment Σ declarations backend source)
   (ltac:(intros Γ0 t0 task earlier A0 typed relevant;
          exact (source_head_task_total Σ declarations backend source Γ0 t0 task A0 typed relevant))) parent)
   as [answer [run accepted]].
 change (graph body
   (split_compare (trans_local Γ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
                  (trans_local Γ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
                  (trans X) (trans Y)) (Some true)) in computed.
 have equal : Some answer = Some true.
 { exact (graph_functional body
     (split_compare (trans_local Γ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
                    (trans_local Γ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
                    (trans X) (trans Y)) (Some answer) (Some true) run computed). }
 injection equal as ->.
 apply (source_chain_at_common_sort Γ X Y s left right).
 exact (proj1 accepted eq_refl).
Qed.
End Guards.
