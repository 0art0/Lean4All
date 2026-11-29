(* Distributed under the terms of the MIT license. *)
(** Source capabilities of an almost-untyped execution. A pending inductive
    signature may supply inference without pretending that its declaration
    has a completed Template translation. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICGlobalEnv PCUICConversionChain.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction PCUICArityRaise.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  TemplateConversionHeadRanks TemplateConversionTwoContexts TemplateConversionBackend
  TemplateConversionEnvironmentModel TemplateConversionFoundations TemplateConversionSplitTotality
  TemplateConversionSplitInferred TemplateStaged.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion.
From Partial Require Import Util Partial PFix.
Import TemplateConversionEnvironment TemplateConversionTwoContextsTotal
  TemplateConversionTwoContextsReaderTotal TemplateConversionTwoContextsInferredTotal
  TemplateConversionHeadRanks.TemplateConversionRank.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Contract.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  (Σ : global_env_ext) (declarations : Ast.Env.global_declarations)
  (backend : template_split_backend declarations (template_universes Σ)).
Let body := @template_split_body declarations (template_universes Σ) backend.
Let reference := infer_template_conversion_with
  (@template_backend_run declarations (template_universes Σ) backend).
Let conversion_probe := @template_backend_conversion_probe declarations (template_universes Σ)
  (@template_backend_driver declarations (template_universes Σ) backend).
Let retained_conversion := @untyped_reference_conversion declarations (template_universes Σ)
  (@template_backend_driver declarations (template_universes Σ) backend).

Record untyped_source_contract : Type := {
  source_environment : template_environment_view Σ declarations;
  source_reader : template_split_source_reader Σ declarations (template_universes Σ) backend;
  source_constants : template_constants_translated Σ declarations;
  source_head_task_total : forall Γ t (task : template_head_task (Σ := Σ) Γ t) A,
    typing Σ Γ t A -> is_relevant typing Σ Γ A ->
    graph body (split_local (request_whnf (trans_local Γ) (trans t)))
      (Some (trans task.(head_task_end)));
  source_type_head_total : forall Γ A s, typing Σ Γ A (tSort s) ->
    {H : term & convSpec0 typing Σ Γ A H (tSort s) * TypingCertificates.whnf Σ Γ H *
      graph body (split_local (request_whnf (trans_local Γ) (trans A))) (Some (trans H))};
  source_value_head_total : forall Γ t A s,
    typing Σ Γ t A -> typing Σ Γ A (tSort s) -> Sort.is_sprop s = false ->
    {H : term & convSpec0 typing Σ Γ t H A * TypingCertificates.whnf Σ Γ H *
      graph body (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans H))};
  source_infer_total : forall t Γ A, typing Σ Γ t A ->
    {t' : term & {X : term & (trans t' = trans t) * typing Σ Γ t' X *
      PCUICArityRaise.Raise Σ Γ X A *
      graph body (split_local (request_infer (trans_local Γ) (trans t))) (Some (trans X))}};
  source_sort_total : forall Γ A s, typing Σ Γ A (tSort s) ->
    {A' : term & {s' : sort & (trans A' = trans A) * typing Σ Γ A' (tSort s') *
      leq_sort (global_ext_constraints Σ) s' s *
      graph body (split_local (request_sort (trans_local Γ) (trans A))) (Some s')}};
  source_common_total : forall Γ t u A s,
    typing Σ Γ t A -> typing Σ Γ u A -> typing Σ Γ A (tSort s) ->
    exists answer : bool, reference (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
      (answer = true <-> ∥ convSpec0 typing Σ Γ t u A ∥);
  source_types_total : forall Γ X Y a b,
    typing Σ Γ X (tSort a) -> typing Σ Γ Y (tSort b) ->
    exists answer : bool, reference (trans_local Γ) (trans X) (trans Y) ↦ Some answer /\
      (answer = true <-> ∥ Chain Σ Γ X Y ∥);
  (** An optional accelerator may answer an ordinary request, but cannot
      change the retained reference result. Readiness is required only on
      the existing typed comparison domains. *)
  source_probe_reference : forall Γ t u answer,
    conversion_probe Γ t u ↦ Some answer ->
    retained_conversion Γ t u ↦ Some answer;
  source_probe_common_defined : forall Γ t u A s,
    typing Σ Γ t A -> typing Σ Γ u A -> typing Σ Γ A (tSort s) ->
    exists answer : option bool,
      conversion_probe (trans_local Γ) (trans t) (trans u) ↦ answer;
  source_probe_types_defined : forall Γ X Y a b,
    typing Σ Γ X (tSort a) -> typing Σ Γ Y (tSort b) ->
    exists answer : option bool,
      conversion_probe (trans_local Γ) (trans X) (trans Y) ↦ answer
}.
End Contract.

Section Instances.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ).

Definition completed_untyped_source declarations
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations) :
  untyped_source_contract Σ declarations (template_completed_backend declarations (template_universes Σ)).
Proof.
  constructor.
  - exact (template_completed_environment_view wfΣ declarations translated).
  - exact (template_completed_source_reader wfΣ declarations translated (template_universes Σ)).
  - exact (template_constants_of_translation wfΣ translated).
  - exact (template_split_head_task_total wfΣ hInj hHeads hNorm hComparison translated).
  - exact (template_split_type_head_total wfΣ hInj hHeads hNorm hComparison translated).
  - exact (template_split_value_head_total wfΣ hInj hHeads hNorm hComparison translated).
  - exact (template_split_reader_total wfΣ hInj hHeads hNorm hComparison translated).
  - intros Γ A s typed.
    exact (template_split_sort_total wfΣ hInj hHeads hNorm hComparison translated typed).
  - intros Γ t u A s left right sorted.
    exact (infer_template_conversion_split_total wfΣ hInj hHeads hNorm hComparison
      translated (sq left) (sq right) (sq sorted)).
  - intros Γ X Y a b left right.
    exact (infer_template_conversion_split_types wfΣ hInj hHeads hNorm hComparison translated left right).
  - intros Γ t u answer evaluated.
    change (p_ret None ↦ Some answer) in evaluated.
    destruct evaluated as [ready impossible]. specialize (impossible ready). discriminate impossible.
  - intros. exists None. apply hasdef_ret.
  - intros. exists None. apply hasdef_ret.
Defined.

Definition staged_untyped_source ds
  (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) ds) :
  untyped_source_contract Σ (staged_completed_view ds) (staged_split_backend ds (template_universes Σ)).
Proof.
  constructor.
  - exact (staged_environment_view wfΣ ds translated).
  - exact (staged_source_reader wfΣ ds translated (template_universes Σ)).
  - exact (staged_constants_translated wfΣ ds translated).
  - exact (template_backend_head_task_total wfΣ hInj hHeads hNorm hComparison
      (staged_environment_view wfΣ ds translated)
      (backend := staged_split_backend ds (template_universes Σ))
      (source_reader := staged_source_reader wfΣ ds translated (template_universes Σ))
      (staged_head_body wfΣ hInj hHeads hNorm hComparison ds translated
        (model := TemplateConversionSplitTypes.TemplateConversionTwoContextsLocalModel.template_split_local_model
          (staged_completed_view ds) (template_universes Σ)))).
  - exact (staged_type_head_total wfΣ hInj hHeads hNorm hComparison ds translated).
  - exact (template_backend_value_head_total wfΣ hInj hHeads hNorm hComparison
      (staged_environment_view wfΣ ds translated)
      (backend := staged_split_backend ds (template_universes Σ))
      (source_reader := staged_source_reader wfΣ ds translated (template_universes Σ))
      (staged_head_body wfΣ hInj hHeads hNorm hComparison ds translated
        (model := TemplateConversionSplitTypes.TemplateConversionTwoContextsLocalModel.template_split_local_model
          (staged_completed_view ds) (template_universes Σ)))).
  - exact (staged_reader_total wfΣ hInj hHeads hNorm hComparison ds translated).
  - intros Γ A s typed. exact (staged_sort_total wfΣ hInj hHeads hNorm hComparison ds translated typed).
  - intros Γ t u A s left right sorted.
    exact (infer_template_conversion_staged_total wfΣ hInj hHeads hNorm hComparison ds
      translated (sq left) (sq right) (sq sorted)).
  - intros Γ X Y a b left right.
    exact (infer_template_conversion_staged_types wfΣ hInj hHeads hNorm hComparison ds translated left right).
  - intros Γ t u answer evaluated.
    change (p_ret None ↦ Some answer) in evaluated.
    destruct evaluated as [ready impossible]. specialize (impossible ready). discriminate impossible.
  - intros. exists None. apply hasdef_ret.
  - intros. exists None. apply hasdef_ret.
Defined.
End Instances.
