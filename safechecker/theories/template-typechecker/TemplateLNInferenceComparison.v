(* Distributed under the terms of the MIT license. *)
(** Reuse reference inference, joining and sorting. Select the local
    comparison only after those operations produce a common carrier. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.SafeChecker Require Import TemplateConversionEnvironmentModel TemplateConversionBackend.
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst Universes Reflect.
From MetaRocq.PCUIC Require PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICGlobalEnv PCUICCases PCUICConversionBoundary PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Conversion Require PCUICArityRaise PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete PCUICNormalSound.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionPartial TemplateConversionPartialProofs TemplateConversionOrigins TemplateConversionComparisonRanks TemplateConversionTwoContexts TemplateConversionSplitValues TemplateConversionSplitTypes TemplateConversionSplitNeutrals TemplateConversionVerdicts.
From MetaRocq.TemplatePCUIC Require TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require PCUICSafeConversionComplete PCUICSafeConversionView PCUICSafeConversionAttemptProperties PCUICSafeConversionHeadProgress PCUICSafeConversionHeadComparison.
From MetaRocq.SafeChecker Require Import TemplateConversionSplitTotality.
From Equations Require Equations.
From Stdlib Require ssreflect Logic.Eqdep_dec.
(** * [TemplateConversionTwoContextsInferredTotal] *)
From MetaRocq.PCUIC.Conversion Require PCUICRaiseJoin PCUICErasureNormalDeterminism PCUICNormalStructuralComplete PCUICChainCollapse PCUICArityRaise.
From MetaRocq.PCUIC Require PCUICConversionChain.
From MetaRocq.Utils Require PartialFixpoint.
From MetaRocq.SafeChecker Require TemplateConversionCumulSound PCUICRaiseConversion PCUICSafeConversionElChains.
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp.
From MetaRocq.SafeChecker Require Import TemplateLNConversion TemplateLNAtomicInference
  TemplateConversionSplitInferred.

Module TemplateLNInferenceComparison.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICAlphaAdmissible PCUICClosedTyp.
Import PCUICContextConversionTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalSound PCUICComputationalNormalSound.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionPartial TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionPartialProofs.TemplateConversionPartialOrder TemplateConversionPrincipalReaders.TemplateConversionPrincipalOrder TemplateConversionTwoContexts TemplateConversionOrigins.TemplateConversionTwoContextsGraph TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement TemplateConversionSplitNeutrals.TemplateConversionTwoContextsProgress TemplateConversionTwoContextsJoint TemplateConversionTwoContextsTotal TemplateConversionTwoContextsReaderTotal PCUICSafeConversionView PCUICSafeConversionComplete.
Import TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionPartialProofs.TemplateConversionPartialHeadProgress TemplateConversionSplitTotality.TemplateConversionTwoContextsReaderTotal TemplateConversionSplitTypes.TemplateConversionTwoContextsLocalModel.
Import Util Partial PFix.
Import ssreflect.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Import PCUICConversionChain PCUICArityRaise PCUICChainCollapse.
Import TemplateConversionTwoContextsInferredTotal.

(** Preserve each reference inference outcome. Try LN only at the final
    comparison, after reference inference has established a common carrier. *)
Definition infer_using declarations unfolds fuel
 (run : forall q, partial (template_split_response q))
 (initial : Ast.Env.context -> Ast.term -> partial (option Ast.term))
 Γ t u : partial (option bool) :=
 p_bind (initial Γ t) (fun inferred =>
 match inferred with
 | None => p_ret None
 | Some A => p_bind (initial Γ u) (fun inferred' =>
   match inferred' with
   | None => p_ret None
   | Some B => p_bind (template_join_with run Γ A B) (fun joined =>
     match joined with
     | None => p_ret None
     | Some None => p_ret (Some false)
     | Some (Some J) => p_bind (run (split_local (request_sort Γ J))) (fun sorted =>
       match sorted with
       | None => p_ret None
       | Some sJ =>
           TemplateLNConversion.with_fallback declarations unfolds fuel Γ sJ t u
             (run (split_compare Γ J sJ Γ J sJ t u))
       end)
     end)
   end)
 end).

Definition infer declarations unfolds fuel run :=
  infer_using declarations unfolds fuel run
    (fun Γ raw => run (split_local (request_infer Γ raw))).

Definition infer_completed declarations universes unfolds fuel :=
  infer declarations unfolds fuel (template_split_run declarations universes).

Definition infer_atomic_completed declarations universes unfolds fuel valid_sort valid_instance :=
  infer_using declarations unfolds fuel (template_split_run declarations universes)
    (fun Γ raw => TemplateLNAtomicInference.run declarations universes valid_sort valid_instance
      (split_local (request_infer Γ raw))).

Section Soundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (environment : template_environment_view Σ declarations)
 (translated : trans_global_decls (PCUICEnvironment.declarations (fst_ctx Σ)) =
    Some declarations).
Local Abbreviation universes := (template_universes Σ).
Context `{backend : template_split_backend declarations universes}.
Context {source_reader : template_split_source_reader Σ declarations universes backend}.
Context (head_rule : forall Γ t (parent : template_head_task (Σ := Σ) Γ t),
  (forall child, template_task_lt child (task_head Γ t parent) ->
    template_partial_head_call_progress
      (model := template_split_local_model declarations universes) child) ->
  template_partial_head_call_progress
    (model := template_split_local_model declarations universes) (task_head Γ t parent)).
Let body := @template_split_body declarations universes backend.
Local Abbreviation run := (@template_backend_run declarations universes backend).
Context (leaves : forall Γ t T, typing Σ Γ t T -> template_split_leaf t ->
  {X : term & typing Σ Γ t X *
    graph body (split_local (request_infer (trans_local Γ) (trans t))) (Some (trans X))}).
Context (value_total : forall Γ t u A s, ∥ typing Σ Γ t A ∥ -> ∥ typing Σ Γ u A ∥ ->
  ∥ typing Σ Γ A (tSort s) ∥ -> exists answer,
  run (split_compare (trans_local Γ) (trans A) s (trans_local Γ) (trans A) s (trans t) (trans u)) ↦ Some answer /\
  (answer = true <-> ∥ convSpec0 typing Σ Γ t u A ∥)).

Theorem infer_using_correct unfolds fuel initial
 (initial_agrees : forall Γ raw result,
   run (split_local (request_infer Γ raw)) ↦ result -> initial Γ raw ↦ result)
 {Γ t u A s}
 (left : ∥ Σ ⨾ Γ ⊢ t : A ∥) (right : ∥ Σ ⨾ Γ ⊢ u : A ∥)
 (sorted : ∥ Σ ⨾ Γ ⊢ A : tSort s ∥) :
 exists answer,
 infer_using declarations unfolds fuel run initial (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
 (answer = true <-> ∥ Σ ⨾ Γ ⊢ t ≡ u : A ∥).
Proof.
 destruct left as [left], right as [right], sorted as [sorted].
 destruct (template_backend_reader_full_total wfΣ hInj hHeads hNorm hComparison environment head_rule leaves t Γ A left)
   as [t' [X [[[[et tX] rXA] readL] interpL]]].
 destruct (template_backend_reader_full_total wfΣ hInj hHeads hNorm hComparison environment head_rule leaves u Γ A right)
   as [u' [Y [[[[eu tY] rYA] readR] interpR]]].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) tX) as [sX sortedX].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) tY) as [sY sortedY].
 destruct (comparison_type_normalization wfΣ hNorm sorted) as [n cert].
 destruct (template_join_complete wfΣ hInj hHeads hNorm hComparison
   environment head_rule n Γ Γ X Y A sX sY s
   (normal_ctx_move_refl (typing_wf_local left)) sortedX sortedY sorted cert rXA rYA)
   as [P [joinGraph [[sP [hP [rXP [rYP rPA]]]]]]].
 destruct (template_backend_sort_total wfΣ hInj hHeads hNorm hComparison environment head_rule leaves hP)
   as [P' [k [[[eP hP'] _] sortG]]].
 pose proof (TemplateConversionVerdicts.TemplateConversionErasureCoherence.template_erasure_agreement
   wfΣ hInj hNorm P P' Γ Γ _ _ (eq_sym eP) hP hP') as eaP.
 pose proof (TemplateConversionSplitTypes.TemplateConversionTwoContextsShortcuts.erased_type_chain
   wfΣ hInj hHeads hNorm hComparison eaP hP hP') as chP.
 destruct (interpL P sP hP rXP rPA) as [t'' [et'' ht'']].
 destruct (interpR P sP hP rYP rPA) as [u'' [eu'' hu'']].
 pose proof (chain_retype wfΣ chP ht'') as htP.
 pose proof (chain_retype wfΣ chP hu'') as huP.
 pose proof (rP'A := raise_chain_left Σ (chain_sym chP) rPA).
 destruct (value_total _ _ _ _ _
   (sq htP) (sq huP) (sq hP')) as [answer [reference agrees]].
 pose proof (TemplateLNConversion.with_fallback_agrees wfΣ translated
   hInj hHeads hNorm hComparison unfolds fuel Γ P' k t'' u'' _ answer
   (typing_wf_local htP) hP' htP huP reference agrees) as compared.
 rewrite eP et'' eu'' in compared.
 pose proof (eat := TemplateConversionVerdicts.TemplateConversionErasureCoherence.template_erasure_agreement
   wfΣ hInj hNorm t'' t Γ Γ _ _ et'' htP left).
 pose proof (eau := TemplateConversionVerdicts.TemplateConversionErasureCoherence.template_erasure_agreement
   wfΣ hInj hNorm u'' u Γ Γ _ _ eu'' huP right).
 pose proof (back := PCUICRaiseConversion.raise_conversion wfΣ hNorm hInj hHeads hComparison rP'A
   t'' u'' t u htP huP left right eat eau).
 exists answer. split.
 - unfold infer_using.
   eapply hasdef_bind; [apply initial_agrees; exact (template_split_graph_execute _ _ readL)|].
   eapply hasdef_bind; [apply initial_agrees; exact (template_split_graph_execute _ _ readR)|].
   eapply hasdef_bind.
   { exact (proj1 (PartialFixpoint.computational_pfix_graph_iff _ _ _) joinGraph). }
   eapply hasdef_bind; [exact (template_split_graph_execute _ _ sortG)|].
   exact compared.
 - split.
   + intro accepted. destruct (proj1 agrees accepted) as [converted]. exact (sq (fst back converted)).
   + intros [converted]. apply agrees, sq. exact (snd back converted).
Qed.

End Soundness.
Section Completed.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_universes Σ).
Local Instance completed_backend : template_split_backend declarations universes :=
  template_completed_backend declarations universes.
Local Instance completed_source_reader : template_split_source_reader Σ declarations universes
    (template_completed_backend declarations universes) :=
  template_completed_source_reader wfΣ declarations translated universes.
Let completed_view := template_completed_environment_view wfΣ declarations translated.
Let completed_head_rule := TemplateConversionPartialProofs.TemplateConversionPartialHeadProgress.template_partial_head_body wfΣ hInj hHeads hNorm hComparison translated
  (model := TemplateConversionSplitTypes.TemplateConversionTwoContextsLocalModel.template_split_local_model declarations universes) (TemplateConversionFoundations.TemplateConversionEnvironment.template_universes_quot_complete Σ declarations translated).

Theorem infer_completed_correct unfolds fuel {Γ t u A s}
 (left : ∥ Σ ⨾ Γ ⊢ t : A ∥) (right : ∥ Σ ⨾ Γ ⊢ u : A ∥)
 (sorted : ∥ Σ ⨾ Γ ⊢ A : tSort s ∥) :
 exists answer,
 infer_completed declarations universes unfolds fuel (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
 (answer = true <-> ∥ Σ ⨾ Γ ⊢ t ≡ u : A ∥).
Proof.
 exact (infer_using_correct wfΣ hInj hHeads hNorm hComparison completed_view translated completed_head_rule
   (template_split_completed_leaves wfΣ translated)
   (fun Γ t u A s left right sorted => isconv_template_split_total wfΣ hInj hHeads hNorm hComparison translated left right sorted)
   unfolds fuel _ (fun _ _ _ completed => completed) left right sorted).
Qed.

Theorem infer_atomic_completed_correct unfolds fuel valid_sort valid_instance {Γ t u A s}
 (left : ∥ Σ ⨾ Γ ⊢ t : A ∥) (right : ∥ Σ ⨾ Γ ⊢ u : A ∥)
 (sorted : ∥ Σ ⨾ Γ ⊢ A : tSort s ∥) :
 exists answer,
 infer_atomic_completed declarations universes unfolds fuel valid_sort valid_instance
   (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
 (answer = true <-> ∥ Σ ⨾ Γ ⊢ t ≡ u : A ∥).
Proof.
 unfold infer_atomic_completed.
 eapply (infer_using_correct wfΣ hInj hHeads hNorm hComparison completed_view translated
   completed_head_rule (template_split_completed_leaves wfΣ translated)).
 - intros. eapply isconv_template_split_total; eassumption.
 - intros. now apply TemplateLNAtomicInference.run_reference.
 - exact left.
 - exact right.
 - exact sorted.
Qed.

End Completed.
End TemplateLNInferenceComparison.
