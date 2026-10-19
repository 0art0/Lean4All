(* Distributed under the terms of the MIT license. *)
(** Agreement of every returned direct Template verdict with declarative conversion. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique
  PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution
  PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv
  PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
  TemplateConversionContexts TemplateConversionInference TemplateConversionInferenceSoundness
  TemplateConversionTelescope TemplateConversionGlobalSoundness TemplateConversionEnvironment
  TemplateConversionCase TemplateConversionProjection
  TemplateConversionSpine TemplateConversionSyntactic TemplateMetadataCompleteness
  TemplateConversionVariables TemplateConversionBlock TemplateConversionHeadReduction.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

From MetaRocq.SafeChecker Require Import TemplateConversionSimulation TemplateConversionComparison TemplateConversionCorrectness TemplateElaborationCompleteness.

From MetaRocq.SafeChecker Require Import PCUICConversionCongruence TemplateConversionBinders
 TemplateConversionReadiness TemplateConversionPositive.

From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require Import TemplateConversionTermPositive TemplateConversionWorkerPositive
 TemplateConversionNeutralPositive TemplateConversionEvaluation TemplateFixpointCompleteness TemplateBidirectional PCUICSafeConversionComplete.


From MetaRocq.SafeChecker Require Import TemplateConversionPositiveSoundness TemplateConversionTermAgreement
 TemplateConversionHeadAgreement TemplateConversionWhnfStep TemplateConversionWhnfSimulation TemplateConversionAgreement.
Record template_complete_at {cf : checker_flags} (Σ : global_env_ext)
 (declarations : Ast.Env.global_declarations) (fuel : nat) : Prop := {
 template_complete_heads : forall Γ t A s raw, typing Σ Γ t A -> typing Σ Γ A (tSort s) ->
   Sort.is_sprop s = false ->
   template_whnf declarations (template_constraint_universes Σ) fuel (trans_local Γ) (trans t) = Some raw ->
   ∥ template_whnf_origin Σ Γ t A raw ∥;
 template_complete_terms : forall Γ A s t u answer,
   typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
   cumulSpec0 typing Σ Γ Conv t u A ->
   template_compare_with fuel (template_compare_worker declarations (template_constraint_universes Σ) fuel)
     (trans_local Γ) (trans A) s (trans t) (trans u) = Some answer -> answer = true;
 template_complete_neutrals : forall Γ t u A B answer,
   typing Σ Γ t A -> typing Σ Γ u B ->
   template_head_ready (trans t) -> template_head_ready (trans u) ->
   template_declarative_head_agree Σ Γ t u ->
   template_compare_neutral declarations (template_constraint_universes Σ) fuel (trans_local Γ)
     (trans t) (trans u) = Some answer -> answer = true;
 template_complete_typed : forall Γ t u A B answer,
   typing Σ Γ t A -> typing Σ Γ u B -> cumulSpec0 typing Σ Γ Conv t u A ->
   template_compare_typed fuel (template_infer declarations (template_constraint_universes Σ) fuel)
     (template_sort declarations (template_constraint_universes Σ) fuel)
     (template_compare_with fuel (template_compare_worker declarations (template_constraint_universes Σ) fuel))
     (trans_local Γ) (trans t) (trans u) = Some answer -> answer = true
}.

Section Completeness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
 (compatible : annotation_recursive_compatibility (Σ := Σ))
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).

(** Successful comparison of convertible inputs cannot return [false].
    This theorem does not assert that a fuel-limited call returns a verdict. *)
Theorem template_conversion_complete_on_return fuel : template_complete_at Σ declarations fuel.
Proof.
 induction fuel as [|n [strong_heads complete head_complete typed_complete]].
 - constructor.
   + intros; discriminate.
   + intros Γ A s t u answer sorted left right converted computed.
     unfold template_compare_with in computed.
     destruct (TemplateSyntacticComparison.template_syntax_equal 0 (trans t) (trans u)); [now injection computed|].
     destruct (Sort.is_sprop s); [now injection computed|discriminate].
   + intros Γ t u A B answer left right ready_t ready_u agreement computed.
     change ((if TemplateSyntacticComparison.template_syntax_equal 0 (trans t) (trans u) then Some true else None) = Some answer) in computed.
     destruct (TemplateSyntacticComparison.template_syntax_equal 0 (trans t) (trans u));
       [now injection computed|discriminate].
   + intros Γ t u A B answer left right converted computed.
     unfold template_compare_typed in computed.
     destruct (TemplateSyntacticComparison.template_syntax_equal 0 (trans t) (trans u));
       [now injection computed|discriminate].
 - destruct (template_conversion_positive_sound wfΣ hInj hNorm hComparison guards compatible translated n)
     as [heads readers sorts terms types neutrals typed].
   assert (new_heads : forall Γ t A s raw, typing Σ Γ t A -> typing Σ Γ A (tSort s) ->
     Sort.is_sprop s = false -> template_whnf declarations universes (S n) (trans_local Γ) (trans t) = Some raw ->
     ∥ template_whnf_origin Σ Γ t A raw ∥).
   { intros Γ t A s raw left sorted nonproof read.
     exact (template_whnf_origin_step wfΣ hInj hNorm hComparison translated universes n
       terms complete strong_heads left sorted nonproof read). }
   assert (new_neutrals : forall Γ t u A B answer,
     typing Σ Γ t A -> typing Σ Γ u B ->
     template_head_ready (trans t) -> template_head_ready (trans u) ->
     template_declarative_head_agree Σ Γ t u ->
     template_compare_neutral declarations universes (S n) (trans_local Γ) (trans t) (trans u) = Some answer -> answer = true).
   { intros Γ t u A B answer left right ready_t ready_u agreement read.
     exact (template_head_agreement_step wfΣ hInj hNorm translated n heads readers sorts complete terms types neutrals
       head_complete left right ready_t ready_u agreement read). }
   assert (new_terms : forall Γ A s t u answer,
     typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
     cumulSpec0 typing Σ Γ Conv t u A ->
     template_compare_with (S n) (template_compare_worker declarations universes (S n))
       (trans_local Γ) (trans A) s (trans t) (trans u) = Some answer -> answer = true).
   { intros Γ A s t u answer sorted left right converted computed.
     unfold template_compare_with in computed.
     destruct (TemplateSyntacticComparison.template_syntax_equal (S n) (trans t) (trans u)); [now injection computed|].
     destruct (Sort.is_sprop s) eqn:nonproof; [now injection computed|].
     rw template_compare_worker_step in computed.
     exact (template_compare_step_terms_agree wfΣ hInj hNorm hComparison translated _ _
       (fun Δ X sx rx x y b sorted same l r cv c => complete Δ X sx x y b sorted l r cv
         (eq_trans (template_compare_relevance_only declarations universes n _ _ _ _ _ _ (eq_sym same)) c))
       (fun Δ X Y sx b l r cv c => complete Δ (tSort sx) (Sort.super sx) X Y b
         (type_Sort Σ Δ sx (typing_wf_local l) (typing_wf_sort wfΣ l)) l r cv
         (eq_trans (eq_sym (template_compare_types_at_sort declarations universes n _ sx _ _)) c))
       head_complete
       _ strong_heads (template_whnf_head_ready declarations universes n) sorted nonproof left right converted computed). }
   destruct (template_conversion_positive_sound wfΣ hInj hNorm hComparison guards compatible translated (S n))
     as [p_heads new_readers new_sorts p_terms p_types p_neutrals p_typed].
   constructor; try assumption.
   intros Γ t u A B answer left right converted computed.
   eapply (template_compare_typed_agrees wfΣ (S n) _ _ _ new_readers new_sorts);
     [|exact new_terms|exact left|exact right|exact converted|exact computed].
   intros Δ X Y sx sy b typedX typedY compared read.
   assert (sort_sort : typing Σ Δ (tSort sx) (tSort (Sort.super sx)))
     by (eapply type_Sort; [exact (typing_wf_local typedX)|exact (typing_wf_sort wfΣ typedX)]).
   exact (new_terms _ _ _ _ _ _ sort_sort typedX (cumul_typing wfΣ _ Conv _ _ _ compared).2 compared read).
Qed.

Theorem template_direct_verdict fuel {Γ A s t u answer}
 (sorted : typing Σ Γ A (tSort s)) (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (computed : isconv_template_direct declarations universes fuel (trans_local Γ)
   (trans A) s (trans t) (trans u) = Some answer) : template_verdict Σ Γ A t u answer.
Proof.
 split.
 - intro accepted. subst answer.
   exact (template_direct_acceptance_sound wfΣ hInj hNorm hComparison guards compatible translated fuel sorted left right computed).
 - intros [converted].
   destruct (template_conversion_complete_on_return fuel) as [heads terms neutrals typed].
   exact (terms _ _ _ _ _ _ sorted left right converted computed).
Qed.

Theorem template_direct_certified_agreement fuel {Γ A s t u answer}
 (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u A ∥) (sorted : ∥ typing Σ Γ A (tSort s) ∥)
 (computed : isconv_template_direct declarations universes fuel (trans_local Γ)
   (trans A) s (trans t) (trans u) = Some answer) :
 answer = conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) left right sorted).
Proof.
 apply (proj1 (template_verdict_certified (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) left right sorted)).
 destruct left as [left], right as [right], sorted as [sorted].
 exact (template_direct_verdict fuel sorted left right computed).
Qed.

Corollary template_direct_rejection_sound fuel {Γ A s t u}
 (sorted : typing Σ Γ A (tSort s)) (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (computed : isconv_template_direct declarations universes fuel (trans_local Γ)
   (trans A) s (trans t) (trans u) = Some false) :
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥ -> False.
Proof.
 intro converted. discriminate ((proj2 (template_direct_verdict fuel sorted left right computed)) converted).
Qed.

Theorem template_typed_verdict fuel {Γ t u A B answer}
 (left : typing Σ Γ t A) (right : typing Σ Γ u B)
 (computed : template_compare_typed fuel (template_infer declarations universes fuel)
   (template_sort declarations universes fuel)
   (template_compare_with fuel (template_compare_worker declarations universes fuel))
   (trans_local Γ) (trans t) (trans u) = Some answer) : template_verdict Σ Γ A t u answer.
Proof.
 split.
 - intro accepted. subst answer.
   destruct (template_conversion_positive_sound wfΣ hInj hNorm hComparison guards compatible translated fuel)
     as [heads readers sorts terms types neutrals typed].
   exact (typed _ _ _ _ _ left right computed).
 - intros [converted].
   destruct (template_conversion_complete_on_return fuel) as [heads terms neutrals typed].
   exact (typed _ _ _ _ _ _ left right converted computed).
Qed.

Corollary template_typed_certified_agreement fuel {Γ A s t u answer}
 (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u A ∥) (sorted : ∥ typing Σ Γ A (tSort s) ∥)
 (computed : template_compare_typed fuel (template_infer declarations universes fuel)
   (template_sort declarations universes fuel)
   (template_compare_with fuel (template_compare_worker declarations universes fuel))
   (trans_local Γ) (trans t) (trans u) = Some answer) :
 answer = conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) left right sorted).
Proof.
 apply (proj1 (template_verdict_certified (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) left right sorted)).
 destruct left as [left], right as [right]. exact (template_typed_verdict fuel left right computed).
Qed.

Theorem template_inferred_verdict fuel {Γ t u A s answer}
 (left : typing Σ Γ t A) (right : typing Σ Γ u A) (sorted : typing Σ Γ A (tSort s))
 (computed : infer_template_conversion declarations universes fuel (trans_local Γ)
   (trans t) (trans u) = Some answer) : template_verdict Σ Γ A t u answer.
Proof.
 destruct (template_conversion_positive_sound wfΣ hInj hNorm hComparison guards compatible translated fuel)
   as [heads readers sorts terms types neutrals typed].
 unfold infer_template_conversion in computed.
 destruct (template_infer declarations universes fuel (trans_local Γ) (trans t))
   as [rawC|] eqn:read; [|discriminate].
 destruct (readers _ _ _ _ left read) as [[C [erased inferred]]].
 rw -erased in computed.
 destruct (template_sort declarations universes fuel (trans_local Γ) (trans C))
   as [read_s|] eqn:read_sort; [|discriminate].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sortC sortedC].
 destruct (sorts _ _ _ _ sortedC read_sort) as [readC].
 pose proof (compared_types := ComputationalSoundness.typing_types_comparison wfΣ left inferred sorted).
 assert (right_at_C : typing Σ Γ u C).
 { eapply type_Cumul; [exact right|exact (cumul_typing wfΣ _ Conv _ _ _ compared_types).2|exact compared_types]. }
 apply (proj2 (template_verdict_retype wfΣ left inferred)).
 exact (template_direct_verdict fuel readC inferred right_at_C computed).
Qed.

Corollary template_inferred_certified_agreement fuel {Γ A s t u answer}
 (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u A ∥) (sorted : ∥ typing Σ Γ A (tSort s) ∥)
 (computed : infer_template_conversion declarations universes fuel (trans_local Γ)
   (trans t) (trans u) = Some answer) :
 answer = conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) left right sorted).
Proof.
 apply (proj1 (template_verdict_certified (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) left right sorted)).
 destruct left as [left], right as [right], sorted as [sorted].
 exact (template_inferred_verdict fuel left right sorted computed).
Qed.

Corollary template_direct_fuel_consistent fuel other_fuel {Γ A s t u answer other_answer}
 (sorted : typing Σ Γ A (tSort s)) (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (computed : isconv_template_direct declarations universes fuel (trans_local Γ)
   (trans A) s (trans t) (trans u) = Some answer)
 (other_computed : isconv_template_direct declarations universes other_fuel (trans_local Γ)
   (trans A) s (trans t) (trans u) = Some other_answer) : answer = other_answer.
Proof.
 pose proof (first := template_direct_certified_agreement fuel (sq left) (sq right) (sq sorted) computed).
 pose proof (second := template_direct_certified_agreement other_fuel (sq left) (sq right) (sq sorted) other_computed).
 congruence.
Qed.

Corollary template_whnf_certified fuel {Γ t A s raw}
 (typed : typing Σ Γ t A) (sorted : typing Σ Γ A (tSort s)) (nonproof : Sort.is_sprop s = false)
 (computed : template_whnf declarations universes fuel (trans_local Γ) (trans t) = Some raw) :
 ∥ template_whnf_origin Σ Γ t A raw ∥.
Proof.
 destruct (template_conversion_complete_on_return fuel) as [heads terms neutrals compared].
 exact (heads _ _ _ _ _ typed sorted nonproof computed).
Qed.
End Completeness.
