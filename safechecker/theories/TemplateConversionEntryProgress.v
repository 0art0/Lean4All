(* Distributed under the terms of the MIT license. *)
(** Sufficient-fuel bounds for the inferred-type entry points. The shared
    head induction derives type-head progress from comparison progress and
    logical deep normalization; no separate type-head premise is needed. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
 PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedCumulTyping
 PCUICConversionBoundary PCUICClosedTyp PCUICWfUniverses PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction PCUICComputationalNormalSound.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionContexts
 TemplateConversionReaderProgress TemplateConversionComparisonProgress TemplateConversionInferenceSoundness TemplateMetadataCompleteness
 TemplateConversionCompleteness TemplateConversionCorrectness TemplateFixpointCompleteness
 PCUICSafeConversionComplete.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section EntryProgress.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
 (compatible : annotation_recursive_compatibility (Σ := Σ))
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).

(** The comparison premise concerns the direct entry point at fixed inputs.
    The inferred type and its sort are chosen before this premise is used. *)
Theorem template_inferred_progress_from_components {Γ A s t u}
 (sorted : typing Σ Γ A (tSort s)) (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (comparisons : forall Γ A s t u, typing Σ Γ A (tSort s) ->
   typing Σ Γ t A -> typing Σ Γ u A ->
   eventually (fun fuel => ∑ answer,
     isconv_template_direct declarations universes fuel (trans_local Γ)
       (trans A) s (trans t) (trans u) = Some answer)) :
 eventually (fun fuel => infer_template_conversion declarations universes fuel
   (trans_local Γ) (trans t) (trans u) = Some
   (conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
     (sq left) (sq right) (sq sorted)))).
Proof.
 pose (type_heads := template_type_head_progress_from_comparisons wfΣ hInj hNorm hComparison
   guards compatible translated comparisons).
 destruct (template_reader_progress wfΣ hInj hNorm translated universes type_heads t Γ A left)
   as [X [inferred read]].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sx sortedX].
 destruct (template_sort_progress wfΣ hInj hNorm translated universes type_heads sortedX)
   as [r [sortedR sort_read]].
 pose proof (types := ComputationalSoundness.typing_types_comparison wfΣ left inferred sorted).
 assert (rightX : typing Σ Γ u X).
 { eapply type_Cumul; [exact right|exact (cumul_typing wfΣ _ Conv _ _ _ types).2|exact types]. }
 destruct (eventually_pair _ _ read
   (eventually_pair _ _ sort_read (comparisons _ _ _ _ _ sortedR inferred rightX)))
   as [bound complete].
 exists bound. intros fuel enough.
 destruct (complete fuel enough) as [read_t [read_sort [answer computed]]].
 assert (result : infer_template_conversion declarations universes fuel
   (trans_local Γ) (trans t) (trans u) = Some answer).
 { unfold infer_template_conversion. now rw read_t read_sort. }
 pose proof (agrees := template_inferred_certified_agreement wfΣ hInj hNorm hComparison
   guards compatible translated fuel (sq left) (sq right) (sq sorted) result).
 now rw -agrees.
Qed.
(** The independently inferred types are compared first. Their acceptance
    follows from typing uniqueness, before the inhabitants are compared. *)
Theorem template_typed_progress_from_components {Γ A s t u}
 (sorted : typing Σ Γ A (tSort s)) (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (comparisons : forall Γ A s t u, typing Σ Γ A (tSort s) ->
   typing Σ Γ t A -> typing Σ Γ u A ->
   eventually (fun fuel => ∑ answer,
     isconv_template_direct declarations universes fuel (trans_local Γ)
       (trans A) s (trans t) (trans u) = Some answer)) :
 eventually (fun fuel => template_compare_typed fuel (template_infer declarations universes fuel)
   (template_sort declarations universes fuel)
   (template_compare_with fuel (template_compare_worker declarations universes fuel))
   (trans_local Γ) (trans t) (trans u) = Some
   (conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
     (sq left) (sq right) (sq sorted)))).
Proof.
 pose (type_heads := template_type_head_progress_from_comparisons wfΣ hInj hNorm hComparison
   guards compatible translated comparisons).
 destruct (template_reader_progress wfΣ hInj hNorm translated universes type_heads t Γ A left)
   as [X [inferredX readX]].
 destruct (template_reader_progress wfΣ hInj hNorm translated universes type_heads u Γ A right)
   as [Y [inferredY readY]].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) inferredX) as [sx sortedX].
 destruct (template_sort_progress wfΣ hInj hNorm translated universes type_heads sortedX)
   as [r [sortedR readR]].
 pose proof (typesX := ComputationalSoundness.typing_types_comparison wfΣ left inferredX sorted).
 pose proof (typesY := ComputationalSoundness.typing_types_comparison wfΣ right inferredY sorted).
 pose proof (XA := conv_retarget (wfΣ := wfΣ) (cumul_Sym typing Σ Γ Conv _ _ _ typesX) sortedR).
 pose proof (AY := conv_retarget (wfΣ := wfΣ) typesY (cumul_typing wfΣ _ Conv _ _ _ XA).2).
 assert (XY : cumulSpec0 typing Σ Γ Conv X Y (tSort r)).
 { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) left)|exact XA|exact AY]. }
 pose proof (Ysort := (cumul_typing wfΣ _ Conv _ _ _ XY).2).
 pose proof (sortR := type_Sort Σ Γ r (typing_wf_local sortedR) (typing_wf_sort wfΣ sortedR)).
 assert (rightX : typing Σ Γ u X).
 { eapply type_Cumul; [exact right|exact (cumul_typing wfΣ _ Conv _ _ _ typesX).2|exact typesX]. }
 destruct (eventually_pair _ _ readX (eventually_pair _ _ readY
   (eventually_pair _ _ readR (eventually_pair _ _
     (comparisons _ _ _ _ _ sortR sortedR Ysort)
     (comparisons _ _ _ _ _ sortedR inferredX rightX))))) as [bound complete].
 exists bound. intros fuel enough.
 destruct (complete fuel enough) as [read_t [read_u [read_sort [[types type_result] [answer term_result]]]]].
 assert (type_accept : types = true).
 { destruct (template_conversion_complete_on_return wfΣ hInj hNorm hComparison guards compatible translated fuel)
     as [heads terms neutrals typed].
   exact (terms _ _ _ _ _ _ sortR sortedR Ysort XY type_result). }
 subst types.
 destruct (TemplateSyntacticComparison.template_syntax_equal fuel (trans t) (trans u)) eqn:syntactic.
 - assert (result : template_compare_typed fuel (template_infer declarations universes fuel)
     (template_sort declarations universes fuel)
     (template_compare_with fuel (template_compare_worker declarations universes fuel))
     (trans_local Γ) (trans t) (trans u) = Some true).
   { unfold template_compare_typed. now rw syntactic. }
   pose proof (agrees := template_typed_certified_agreement wfΣ hInj hNorm hComparison
     guards compatible translated fuel (sq left) (sq right) (sq sorted) result).
   now rw -agrees.
 - assert (result : template_compare_typed fuel (template_infer declarations universes fuel)
     (template_sort declarations universes fuel)
     (template_compare_with fuel (template_compare_worker declarations universes fuel))
     (trans_local Γ) (trans t) (trans u) = Some answer).
   { unfold template_compare_typed. rw syntactic read_t read_sort read_u.
     change (template_and (isconv_template_direct declarations universes fuel (trans_local Γ)
       (trans (tSort r)) (Sort.super r) (trans X) (trans Y))
       (fun _ => isconv_template_direct declarations universes fuel (trans_local Γ)
         (trans X) r (trans t) (trans u)) = Some answer).
     now rw type_result /template_and term_result. }
   pose proof (agrees := template_typed_certified_agreement wfΣ hInj hNorm hComparison
     guards compatible translated fuel (sq left) (sq right) (sq sorted) result).
   now rw -agrees.
Qed.
End EntryProgress.
