(* Distributed under the terms of the MIT license. *)
(** Evaluation of certified endpoints, including rejected singleton guards. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
 PCUICAnnotatedSpine PCUICAnnotatedProjection PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping
 PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
 PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalSound PCUICComputationalNormalSound.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionContexts
 TemplateConversionReaderPlan TemplateConversionHeadProgress TemplateConversionHeadReduction TemplateConversionFixProgress
 TemplateConversionSingletonProgress TemplateConversionRank TemplateConversionRankProgress TemplateConversionEnvironment TemplateMetadataCompleteness
 TemplateFixpointCompleteness PCUICCertifiedHeadComputation.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Endpoints.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
 (compatible : annotation_recursive_compatibility (Σ := Σ))
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).
Hypothesis type_comparisons : forall Γ s t u,
 typing Σ Γ t (tSort s) -> typing Σ Γ u (tSort s) ->
 eventually (fun fuel => ∑ answer,
   isconv_template_direct declarations universes fuel (trans_local Γ)
     (trans (tSort s)) (Sort.super s) (trans t) (trans u) = Some answer).

Definition template_neutral_endpoint_statement (j : C.normalization_judgment) : Type :=
 match j with
 | C.nj_whne Γ t => forall T, typing Σ Γ t T ->
   template_neutral_endpoint_progress (declarations := declarations) universes Γ t
 | _ => unit
 end.

Theorem template_neutral_endpoint_from_comparisons j (cert : C.certified_derivation Σ j) :
 template_neutral_endpoint_statement j.
Proof.
 destruct j; cbn [template_neutral_endpoint_statement]; try exact tt.
 intros T typed.
 pose proof (progress := template_ranked_neutral_endpoint wfΣ hInj hNorm hComparison guards compatible translated _ cert).
 cbn [template_ranked_neutral_endpoint_statement] in progress. eapply progress.
 - intros Δ X Y r task smaller.
   apply type_comparisons.
   + exact (C.deep_type_has_type Σ _ _ _ _ task.(type_task_left)).
   + exact (C.deep_type_has_type Σ _ _ _ _ task.(type_task_right)).
 - exact typed.
Qed.

Theorem template_whnf_endpoint_from_comparisons {Γ t A}
 (normal : C.whnf Σ Γ t) (typed : typing Σ Γ t A) :
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
   (trans t) = Some (trans t)).
Proof.
 unfold C.whnf in normal. depelim normal.
 all: try solve [exists 1; intros [|fuel] enough; [lia|reflexivity]].
 - exact (template_neutral_endpoint_from_comparisons _ normal _ typed).1.
 - exists 2. intros [|[|fuel]] enough; try lia.
   exact (template_whnf_inductive universes fuel Γ i u args).
 - exists 2. intros [|[|fuel]] enough; try lia.
   exact (template_whnf_constructor universes fuel Γ i k u args).
 - exists 2. intros [|[|fuel]] enough; try lia.
   apply template_whnf_cofix_spine.
Qed.
End Endpoints.
