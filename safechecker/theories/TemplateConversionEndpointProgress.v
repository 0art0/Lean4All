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
 TemplateConversionSingletonProgress TemplateConversionEnvironment TemplateMetadataCompleteness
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
 induction cert; cbn [template_neutral_endpoint_statement] in *; try exact tt.
 - intros T typed. apply template_neutral_endpoint_spine. intro args.
   destruct (nth_error Γ i) as [decl|] eqn:selected; [|discriminate e].
   cbn in e. injection e as empty.
   exact (template_assumption_spine_eventually (declarations := declarations) universes Γ i decl args selected empty).
 - intros T typed. apply template_neutral_endpoint_spine. intro args.
   exact (template_axiom_spine_eventually wfΣ translated universes Γ c u decl args d e).
 - intros T typed.
   destruct (inversion_App_parts typed) as [domain [codomain [function argument]]].
   destruct (IHcert _ function) as [bare spine].
   apply template_neutral_endpoint_spine. intro args.
   cbn [trans]. rw AstUtils.mkApps_app. exact (spine e (trans a :: args)).
 - intros U typed. destruct (IHcert T t) as [bare spine].
   apply template_neutral_endpoint_spine. intro args.
   exact (template_relevant_case_spine_eventually wfΣ translated universes Γ ci p c brs mdecl idecl args
     d e cert bare).
 - intros T typed.
   pose (plan := template_certified_singleton_plan wfΣ translated d).
   pose proof (left := singleton_plan_left_sorting plan).
   pose proof (right := singleton_plan_right_sorting plan).
   pose proof (compared := type_comparisons _ _ _ _ left right).
   pose proof (bare := template_certified_singleton_stuck_progress wfΣ hInj hNorm hComparison
     guards compatible translated d plan cert1 cert2 e compared).
   apply template_neutral_endpoint_spine. intro args.
   apply template_ordinary_spine_eventually; try reflexivity. exact bare.
 - intros T typed. apply template_neutral_endpoint_spine. intro args. subst brs.
   exact (template_empty_case_spine_eventually wfΣ translated universes Γ ci p c mdecl idecl args d e e0).
 - intros T typed.
   destruct (annotated_projection_inversion typed) as [md [id [cd [pd [declared [cu [scrutinee rest]]]]]]].
   destruct (IHcert _ scrutinee) as [bare spine].
   apply template_neutral_endpoint_spine. intro args.
   exact (template_projection_spine_eventually (Σ := Σ) (declarations := declarations)
     universes Γ p u pars s c args cert bare).
 - intros T typed.
   change (template_neutral_endpoint_progress (declarations := declarations) universes Γ (mkApps (tFix mfix idx) [])).
   apply template_fix_endpoint_spine.
   change (eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
     (trans (tFix mfix idx)) = Some (trans (tFix mfix idx)))).
   exists 1. intros [|fuel] enough; [lia|reflexivity].
 - intros T typed. apply template_fix_endpoint_spine.
   exact (template_short_fix_eventually (declarations := declarations) universes Γ mfix idx args narg fn e e0).
 - intros T typed.
   destruct (nth_error args narg) as [annot|] eqn:selected.
   2: { rw nth_error_map selected in e0. discriminate e0. }
   rw nth_error_map selected in e0. injection e0 as <-.
   destruct (ComputationalSoundness.annotated_mkApps_argument typed selected) as [argument sorted].
   pose proof (relevance := template_fix_relevance_typed wfΣ hInj typed e selected argument sorted).
   apply template_fix_endpoint_spine.
   destruct (relevance_of_sort annot.(aa_sdom)).
   + exact (template_stuck_fix_eventually universes Γ mfix idx args narg fn annot
       e selected cert relevance (IHcert _ argument).1).
   + exact (template_irrelevant_fix_eventually universes Γ mfix idx args narg fn annot
       e selected relevance).
 - intros T typed. apply template_fix_endpoint_spine.
   exact (template_typed_irrelevant_fix_progress wfΣ hInj universes Γ mfix idx args T narg fn a Targ
     typed e e0 t i).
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
