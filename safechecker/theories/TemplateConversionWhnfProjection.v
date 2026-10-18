(* Distributed under the terms of the MIT license. *)
(** Weak-head certificates for Template projection evaluation. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique
  PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution
  PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv
  PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection PCUICEquality PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase
  PCUICDeepNormal PCUICComputationalNormalCertification.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
  TemplateConversionContexts TemplateConversionInference TemplateConversionInferenceSoundness
  TemplateConversionTelescope TemplateConversionGlobalSoundness TemplateConversionEnvironment
  TemplateConversionCase TemplateConversionCaseTransport TemplateConversionProjection
  TemplateConversionSpine TemplateConversionSyntactic TemplateMetadataCompleteness
  TemplateConversionVariables TemplateConversionBlock TemplateConversionHeadReduction.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

From MetaRocq.SafeChecker Require Import TemplateConversionSimulation TemplateConversionSingleton TemplateConversionComparison TemplateSyntaxEquality.


From MetaRocq.SafeChecker Require Import TemplateConversionWhnfSimulation TemplateConversionWhnfCaseShape
 TemplateConversionCaseSimulation.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormalDeterminism PCUICNormalComparisonInduction.
Module D := PCUICDeepNormal.



From MetaRocq.SafeChecker Require Import PCUICSafeConversionView PCUICCertifiedHeadComputation
 PCUICCertifiedTypeComputation PCUICCertifiedNormalComputation TemplateConversionWhnfCaseShape.
Module C := TypingCertificates.

Section ProjectionShape.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hNorm : C.DeepNormalizationIn Σ) (hInj : Property1 Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ).
Lemma template_projection_scrutinee_shape {Γ p u pars s c T source_sort}
 (typed : typing Σ Γ (tProj p u pars s c) T)
 (sorted : typing Σ Γ T (tSort source_sort)) (nonproof : Sort.is_sprop source_sort = false)
 (normal_c : D.whnf Σ Γ c) :
 ∥ D.whne Σ Γ c ∥ \/
 (∥ ∑ inst args, c = tConstruct p.(proj_ind) 0 inst args ∥ \/
  ∥ ∑ ds idx args, c = mkApps (tCoFix ds idx) args ∥).
Proof.
 destruct (inversion_tProj typed) as [md [id [cd [pd [declared [cu [scrutinee rest]]]]]]].
 pose proof (certified_c := ComputationalCertification.computational_derivation_certification wfΣ hInj normal_c _ scrutinee).
 destruct (@C.deep_type_normalization_in cf Σ hNorm _ _ _ _ typed sorted) as [nT [nt normalized]].
 destruct (certified_deep_normal_head normalized nonproof) as [target [reduction normal]].
 unfold C.whred in reduction. depelim reduction.
 - depelim normal; try head_absurd. depelim normal; try head_absurd.
   left. sq. exact (certified_whne_computation wfΣ hNorm hInj
       (certified_type_computation wfΣ hNorm hInj hComparison) _ _ _ normal scrutinee).
 - match goal with step : C.certified_derivation Σ (C.nj_step _ _ _) |- _ => depelim step end.
   all: try head_absurd.
   + right. right. sq. do 3 eexists. reflexivity.
   + right. left. sq. do 2 eexists. reflexivity.
   + exfalso. exact (PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj certified_c reduction1).
Qed.
End ProjectionShape.

From MetaRocq.SafeChecker Require Import TemplateConversionProjectionRelevance
 TemplateConversionWhnfSimulation.
Section ProjectionWhnfStep.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 (hNorm : C.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (universes : template_universe_comparison) (n : nat).
Local Abbreviation head := (template_whnf declarations universes n).
Hypothesis strong_heads : forall Γ t A s raw, typing Σ Γ t A -> typing Σ Γ A (tSort s) ->
 Sort.is_sprop s = false -> head (trans_local Γ) (trans t) = Some raw ->
 ∥ template_whnf_origin Σ Γ t A raw ∥.

Theorem template_projection_whnf_origin_step {Γ p u pars s c T source_sort raw}
 (typed : typing Σ Γ (tProj p u pars s c) T)
 (sorted : typing Σ Γ T (tSort source_sort)) (nonproof : Sort.is_sprop source_sort = false)
 (read : template_whnf declarations universes (S n) (trans_local Γ)
   (trans (tProj p u pars s c)) = Some raw) :
 ∥ template_whnf_origin Σ Γ (tProj p u pars s c) T raw ∥.
Proof.
 destruct (inversion_tProj typed) as [md [id [cd [pd [declared [cu [scrutinee rest]]]]]]].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) scrutinee) as [old_sort sortedI].
 pose proof (canonicalI := template_source_head_typing wfΣ sortedI
   (head_Ind Σ Γ p.(proj_ind) u pars md id (proj1 (proj1 declared)))).
 pose proof (relevantI := template_relevant_projection_scrutinee wfΣ hNorm hInj typed sorted nonproof declared).
 rw template_whnf_projection_next in read. fold trans in read.
 destruct (head (trans_local Γ) (trans c)) as [rawc|] eqn:read_c; [|discriminate].
 destruct (strong_heads _ _ _ _ _ scrutinee canonicalI relevantI read_c)
   as [[c' [erased [converted normal_c']]]].
 pose proof (scrutinee' := (cumul_typing wfΣ _ Conv _ _ _ converted).2).
 pose proof (congruence := ComputationalSoundness.projection_scrutinee_comparison_sound wfΣ typed
   (fun A atA => conv_retarget (wfΣ := wfΣ) converted atA)).
 pose proof (typed' := (cumul_typing wfΣ _ Conv _ _ _ congruence).2).
 destruct (template_projection_scrutinee_shape wfΣ hNorm hInj hComparison typed' sorted nonproof normal_c')
   as [[neutral]|[[[inst [values source]]]|[[ds [idx [annotations source]]]]]].
 - destruct (AstUtils.decompose_app rawc) as [h args] eqn:decomposed.
   destruct h; try (injection read as <-; sq; exists (tProj p u pars s c'); split;
     [cbn [trans]; now rw erased|split; [exact congruence|apply D.dn_whnf_ne; now apply D.dn_whne_proj]]).
   + assert (source_head : AstUtils.decompose_app (trans c') = (Ast.tConstruct ind idx u0, args)) by (now rw erased).
     destruct (template_trans_constructor_inv wfΣ hInj scrutinee' source_head)
       as [values [shape values_erased]]. subst c'.
     pose proof (absurd := PCUICDeepNormalDeterminism.whne_not_value_former _ _ neutral).
     discriminate absurd.
   + assert (source_head : AstUtils.decompose_app (trans c') = (Ast.tCoFix mfix idx, args)) by (now rw erased).
     destruct (template_trans_cofix_spine_inv c' _ _ _ source_head)
       as [ds [annotations [[shape definitions] arguments]]]. subst c'.
     exfalso. exact (PCUICDeepNormalDeterminism.whne_not_mkApps_cofix _ _ _ _ neutral).
 - subst c'. rw -erased in read.
   change (trans (tConstruct p.(proj_ind) 0 inst values)) with
     (Ast.mkApps (Ast.tConstruct p.(proj_ind) 0 inst) (map trans values)) in read.
   rw (AstUtils.decompose_app_mkApps (Ast.tConstruct p.(proj_ind) 0 inst) _ eq_refl) ReflectEq.eqb_refl nth_error_map in read.
   destruct (nth_error values (p.(proj_npars) + p.(proj_arg))) as [field|] eqn:selected;
     [|discriminate]. cbn [option_map] in read.
   pose proof (step := template_head_contraction_sound wfΣ hInj
     (template_head_constructor_projection Σ Γ p u pars s values inst field selected) typed').
   assert (to_field : cumulSpec0 typing Σ Γ Conv (tProj p u pars s c) field T).
   { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed)|exact congruence|exact step]. }
   exact (template_whnf_origin_continue wfΣ universes n strong_heads typed sorted nonproof to_field read).
 - subst c'. rw -erased trans_mkApps in read.
   change (trans (tCoFix ds idx)) with (Ast.tCoFix (map template_erased_definition ds) idx) in read.
   rw (AstUtils.decompose_app_mkApps (Ast.tCoFix (map template_erased_definition ds) idx) _ eq_refl) trans_unfold_cofix in read.
   destruct (unfold_cofix ds idx) as [[rarg body]|] eqn:unfolded; [|discriminate].
   cbn [option_map] in read. rw -trans_mkApps in read.
   change (head (trans_local Γ) (trans (tProj p u pars s (mkApps body annotations))) = Some raw) in read.
   pose proof (step := ComputationalSoundness.cofix_projection_comparison_sound wfΣ typed' unfolded).
   assert (to_body : cumulSpec0 typing Σ Γ Conv (tProj p u pars s c)
       (tProj p u pars s (mkApps body annotations)) T).
   { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed)|exact congruence|exact step]. }
   exact (template_whnf_origin_continue wfΣ universes n strong_heads typed sorted nonproof to_body read).
Qed.
End ProjectionWhnfStep.
