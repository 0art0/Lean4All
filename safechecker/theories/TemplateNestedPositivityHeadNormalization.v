(* Distributed under the terms of the MIT license. *)
(** Selected head-reduction accessibility from the existing normalization
    certificates, for terms whose type is not in SProp. *)
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICWfUniverses PCUICAnnotatedTypingBoundary.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComplete.
From MetaRocq.SafeChecker Require Import PCUICPositivityTypedReduction TemplateNestedPositivityNormalization TemplateNestedPositivityUniform TemplateNestedPositivity TemplateConversionFoundations TemplateConversionEnvironmentModel.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Module C:=TypingCertificates.
Local Open Scope type_scope.
Import TemplateConversionEnvironment.
Set Default Goal Selector "!".
Section Normalization.
Context {cf:checker_flags} {gc:GuardChecker} {gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(hInj:Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ)(hNorm:C.DeepNormalizationIn Σ).

Lemma positivity_head_chain_accessible Γ : forall t u,
 C.whred Σ Γ t u -> C.whnf Σ Γ u -> forall T, typing Σ Γ t T ->
 Acc(fun next source=>∥ positivity_step Σ Γ source next ∥) t.
Proof.
 fix build 3. intros t u steps head T typed. unfold C.whred in steps. depelim steps.
 - constructor. intros next [step]. exfalso.
   exact(PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj head
     (positivity_step_certified wfΣ hInj hHeads _ _ _ step _ typed)).
 - constructor. intros next [step].
   pose proof(PCUICNormalComplete.weak_head_step_unique wfΣ _ _ _ _ steps1
     (positivity_step_certified wfΣ hInj hHeads _ _ _ step _ typed)) as same.
   subst next. eapply build; [exact steps2|exact head|].
   exact(positivity_step_typing wfΣ hInj hHeads _ _ _ step _ typed).1.
Qed.
Lemma positivity_normal_accessible Γ t n A nA s
 (normal:C.deep_normal Σ Γ t n A nA s)(nonproof:Sort.is_sprop s=false) :
 Acc(fun next source=>∥ positivity_step Σ Γ source next ∥) t.
Proof.
 unfold C.deep_normal in normal. depelim normal; [|discriminate].
 unfold C.deep_red_term in normal2. depelim normal2.
 eapply positivity_head_chain_accessible; eassumption.
Qed.
Theorem positivity_typed_nonproof_accessible Γ t A s
 (typed:typing Σ Γ t A)(sorted:typing Σ Γ A (tSort s))(nonproof:Sort.is_sprop s=false) :
 Acc(fun next source=>∥ positivity_step Σ Γ source next ∥) t.
Proof.
 destruct(@C.deep_type_normalization_in _ _ Σ hNorm _ _ _ _ typed sorted) as [nA [n normal]].
 exact(positivity_normal_accessible _ _ _ _ _ _ normal nonproof).
Qed.

Theorem positivity_typed_prop_accessible (prop_mode:use_sprop=false) Γ t T
 (typed:typing Σ Γ t T) :
 Acc(fun next source=>∥ positivity_step Σ Γ source next ∥) t.
Proof.
 destruct(annotated_typing_boundary (wfΣ:=wfΣ) typed) as [s sorted].
 eapply positivity_typed_nonproof_accessible; [exact typed|exact sorted|].
 pose proof(typing_wf_sort wfΣ sorted) as valid_sort.
 destruct s; cbn in *; congruence.
Qed.

Corollary nested_template_prop_uniform_terminates
 (prop_mode:use_sprop=false)
 {declarations:Ast.Env.global_declarations}(view:template_environment_view Σ declarations)
 kn instance arities Γ args parameters
 (inputs:All(fun t=>∑ T,typing Σ Γ t T) args) :
 exists result, template_nested_positivity declarations kn instance arities
   (nt_uniform(map trans args) parameters) ↦ result.
Proof.
 apply(nested_template_typed_uniform_terminates wfΣ hInj hHeads view kn instance arities Γ args parameters).
 eapply All_impl; [exact inputs|]. intros t [T typed]. split.
 - exists T. exact typed.
 - exact(positivity_typed_prop_accessible prop_mode _ _ _ typed).
Qed.
End Normalization.
