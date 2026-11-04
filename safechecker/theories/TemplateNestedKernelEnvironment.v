(* Distributed under the terms of the MIT license. *)
(** Public environment checking includes recorded-prefix validation. The core
    stays below typed readers to avoid a cyclic correctness dependency. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
 PCUICUniformParameters PCUICGuardSpecification PCUICPrimitiveFree
 PCUICPositivityDefault PCUICComparisonPositivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Export TemplateNestedKernelCore.
From MetaRocq.SafeChecker Require Import TemplateDeclarationUniformityKernel
 TemplateDeclarationUniformityEnvironment TemplateGuardSpecification TemplateDirectCheck
 TemplateDirectKernelCore TemplateNestedInductiveCheck TemplateNestedPositivityLinks.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition run_template_nested_kernel_environment {tgc:TemplateGuardChecker} sprop raw :=
 with_declaration_uniformity(nested_kernel_environment sprop template_recursive_guard
   template_nested_positivity_check raw).

Theorem run_template_nested_kernel_environment_uniform_sound {gc:GuardChecker}{tgc:TemplateGuardChecker}
 sprop raw(certificate:direct_kernel_environment_certificate sprop)checked:
 run_template_nested_kernel_environment sprop raw ↦ Some checked ->
 ∥∑ (cf:checker_flags)Σ,
 @wf (uniform_comparison_positivity_criterion(cumulSpec0 typing)) cf gc Σ *
 (trans_global_env Σ=Some checked)∥.
Proof.
 intro execution. destruct certificate as[cf gcc tgco tgob -> assumptions].
 apply with_declaration_uniformity_observed in execution as[computed validated].
 destruct(nested_kernel_environment_sound template_recursive_guard(template_guard_resources assumptions)
   template_nested_positivity_check template_nested_positivity_sound raw checked computed)
 as[[Σ[[formed translated]retro]]].
 destruct(declaration_uniform_validation assumptions _ _ formed translated retro)as[total sound].
 destruct(sound checked validated)as[_ [uniform]]. apply sq. exists cf,Σ. split;assumption.
Qed.

Theorem run_template_nested_kernel_environment_sound {gc:GuardChecker}{tgc:TemplateGuardChecker}
 sprop raw(certificate:direct_kernel_environment_certificate sprop)checked:
 run_template_nested_kernel_environment sprop raw ↦ Some checked ->
 ∥∑ (cf:checker_flags)Σ,@wf _ cf gc Σ*(trans_global_env Σ=Some checked)∥.
Proof.
 intro execution. apply with_declaration_uniformity_observed in execution as[computed validated].
 exact(TemplateNestedKernelCore.run_template_nested_kernel_environment_sound sprop raw certificate checked computed).
Qed.

Theorem run_template_nested_kernel_environment_criterion_sound {gc:GuardChecker}{tgc:TemplateGuardChecker}
 {pc:PositivityCriterion}(accepts:forall cf,@accepts_production_positivity cf gc pc)
 sprop raw(certificate:direct_kernel_environment_certificate sprop)checked:
 run_template_nested_kernel_environment sprop raw ↦ Some checked ->
 ∥∑ (cf:checker_flags)Σ,@wf pc cf gc Σ*(trans_global_env Σ=Some checked)∥.
Proof.
 intro execution. destruct(run_template_nested_kernel_environment_sound sprop raw certificate checked execution)
 as[[cf[Σ[formed translated]]]]. apply sq. exists cf,Σ. split;
 [exact(wf_production_transfer(accepts cf)Σ formed)|exact translated].
Qed.

Definition nested_uniform_environment_domain {gc:GuardChecker}{tgc:TemplateGuardChecker} sprop raw
 (certificate:direct_kernel_environment_certificate sprop)
 (terminates:defined(nested_kernel_environment sprop template_recursive_guard template_nested_positivity_check raw)):
 defined(run_template_nested_kernel_environment sprop raw).
Proof.
 destruct certificate as[cf gcc tgco tgob -> assumptions].
 eapply declaration_uniform_wrapper_domain;[exact assumptions| |exact terminates].
 intros checked execution. exact(nested_kernel_environment_sound template_recursive_guard
   (template_guard_resources assumptions)template_nested_positivity_check template_nested_positivity_sound raw checked execution).
Qed.

Definition check_template_nested_kernel_environment {gc:GuardChecker}{tgc:TemplateGuardChecker}
 sprop raw certificate terminates :=
 value(run_template_nested_kernel_environment sprop raw)
   (nested_uniform_environment_domain sprop raw certificate terminates).

Theorem check_template_nested_kernel_environment_sound {gc:GuardChecker}{tgc:TemplateGuardChecker}
 sprop raw certificate terminates checked:
 check_template_nested_kernel_environment sprop raw certificate terminates=Some checked ->
 ∥∑ (cf:checker_flags)Σ,@wf _ cf gc Σ*(trans_global_env Σ=Some checked)∥.
Proof.
 intro accepted. apply(run_template_nested_kernel_environment_sound sprop raw certificate checked).
 exact(proj2(hasdef_equiv _ _ _)accepted).
Qed.

(** Exact acceptance characterization, including the newly required policy. *)
Theorem run_template_nested_kernel_environment_acceptance {tgc:TemplateGuardChecker} sprop raw checked:
 run_template_nested_kernel_environment sprop raw ↦ Some checked <->
 (nested_kernel_environment sprop template_recursive_guard template_nested_positivity_check raw) ↦ Some checked /\
 validate_declaration_uniformity checked ↦ Some checked.
Proof.
 split;[apply with_declaration_uniformity_observed|].
 intros[computed validated]. eapply hasdef_bind;[exact computed|exact validated].
Qed.
