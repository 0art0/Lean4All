(* Distributed under the terms of the MIT license. *)
(** Public environment checking includes recorded-prefix validation. The core
    stays below typed readers to avoid a cyclic correctness dependency. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
 PCUICUniformParameters PCUICGuardSpecification PCUICPrimitiveFree
 PCUICPositivityDefault PCUICComparisonPositivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Export TemplateDirectKernelCore.
From MetaRocq.SafeChecker Require Import TemplateDeclarationUniformityKernel
 TemplateDeclarationUniformityEnvironment TemplateGuardSpecification TemplateDirectCheck
 TemplateDirectKernelCore TemplateNestedInductiveCheck TemplateNestedPositivityLinks.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition run_template_kernel_environment {tgc:TemplateGuardChecker} sprop raw :=
 with_declaration_uniformity(direct_kernel_environment sprop template_recursive_guard raw).

Lemma direct_uniform_core_sound {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {tgc:TemplateGuardChecker}{tgco:TemplateGuardCoincide}{tgob:TemplateGuardObligations}
 (assumptions:direct_kernel_assumptions) raw checked:
 direct_kernel_environment use_sprop template_recursive_guard raw ↦ Some checked ->
 ∥∑ Σ,(wf Σ*(trans_global_env Σ=Some checked))*retroknowledge_wellformed_env Σ∥.
Proof.
 intro execution.
 destruct(direct_kernel_environment_correct template_recursive_guard (template_guard_resources assumptions)raw)
   as[result[actual sound]].
 pose proof(direct_hasdef_unique _ _ _ actual execution)as same. subst result. exact sound.
Qed.

Definition direct_kernel_environment_domain {gc:GuardChecker}{tgc:TemplateGuardChecker} sprop raw
 (certificate:direct_kernel_environment_certificate sprop):
 defined(run_template_kernel_environment sprop raw).
Proof.
 destruct certificate as[cf gcc tgco tgob -> assumptions].
 eapply declaration_uniform_wrapper_domain;[exact assumptions| |].
 - intros checked execution. exact(direct_uniform_core_sound assumptions raw checked execution).
 - destruct(direct_kernel_environment_correct template_recursive_guard(template_guard_resources assumptions)raw)
     as[result[[domain computed]sound]]. exact domain.
Qed.

Definition check_template_kernel_environment {gc:GuardChecker}{tgc:TemplateGuardChecker} sprop raw certificate :=
 value(run_template_kernel_environment sprop raw)(direct_kernel_environment_domain sprop raw certificate).

Theorem run_template_kernel_environment_uniform_sound {gc:GuardChecker}{tgc:TemplateGuardChecker}
 sprop raw(certificate:direct_kernel_environment_certificate sprop)checked:
 run_template_kernel_environment sprop raw ↦ Some checked ->
 ∥∑ (cf:checker_flags) Σ,
  @wf (uniform_comparison_positivity_criterion(cumulSpec0 typing)) cf gc Σ *
  (trans_global_env Σ=Some checked)∥.
Proof.
 intro execution. destruct certificate as[cf gcc tgco tgob -> assumptions].
 apply with_declaration_uniformity_observed in execution as[computed validated].
 destruct(direct_uniform_core_sound assumptions raw checked computed)as[[Σ[[formed translated]retro]]].
 destruct(declaration_uniform_validation assumptions _ _ formed translated retro)as[total sound].
 destruct(sound checked validated)as[_ [uniform]]. apply sq. exists cf,Σ. split;assumption.
Qed.

Theorem check_template_kernel_environment_sound {gc:GuardChecker}{tgc:TemplateGuardChecker}
 sprop raw certificate checked:
 check_template_kernel_environment sprop raw certificate=Some checked ->
 ∥∑ (cf:checker_flags)Σ,@wf _ cf gc Σ*(trans_global_env Σ=Some checked)∥.
Proof.
 intro accepted. pose proof(proj2(hasdef_equiv _ _ _)accepted)as execution.
 destruct certificate as[cf gcc tgco tgob -> assumptions].
 apply with_declaration_uniformity_observed in execution as[computed validated].
 destruct(direct_uniform_core_sound assumptions raw checked computed)as[[Σ[[formed translated]retro]]].
 destruct(declaration_uniform_validation assumptions _ _ formed translated retro)as[total sound].
 destruct(sound checked validated)as[_ uniform]. apply sq. exists cf,Σ. split;assumption.
Qed.

Theorem check_template_kernel_environment_criterion_sound {gc:GuardChecker}{tgc:TemplateGuardChecker}
 {pc:PositivityCriterion}(accepts:forall cf,@accepts_production_positivity cf gc pc)
 sprop raw certificate checked:
 check_template_kernel_environment sprop raw certificate=Some checked ->
 ∥∑ (cf:checker_flags)Σ,@wf pc cf gc Σ*(trans_global_env Σ=Some checked)∥.
Proof.
 intro accepted. destruct(check_template_kernel_environment_sound sprop raw certificate checked accepted)
 as[[cf[Σ[formed translated]]]]. apply sq. exists cf,Σ. split;
 [exact(wf_production_transfer(accepts cf)Σ formed)|exact translated].
Qed.

(** Exact acceptance characterization, including the newly required policy. *)
Theorem run_template_kernel_environment_acceptance {tgc:TemplateGuardChecker} sprop raw checked:
 run_template_kernel_environment sprop raw ↦ Some checked <->
 (direct_kernel_environment sprop template_recursive_guard raw) ↦ Some checked /\
 validate_declaration_uniformity checked ↦ Some checked.
Proof.
 split;[apply with_declaration_uniformity_observed|].
 intros[computed validated]. eapply hasdef_bind;[exact computed|exact validated].
Qed.
