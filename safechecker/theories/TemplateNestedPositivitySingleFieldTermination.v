(* Distributed under the terms of the MIT license. *)
(** Completed production executions for arbitrary finite nesting of the
    single-field containers. Accessibility is derived, not assumed. Helper
    totality follows from the unchanged kernel contract. This declaration
    class does not cover general container constructors or higher-order
    parameters. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateDirectKernelEnvironment
 TemplateNestedPositivity TemplateNestedPositivityTypedExhaustive
 TemplateNestedPositivityTypedTotalReflection TemplateNestedPositivitySingleFieldComputability
 TemplateNestedPositivityParameterHeads.
From Partial Require Import Util Partial PFix.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Section Kernel.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ){hretroW:RetroknowledgeWellformed Σ}(kernel:direct_kernel_assumptions)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations).

Theorem nested_kernel_single_field_wrappers_terminate kn instance arities heads bound rec depth containers ind u args
 (descriptors:Forall(fun container=>nested_single_field_container declarations container.1)containers)
 (active:existsb(fun h:nested_template_head=>eqb h(ind,u))heads=true):
 exists result,template_nested_typed_exhaustive declarations(nested_positivity_environment_of Σ.1)
   kn instance arities(nt_argument heads bound rec depth
     (trans(nested_single_field_wrappers containers(PCUICAst.tInd ind u args)))) ↦ result.
Proof.
 eapply nested_kernel_inspection_terminates;[exact wfΣ|exact hretroW|exact kernel|exact translated| |exact I].
 now apply nested_typed_single_field_recursive_wrappers_accessible.
Qed.

Corollary nested_kernel_single_field_constructor_terminates
 kn instance arities heads bound rec depth containers ind u args na result_args
 (descriptors:Forall(fun container=>nested_single_field_container declarations container.1)containers)
 (active:existsb(fun h:nested_template_head=>eqb h(ind,u))heads=true):
 exists result,template_nested_typed_exhaustive declarations(nested_positivity_environment_of Σ.1)
   kn instance arities(nt_constructor heads bound rec depth ind u true
     (Ast.tProd na(trans(nested_single_field_wrappers containers(PCUICAst.tInd ind u args)))
       (Ast.mkApps(Ast.tInd ind u)result_args))) ↦ result.
Proof.
 eapply nested_kernel_inspection_terminates;
   [exact wfΣ|exact hretroW|exact kernel|exact translated| |exact I].
 apply nested_typed_constructor_product_accessible.
 - now apply nested_typed_single_field_recursive_wrappers_accessible.
 - apply nested_typed_constructor_inductive_accessible.
Qed.
End Kernel.
