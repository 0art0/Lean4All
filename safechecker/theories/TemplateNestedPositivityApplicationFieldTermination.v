(* Distributed under the terms of the MIT license. *)
(** Completed production executions for arbitrary finite nesting of the
    higher-order application-field containers. Accessibility is derived, not assumed. Helper
    totality follows from the unchanged kernel contract. This declaration
    class permits supplied lambdas that introduce arbitrarily many wrappers.
    It does not cover arbitrary higher-order parameters or all constructors. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateDirectKernelEnvironment
 TemplateNestedPositivity TemplateNestedPositivityTypedExhaustive
 TemplateNestedPositivityTypedTotalReflection TemplateNestedPositivitySingleFieldComputability
 TemplateNestedPositivityParameterHeads TemplateNestedPositivityApplicationFieldComputability
 TemplateNestedPositivityParameterReduction.
From Stdlib Require Import Relations.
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

Theorem nested_kernel_application_field_wrappers_terminate kn instance arities heads bound rec depth layers fn sa sb A B ind u args
 (descriptors:Forall(nested_application_field_layer declarations)layers)
 (active:existsb(fun h:nested_template_head=>eqb h(ind,u))heads=true):
 exists result,template_nested_typed_exhaustive declarations(nested_positivity_environment_of Σ.1)
   kn instance arities(nt_argument heads bound rec depth
     (trans(nested_application_field_wrappers layers fn sa sb A B(PCUICAst.tInd ind u args)))) ↦ result.
Proof.
 eapply nested_kernel_inspection_terminates;[exact wfΣ|exact hretroW|exact kernel|exact translated| |exact I].
 now apply nested_typed_application_field_recursive_wrappers_accessible.
Qed.

Corollary nested_kernel_application_field_constructor_terminates
 kn instance arities heads bound rec depth layers fn sa sb A B ind u args na result_args
 (descriptors:Forall(nested_application_field_layer declarations)layers)
 (active:existsb(fun h:nested_template_head=>eqb h(ind,u))heads=true):
 exists result,template_nested_typed_exhaustive declarations(nested_positivity_environment_of Σ.1)
   kn instance arities(nt_constructor heads bound rec depth ind u true
     (Ast.tProd na(trans(nested_application_field_wrappers layers fn sa sb A B(PCUICAst.tInd ind u args)))
       (Ast.mkApps(Ast.tInd ind u)result_args))) ↦ result.
Proof.
 eapply nested_kernel_inspection_terminates;
   [exact wfΣ|exact hretroW|exact kernel|exact translated| |exact I].
 apply nested_typed_constructor_product_accessible.
 - now apply nested_typed_application_field_recursive_wrappers_accessible.
 - apply nested_typed_constructor_inductive_accessible.
Qed.
(** This execution theorem accepts an arbitrary supplied function with a
    certified computation to a wrapping lambda. It adds no accessibility or
    abstract function-computability premise. The computation to a suitable
    representative remains explicit; general typed computability is unproved. *)
Theorem nested_kernel_reduced_application_field_terminates
 kn instance arities heads bound rec depth container cu source wrappers fn sa sb A B ind u args
 (descriptor:nested_application_field_container declarations container)
 (descriptors:Forall(fun h=>nested_single_field_container declarations h.1)wrappers)
 (steps:clos_refl_trans _ (nested_parameter_head_step declarations)(trans source)
   (trans(PCUICAst.tLambda fn sa sb A B(nested_single_field_wrappers wrappers(PCUICAst.tRel 0)))))
 (active:existsb(fun h:nested_template_head=>eqb h(ind,u))heads=true):
 exists result,template_nested_typed_exhaustive declarations(nested_positivity_environment_of Σ.1)
   kn instance arities(nt_argument heads bound rec depth
     (Ast.mkApps(Ast.tInd container cu)[trans source;trans(PCUICAst.tInd ind u args)])) ↦ result.
Proof.
 eapply nested_kernel_inspection_terminates;
   [exact wfΣ|exact hretroW|exact kernel|exact translated| |exact I].
 eapply nested_reduced_application_field_accessible;
   [exact descriptor|exact steps| |].
 - now apply nested_wrapping_lambda_computable.
 - intro. now apply nested_typed_argument_active_accessible.
Qed.
End Kernel.
