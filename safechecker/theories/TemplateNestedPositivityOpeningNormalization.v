From MetaRocq.PCUIC Require Import PCUICNormalComparisonInduction.
(* Distributed under the terms of the MIT license. *)
(** Reuse existing Prop-mode normalization for the computation part of the
    opening/computation split. Typed openings normalize their instantiated
    symbolic fields without typing the outputs. Re-establishing the invariant
    at successive symbolic openings and proving their well-foundedness remain
    obligations; the public kernel contract is unchanged. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICGlobalEnv.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations TemplateConversionEnvironmentModel
 TemplateNestedPositivity TemplateNestedPositivityNormalization TemplateNestedPositivityTotal
 TemplateNestedPositivityOpeningTermination TemplateNestedPositivityPropNormalization
 TemplateNestedPositivityInstantiatedNormalization PCUICNestedPositivitySourceNormalization
 TemplateDirectKernelEnvironment TemplateNestedPositivityAPI TemplateNestedPositivityExhaustiveAPI.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Import TemplateConversionTranslation TemplateConversionEnvironment.
Local Open Scope type_scope.
Section Normalization.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(assumptions:direct_kernel_assumptions)(prop_mode:use_sprop=false)
 {declarations:Ast.Env.global_declarations}(view:template_environment_view Σ declarations).
Lemma nested_typed_computation_accessible kn q Γ t T
 (typed:typing Σ Γ t T)(erased:nested_inspection_term q=trans t):
 Acc(nested_computation_descent declarations kn)q.
Proof.
 apply nested_source_computation_accessible. rw erased.
 destruct(kernel_injectivity assumptions Σ wfΣ)as[injectivity].
 destruct(kernel_normalization assumptions Σ wfΣ)as[normalization].
 destruct(kernel_comparison assumptions Σ wfΣ)as[comparison].
 eapply nested_source_accessibility_trans;[exact wfΣ|exact injectivity|exact(comparison_neutral_injectivity comparison)|exact normalization|exact view| |exact typed].
 exact(nested_typed_prop_source_accessible wfΣ injectivity (comparison_neutral_injectivity comparison) normalization comparison
   prop_mode _ _ _ typed).
Qed.
Lemma nested_typed_opening_computation_accessible kn heads bound depth name c md body cd marker nrec Γ u args T abstracted
 (declared:declared_constructor Σ (mkInd name 0,c) md body cd)
 (typed:typing Σ Γ (tInd(mkInd name 0)u args)T)
 (abstraction:abstract_nested_constructor Σ (mkInd name 0) marker (abstract_ind_instance md) nrec
   (firstn nrec(to_extended_list(smash_context [] md.(ind_params))))
   (smash_context [] md.(ind_params)) (nested_constructor_source name md body cd) abstracted):
 Acc(nested_computation_descent declarations kn)
   (nt_constructor ((marker,u)::heads) bound depth marker u true
     (trans(nested_constructor_instance u (firstn md.(ind_npars)args) abstracted))).
Proof.
 apply nested_source_computation_accessible. cbn[nested_inspection_term].
 eapply nested_typed_opening_field_accessible;
   [exact wfΣ|exact assumptions|exact prop_mode|exact view|exact declared|exact typed|exact abstraction].
Qed.
End Normalization.
Section Block.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(assumptions:direct_kernel_assumptions)(prop_mode:use_sprop=false)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations).
Corollary nested_prop_opening_block_domain kn rawmd
 (conditions:nested_block_opening_conditions declarations kn rawmd):
 defined(TemplateNestedPositivityExhaustive.template_nested_exhaustive_block declarations kn rawmd).
Proof.
 apply nested_exhaustive_block_domain.
 eapply nested_prop_block_certificate;[exact assumptions|exact prop_mode|exact wfΣ|exact translated|].
 now apply nested_opening_block_accessible.
Qed.
End Block.
