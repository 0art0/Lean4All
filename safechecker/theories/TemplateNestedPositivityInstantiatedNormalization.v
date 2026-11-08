(* Distributed under the terms of the MIT license. *)
(** Normalize instantiated marker abstractions from typing of their ORIGINAL
    sources and typed actual-parameter substitutions. The marker-containing
    output is never assumed typed. Prop-mode normalization, comparison and
    injectivity are precisely those of the existing kernel contract. This
    controls field computation and source-child traversal, not repeated
    opening of foreign containers. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICNestedPositivity
 PCUICAnnotatedSpine PCUICUnivSubst PCUICSubstitution PCUICSubslet PCUICGuardSpecification PCUICTelescopeWf PCUICAstUtils PCUICGlobalEnv
 PCUICConversionBoundary PCUICCtxInst PCUICAnnotatedSmash PCUICClosed PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.PCUIC.Typing Require Import PCUICUnivSubstitutionTyp PCUICWeakeningTyp PCUICWeakeningEnvTyp.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations TemplateConversionEnvironmentModel
 TemplateNestedPositivityAbstractionTotal TemplateNestedPositivityAbstractionPreservation
 TemplateNestedPositivityAbstractionReflection TemplateNestedPositivityNormalization TemplateNestedPositivityDeclared TemplateNestedPositivity
 PCUICNestedPositivitySourceNormalization PCUICPositivityStaged PCUICNestedPositivitySourceTyping TemplateDirectKernelEnvironment.
From Stdlib Require Import ssreflect ssrbool.
From Partial Require Import Util Partial PFix.
From Equations Require Import Equations.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
Import TemplateConversionTranslation TemplateConversionEnvironment.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Normalization.
Context {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(hInj:Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm:TypingCertificates.DeepNormalizationIn Σ)(hCompare:DeclarativeComparisonInjectivity Σ)
 (prop_mode:use_sprop=false)
 {declarations:Ast.Env.global_declarations}(view:template_environment_view Σ declarations).

Lemma nested_typed_substitution_accessible Γ Γ' Δ σ t T
 (valid:subslet Σ Γ σ Γ')
 (typed:typing Σ (Γ ,,, Γ' ,,, Δ) t T) :
 Acc(nested_abstraction_descent declarations)(trans(subst σ #|Δ| t)).
Proof.
 pose proof(substitution (wfΣ:=wfΣ) valid typed) as instantiated.
 eapply nested_source_accessibility_trans; [exact wfΣ|exact hInj|exact hHeads|exact hNorm|exact view| |exact instantiated].
 exact(nested_typed_prop_source_accessible wfΣ hInj hHeads hNorm hCompare prop_mode _ _ _ instantiated).
Qed.

Theorem nested_substituted_abstraction_accessible owner marker u nrec :
 forall parameters Ξ source output,
 abstract_nested_constructor Σ owner marker u nrec parameters Ξ source output ->
 forall Γ Γ' Δ σ T, Ξ=Γ ,,, Γ' ,,, Δ ->
 subslet Σ Γ σ Γ' -> typing Σ Ξ source T ->
 Acc(nested_abstraction_descent declarations)(trans(subst σ #|Δ| output)).
Proof.
 fix reflect 5. intros parameters Ξ source output abstraction Γ Γ' Δ σ T context_eq valid typed.
 destruct abstraction as [parameters Ξ t absent
 |parameters Ξ args uniform absent
 |parameters Ξ ind inst args outputs foreign fields
 |parameters Ξ na sA sB A B A' B' domain body
 |parameters Ξ na sA sB A B b A' b' domain body
 |parameters Ξ t next output reduction rest
 |parameters Ξ s s' A A' inner].
 - subst Ξ. exact(nested_typed_substitution_accessible _ _ _ _ _ _ valid typed).
 - cbn[subst trans]. apply nested_accessible_inductive.
   apply All_map,All_map,All_skipn.
   eapply All_impl; [exact(nested_inductive_arguments typed)|].
   intros arg [U arg_typed]. subst Ξ.
   exact(nested_typed_substitution_accessible _ _ _ _ _ _ valid arg_typed).
 - cbn[subst trans]. apply nested_accessible_inductive,All_map,All_map.
   pose proof(nested_inductive_arguments typed) as typed_args.
   clear typed. revert typed_args. induction fields as [|arg out args outputs child children ih].
   + constructor.
   + intro typed_args. destruct(nested_all_uncons typed_args) as [[U head] tail].
     constructor; [exact(reflect _ _ _ _ child Γ Γ' Δ σ U context_eq valid head)|exact(ih tail)].
 - cbn[subst trans]. apply nested_accessible_product.
   + exact(reflect _ _ _ _ domain Γ Γ' Δ σ _ context_eq valid
       (unlift_TypUniv(annotated_prod_decl typed))).
   + change(Acc(nested_abstraction_descent declarations)
       (trans(subst σ #|(vass na sA A::Δ)| B'))).
     eapply reflect; [exact body| |exact valid|exact(inversion_Prod_codom typed)].
     now rw context_eq.
 - cbn[subst trans]. destruct(nested_lambda_inputs typed) as [dom_typed body_typed].
   apply nested_accessible_lambda.
   + exact(reflect _ _ _ _ domain Γ Γ' Δ σ _ context_eq valid(unlift_TypUniv dom_typed)).
   + change(Acc(nested_abstraction_descent declarations)
       (trans(subst σ #|(vass na sA A::Δ)| b'))).
     eapply reflect; [exact body| |exact valid|exact body_typed]. now rw context_eq.
 - exact(reflect _ _ _ _ rest Γ Γ' Δ σ T context_eq valid
     (positivity_reduction_typing wfΣ hInj hHeads hNorm _ _ _ reduction _ typed)).
 - cbn[subst trans].
   exact(reflect _ _ _ _ inner Γ Γ' Δ σ _ context_eq valid (PCUICConversionBoundary.inversion_tUp typed).1).
Qed.
End Normalization.

Section Instantiation.
Context {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(source_wf:wf_ext_wk Σ)(hInj:Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (source_normalization:TypingCertificates.DeepNormalizationIn Σ)
 (universes:universes_decl)(v:Instance.t)
 (consistent:consistent_instance_ext (Σ.1,universes) Σ.2 v)
 (target_injectivity:Property1(Σ.1,universes))
 (hNorm:TypingCertificates.DeepNormalizationIn(Σ.1,universes))
 (hCompare:DeclarativeComparisonInjectivity(Σ.1,universes))
 (prop_mode:use_sprop=false)
 {declarations:Ast.Env.global_declarations}(view:template_environment_view (Σ.1,universes) declarations).
Let wfΣ : wf Σ := wf_ext_wk_wf _ source_wf.
Lemma nested_typed_instance_substitution_accessible Γ Γ' Δ σ t T
 (local:wf_local (Σ.1,universes) Γ)
 (valid:subslet (Σ.1,universes) Γ σ (subst_instance v Γ'))
 (typed:typing Σ (Γ' ,,, Δ) t T) :
 Acc(nested_abstraction_descent declarations)(trans(subst σ #|Δ| (subst_instance v t))).
Proof.
 pose proof(typing_subst_instance (wfΣ:=source_wf) consistent typed) as instantiated.
 rw subst_instance_app_ctx in instantiated.
 pose proof(weaken_ctx (Σ:=(Σ.1,universes)) (wfΣ:=wfΣ) Γ local instantiated) as weakened.
 change(typing (Σ.1,universes) ((subst_instance v Δ ++ subst_instance v Γ') ++ Γ)
   (subst_instance v t) (subst_instance v T)) in weakened.
 rw -app_assoc in weakened.
 pose proof(substitution (Σ:=(Σ.1,universes)) (wfΣ:=wfΣ) valid weakened) as applied.
 len in applied.
 eapply (nested_source_accessibility_trans (Σ:=(Σ.1,universes))); [exact wfΣ|exact target_injectivity|exact(comparison_neutral_injectivity hCompare)|exact hNorm|exact view| |exact applied].
 exact(nested_typed_prop_source_accessible (Σ:=(Σ.1,universes)) wfΣ target_injectivity (comparison_neutral_injectivity hCompare)
   hNorm hCompare prop_mode _ _ _ applied).
Qed.
Theorem nested_instantiated_abstraction_accessible owner marker u nrec :
 forall parameters Ξ source output,
 abstract_nested_constructor Σ owner marker u nrec parameters Ξ source output ->
 forall Γ Γ' Δ σ T, Ξ=Γ' ,,, Δ ->
 wf_local (Σ.1,universes) Γ ->
 subslet (Σ.1,universes) Γ σ (subst_instance v Γ') -> typing Σ Ξ source T ->
 Acc(nested_abstraction_descent declarations)(trans(subst σ #|Δ| (subst_instance v output))).
Proof.
 fix reflect 5. intros parameters Ξ source output abstraction Γ Γ' Δ σ T context_eq local valid typed.
 destruct abstraction as [parameters Ξ t absent
 |parameters Ξ args uniform absent
 |parameters Ξ ind inst args outputs foreign fields
 |parameters Ξ na sA sB A B A' B' domain body
 |parameters Ξ na sA sB A B b A' b' domain body
 |parameters Ξ t next output reduction rest
 |parameters Ξ s s' A A' inner].
 - subst Ξ. exact(nested_typed_instance_substitution_accessible _ _ _ _ _ _ local valid typed).
 - cbn[subst trans subst_instance subst_instance_constr]. apply nested_accessible_inductive.
   apply All_map,All_map,All_map,All_skipn.
   eapply All_impl; [exact(nested_inductive_arguments typed)|].
   intros arg [U arg_typed]. subst Ξ.
   exact(nested_typed_instance_substitution_accessible _ _ _ _ _ _ local valid arg_typed).
 - cbn[subst trans subst_instance subst_instance_constr]. apply nested_accessible_inductive,All_map,All_map,All_map.
   pose proof(nested_inductive_arguments typed) as typed_args.
   clear typed. revert typed_args. induction fields as [|arg out args outputs child children ih].
   + constructor.
   + intro typed_args. destruct(nested_all_uncons typed_args) as [[U head] tail].
     constructor; [exact(reflect _ _ _ _ child Γ Γ' Δ σ U context_eq local valid head)|exact(ih tail)].
 - cbn[subst trans subst_instance subst_instance_constr]. apply nested_accessible_product.
   + exact(reflect _ _ _ _ domain Γ Γ' Δ σ _ context_eq local valid
       (unlift_TypUniv(annotated_prod_decl typed))).
   + change(Acc(nested_abstraction_descent declarations)
       (trans(subst σ #|(vass na sA A::Δ)| (subst_instance v B')))).
     eapply reflect; [exact body| |exact local|exact valid|exact(inversion_Prod_codom typed)].
     now rw context_eq.
 - cbn[subst trans subst_instance subst_instance_constr]. destruct(nested_lambda_inputs typed) as [dom_typed body_typed].
   apply nested_accessible_lambda.
   + exact(reflect _ _ _ _ domain Γ Γ' Δ σ _ context_eq local valid(unlift_TypUniv dom_typed)).
   + change(Acc(nested_abstraction_descent declarations)
       (trans(subst σ #|(vass na sA A::Δ)| (subst_instance v b')))).
     eapply reflect; [exact body| |exact local|exact valid|exact body_typed]. now rw context_eq.
 - exact(reflect _ _ _ _ rest Γ Γ' Δ σ T context_eq local valid
     (positivity_reduction_typing wfΣ hInj hHeads source_normalization _ _ _ reduction _ typed)).
 - cbn[subst trans subst_instance subst_instance_constr].
   exact(reflect _ _ _ _ inner Γ Γ' Δ σ _ context_eq local valid (PCUICConversionBoundary.inversion_tUp typed).1).
Qed.
End Instantiation.

Section Declared.
Context {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect}
 {Σ:global_env_ext} (wfΣ:wf Σ) (assumptions:direct_kernel_assumptions)
 (prop_mode:use_sprop=false)
 {declarations:Ast.Env.global_declarations} (view:template_environment_view Σ declarations).

Theorem nested_declared_instantiated_source_accessible name c md body cd marker nrec
 Γ u actual abstracted
 (declared:declared_constructor Σ (mkInd name 0,c) md body cd)
 (consistent:consistent_instance_ext Σ md.(ind_universes) u)
 (local:wf_local Σ Γ)
 (parameters_typed:subslet Σ Γ (List.rev actual) (subst_instance u (smash_context [] md.(ind_params))))
 (abstraction:abstract_nested_constructor Σ (mkInd name 0) marker
   (abstract_ind_instance md) nrec
   (firstn nrec (to_extended_list(smash_context [] md.(ind_params))))
   (smash_context [] md.(ind_params)) (nested_constructor_source name md body cd) abstracted) :
 Acc(nested_abstraction_descent declarations)
   (trans(nested_constructor_instance u actual abstracted)).
Proof.
 destruct Σ as [global universes].
 destruct(kernel_injectivity assumptions (global,md.(ind_universes)) wfΣ) as [source_injectivity].
 destruct(kernel_comparison assumptions (global,md.(ind_universes)) wfΣ) as [source_comparison].
 destruct(kernel_normalization assumptions (global,md.(ind_universes)) wfΣ) as [source_normalization].
 destruct(kernel_injectivity assumptions (global,universes) wfΣ) as [target_injectivity].
 destruct(kernel_normalization assumptions (global,universes) wfΣ) as [normalization].
 destruct(kernel_comparison assumptions (global,universes) wfΣ) as [comparison].
 pose proof(declared_inductive_wf_ext_wk global md name wfΣ (proj1(proj1 declared))) as source_wf.
 destruct(nested_declared_constructor_source_typed (Σ:=(global,universes)) (wfΣ:=wfΣ) name md body cd c declared)
   as [T typed].
 assert(source_abstraction:abstract_nested_constructor (global,md.(ind_universes))
   (mkInd name 0) marker (abstract_ind_instance md) nrec
   (firstn nrec (to_extended_list(smash_context [] md.(ind_params))))
   (smash_context [] md.(ind_params)) (nested_constructor_source name md body cd) abstracted).
 { eapply abstract_nested_constructor_red_impl; [|exact abstraction].
   intros Δ a b reduces. exact(nested_positivity_reduction_universes global universes
     md.(ind_universes) Δ a b reduces). }
 exact(@nested_instantiated_abstraction_accessible cf gc gcc (global,md.(ind_universes))
   source_wf source_injectivity (comparison_neutral_injectivity source_comparison) source_normalization universes u consistent target_injectivity normalization comparison
   prop_mode declarations view (mkInd name 0) marker (abstract_ind_instance md) nrec
   _ _ _ _ source_abstraction Γ (smash_context [] md.(ind_params)) [] (List.rev actual) T
   eq_refl local parameters_typed typed).
Qed.
End Declared.

Section Parameters.
Context {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ).
Lemma nested_typed_inductive_parameters Γ ind u args T md body
 (declared:declared_inductive Σ ind md body)
 (typed:typing Σ Γ (tInd ind u args) T) :
 consistent_instance_ext Σ md.(ind_universes) u *
 subslet Σ Γ (List.rev(firstn md.(ind_npars) args))
   (subst_instance u (smash_context [] md.(ind_params))).
Proof.
 depind typed; try solve[first[eapply IHtyped|eapply IHtyped1|eapply IHtyped2|eapply IHtyped3]; try reflexivity; eassumption].
 - assert(same:mdecl=md /\ idecl=body).
   { pose proof declared as h1.
     match goal with h:declared_inductive _ _ mdecl idecl |- _ => pose proof h as h2 end.
     unshelve eapply declared_inductive_to_gen in h1; tea.
     unshelve eapply declared_inductive_to_gen in h2; tea.
     eapply declared_inductive_inj; eassumption. }
   destruct same as [same_md same_body]. subst mdecl idecl.
   match goal with H:ctx_inst _ _ _ _ |- _ => pose proof H as inst end.
   match goal with H:consistent_instance_ext _ _ _ |- _ => pose proof H as consistent end.
   match goal with H:wf_local _ _ |- _ => pose proof H as local end.
   split; [exact consistent|].
   unfold ind_telescope in inst.
   rw subst_instance_app_ctx /app_context rev_app_distr in inst.
   destruct(ctx_inst_app_inv inst) as [parameters rest]. clear rest.
   rw context_assumptions_rev context_assumptions_subst_instance in parameters.
   rw (onNpars (on_declared_inductive (wfΣ:=wfΣ) declared).1) in parameters.
   rw annotated_smash_instance.
   apply(annotated_subslet_smash (ctx_inst_context_subst parameters)).
   apply ctx_inst_subslet.
   pose proof(conv_boundary_ind_telescope (wfΣ:=wfΣ) local declared consistent).1 as wellformed.
   unfold ind_telescope in wellformed. rw subst_instance_app_ctx app_context_assoc in wellformed.
   exact(All_local_env_app_inv wellformed).1.
Qed.
End Parameters.

Section TypedOpening.
Context {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(assumptions:direct_kernel_assumptions)
 (prop_mode:use_sprop=false)
 {declarations:Ast.Env.global_declarations}(view:template_environment_view Σ declarations).

Theorem nested_typed_opening_field_accessible name c md body cd marker nrec Γ u args T abstracted
 (declared:declared_constructor Σ (mkInd name 0,c) md body cd)
 (typed:typing Σ Γ (tInd (mkInd name 0) u args) T)
 (abstraction:abstract_nested_constructor Σ (mkInd name 0) marker
   (abstract_ind_instance md) nrec
   (firstn nrec (to_extended_list(smash_context [] md.(ind_params))))
   (smash_context [] md.(ind_params)) (nested_constructor_source name md body cd) abstracted) :
 Acc(nested_abstraction_descent declarations)
   (trans(nested_constructor_instance u (firstn md.(ind_npars) args) abstracted)).
Proof.
 destruct(nested_typed_inductive_parameters wfΣ _ _ _ _ _ _ _ (proj1 declared) typed)
   as [consistent parameters].
 eapply nested_declared_instantiated_source_accessible;
   [exact wfΣ|exact assumptions|exact prop_mode|exact view|exact declared|exact consistent|
    exact(typing_wf_local typed)|exact parameters|exact abstraction].
Qed.

Theorem nested_executed_typed_field_accessible kn instance arities
 name c md body cd raw marker nrec Γ u args T output
 (declared:declared_constructor Σ (mkInd name 0,c) md body cd)
 (typed:typing Σ Γ (tInd (mkInd name 0) u args) T)
 (translated:trans_minductive_body name md=Some raw)
 (execution:graph (nested_template_body declarations kn instance arities)
   (nt_abstract (mkInd name 0) marker (abstract_ind_instance md) nrec
     (firstn nrec (map Ast.tRel (List.rev(seq 0 raw.(Ast.Env.ind_npars)))))
     (nested_template_source (mkInd name 0) raw
       (trans_constructor_body name 1 #|md.(ind_params)| (abstract_ind_instance md) cd)))
   (Some output)) :
 Acc(nested_abstraction_descent declarations)
   (Ast.subst0 (List.rev(map trans(firstn md.(ind_npars) args))) (subst_instance u output)).
Proof.
 destruct(kernel_injectivity assumptions (Σ.1,md.(ind_universes)) wfΣ) as [injectivity].
 destruct(kernel_comparison assumptions (Σ.1,md.(ind_universes)) wfΣ) as [comparison].
 destruct(kernel_normalization assumptions (Σ.1,md.(ind_universes)) wfΣ) as [normalization].
 destruct(nested_declared_constructor_instantiation_sound wfΣ declarations
   kn instance arities name md body cd c raw marker nrec u (firstn md.(ind_npars) args) output
   declared translated injectivity (comparison_neutral_injectivity comparison) normalization view execution) as [[abstracted [abstraction erased]]].
 rw -erased. exact(nested_typed_opening_field_accessible name c md body cd marker nrec Γ u args T
   abstracted declared typed abstraction).
Qed.
End TypedOpening.
