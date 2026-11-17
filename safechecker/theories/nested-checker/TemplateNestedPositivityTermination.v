From MetaRocq.Template Require Import TemplateSyntaxSharing.
(* Distributed under the terms of the MIT license. *)

(** * TemplateNestedPositivityOpeningTermination *)

(** Separate computation within fields from repeated container opening.
    An opening frontier consists of any finite sequence of non-opening calls
    followed by one opening. The accessibility split is an equivalence for the
    existing inspection relation; it neither strengthens its obligations nor
    claims universal termination of well-typed inputs. Computation accessibility
    follows from the existing source-normalization results. The opening measure
    is the boundary bound each request carries: the checker opens a container
    only below the bound of the enclosing opening. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateNestedPositivitySoundness TemplateNestedPositivityChecker.
From MetaRocq.Utils Require Import PartialFixpoint.
From MetaRocq.SafeChecker Require Import TemplateIndCheck TemplateDirectPositivity TemplateNestedPositivityChecker TemplateNestedPositivitySoundness.
From MetaRocq.Utils Require Import PartialFixpoint.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool Program.Equality Relations Operators_Properties
 Wellfounded.Inclusion Wellfounded.Inverse_Image Wellfounded.Transitive_Closure Relation_Operators.
From MetaRocq.Common Require config.
From MetaRocq.PCUIC Require PCUICAst PCUICTyping PCUICNestedPositivity PCUICAnnotatedSpine PCUICUnivSubst PCUICSubstitution PCUICSubslet PCUICGuardSpecification PCUICTelescopeWf PCUICAstUtils PCUICGlobalEnv PCUICConversionBoundary PCUICCtxInst PCUICAnnotatedSmash PCUICClosed PCUICWfUniverses PCUICPositivityDefault PCUICWeakeningTyp PCUICUnivSubstitutionTyp PCUICSigmaCalculus PCUICClosedTyp PCUICWeakeningEnvTyp PCUICNormalComparisonInduction PCUICWeakeningEnv PCUICNormalInjectivity PCUICCaseInstantiation PCUICPositivityReduction PCUICPrimitiveFree PCUICLiftSubst PCUICInduction.
From MetaRocq.PCUIC.Conversion Require PCUICUnivSubstitutionConv PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.PCUIC.Typing Require PCUICUnivSubstitutionTyp PCUICWeakeningTyp PCUICWeakeningEnvTyp PCUICClosedTyp.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversionFoundations TemplateConversionEnvironmentModel TemplateNestedPositivityReflection PCUICNestedPositivityNormalization PCUICNestedPositivitySpec TemplateDirectInductiveCorrectness PCUICNestedPositivityAbstraction TemplateConversionSimulations PCUICNestedPositivityTransport TemplateDirectConstructorCheck TemplateConstructorReadback TemplateDirectPositivity TemplateNestedPositivityCompleteness TemplateBlockReadback TemplateNestedPositivityTypedChecker TemplateConversionTwoContexts TemplateDirectConversionModel PCUICNestedPositivitySyntax.
From Equations Require Equations.
From Stdlib Require Lia.
From Equations.Prop Require DepElim.
Local Open Scope type_scope.
Set Default Goal Selector "!".

#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Definition nested_inspection_term q : Ast.term :=
 match q with
 | nt_argument _ _ _ _ t | nt_constructor _ _ _ _ _ _ _ t => t
 | _ => Ast.tRel 0 end.
Definition nested_opens_container child parent : bool :=
 match parent,child with
 | nt_argument _ _ _ _ _,nt_constructor _ _ _ _ _ _ _ _ => true
 | _,_ => false end.
Definition nested_computation_descent declarations kn child parent : Prop :=
 nested_inspection_descent declarations kn child parent /\
 nested_opens_container child parent=false.

Lemma nested_path_accessible {A}(R:A->A->Prop) x y :
 clos_refl_trans A R x y -> Acc R y -> Acc R x.
Proof.
 intro path. induction path;intro normal.
 - eapply Acc_inv; eassumption.
 - exact normal.
 - now apply IHpath1,IHpath2.
Qed.

(** The bound a request carries; requests outside inspection carry none. *)
Definition nested_request_bound q : nested_bound :=
 match q with
 | nt_argument _ bound _ _ _ | nt_constructor _ bound _ _ _ _ _ _ => bound
 | _ => None end.

(** * TemplateNestedPositivityInstantiatedNormalization *)

(** Normalize instantiated marker abstractions from typing of their ORIGINAL
    sources and typed actual-parameter substitutions. The marker-containing
    output is never assumed typed. Prop-mode normalization, comparison and
    injectivity are precisely those of the existing kernel contract. This
    controls field computation and source-child traversal, not repeated
    opening of foreign containers. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplateOccurrence.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateDirectPositivity TemplateNestedPositivityChecker PartialFixpoint.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping PCUICNestedPositivity PCUICAnnotatedSpine PCUICUnivSubst PCUICSubstitution PCUICSubslet PCUICGuardSpecification PCUICTelescopeWf PCUICAstUtils PCUICGlobalEnv PCUICConversionBoundary PCUICCtxInst PCUICAnnotatedSmash PCUICClosed PCUICWfUniverses.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICUnivSubstitutionConv PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICUnivSubstitutionTyp PCUICWeakeningTyp PCUICWeakeningEnvTyp.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversionFoundations TemplateConversionEnvironmentModel TemplateNestedPositivityReflection TemplateNestedPositivityChecker PCUICNestedPositivityNormalization PCUICNestedPositivitySpec TemplateDirectInductiveCorrectness.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateNestedPositivityChecker.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Equations.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversionTranslation TemplateConversionEnvironment.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Normalization.
Context {cf:checker_flags} {gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(hInj:DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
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
 |parameters Ξ s s' A A' inner |
 parameters Ξ upT ups upf upf' inner].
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
 - cbn[subst trans].
   exact(reflect _ _ _ _ inner Γ Γ' Δ σ _ context_eq valid (nested_typed_upA_body typed)).
Qed.
End Normalization.

Section Instantiation.
Context {cf:checker_flags} {gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(source_wf:wf_ext_wk Σ)(hInj:DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (source_normalization:TypingCertificates.DeepNormalizationIn Σ)
 (universes:universes_decl)(v:Instance.t)
 (consistent:consistent_instance_ext (Σ.1,universes) Σ.2 v)
 (target_injectivity:DeepTypeCtorInjStatement(Σ.1,universes))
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
 |parameters Ξ s s' A A' inner |
 parameters Ξ upT ups upf upf' inner].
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
 - cbn[subst trans subst_instance subst_instance_constr].
   exact(reflect _ _ _ _ inner Γ Γ' Δ σ _ context_eq local valid (nested_typed_upA_body typed)).
Qed.
End Instantiation.

Section Declared.
Context {cf:checker_flags} {gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc:GuardCheckerCorrect}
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
 exact(@nested_instantiated_abstraction_accessible cf gc pc pst gcc (global,md.(ind_universes))
   source_wf source_injectivity (comparison_neutral_injectivity source_comparison) source_normalization universes u consistent target_injectivity normalization comparison
   prop_mode declarations view (mkInd name 0) marker (abstract_ind_instance md) nrec
   _ _ _ _ source_abstraction Γ (smash_context [] md.(ind_params)) [] (List.rev actual) T
   eq_refl local parameters_typed typed).
Qed.
End Declared.

Section Parameters.
Context {cf:checker_flags} {gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc:GuardCheckerCorrect}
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
Context {cf:checker_flags} {gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc:GuardCheckerCorrect}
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

End TypedOpening.

(** * TemplateNestedPositivityOpeningRestoration *)

(** Opening a declared container preserves a typed computational representative
    through any older restoration stack, up to lift erasure. Actual arguments may contain older
    markers, and the input representative's annotation caches may differ.
    The new symbolic field is never assigned a typing judgment. Its restored
    representative is typed in either sort mode. Existing Prop-mode kernel resources yield
    hereditary source accessibility. This establishes the invariant at one
    opening, not a well-founded order on repeated openings. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICSubslet PCUICSubstitution PCUICWeakeningTyp PCUICUnivSubstitutionTyp PCUICGlobalEnv PCUICSigmaCalculus PCUICClosedTyp.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICUnivSubstitutionConv PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICNestedPositivityAbstraction PCUICNestedPositivityNormalization PCUICNestedPositivitySpec TemplateNestedPositivityReflection TemplateDirectInductiveCorrectness.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICWeakeningEnvTyp.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICNestedPositivitySyntax.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICLiftSubst PCUICInduction.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Lemma nested_restore_marker_fresh_instance_erasure marker owner parameters u actual t
 (free:no_ind_occ marker.(inductive_mind)t):
 lift_erasure(nested_restore_marker marker owner parameters(nested_constructor_instance u actual t))
  (nested_constructor_instance u(map(nested_restore_marker marker owner parameters)actual)t).
Proof.
 unfold nested_constructor_instance.
 pose proof(nested_restore_marker_substitution_erasure marker owner(subst_instance u t)
   (List.rev actual)0 parameters)as erased.
 rw map_lift0 in erased. cbn in erased.
 rw (nested_restore_marker_absent marker owner(subst_instance u t))in erased;
 [now rw no_ind_occ_subst_instance|].
 first[exact erased|rw map_rev in erased;exact erased|rw -map_rev;exact erased].
Qed.
Theorem nested_restore_markers_fresh_instance_erasure entries u actual t
 (free:All(fun entry=>no_ind_occ entry.(restoration_marker_head).(inductive_mind)t)entries):
 lift_erasure(nested_restore_markers entries(nested_constructor_instance u actual t))
  (nested_constructor_instance u(map(nested_restore_markers entries)actual)t).
Proof.
 induction free.
 - cbn[nested_restore_markers]. rw map_id. apply lift_erasure_refl.
 - cbn[nested_restore_markers].
   eapply lift_erasure_trans;[eapply nested_restore_marker_erasure;exact IHfree|].
   eapply lift_erasure_trans;[apply nested_restore_marker_fresh_instance_erasure;exact p|].
   unfold nested_constructor_instance. rw map_map. apply lift_erasure_refl.
Qed.
(** Restoration entries under the abstract nonuniform parameters of an
    opening: omitted parameters are lifted over the new binders. *)
Definition nested_lift_entries k (entries:list nested_restoration_entry) :=
 map(fun entry=>{|restoration_marker_head:=entry.(restoration_marker_head);
   restoration_owner_head:=entry.(restoration_owner_head);
   restoration_omitted_parameters:=map(lift0 k)entry.(restoration_omitted_parameters)|})entries.
Lemma nested_restore_markers_tRel entries i:nested_restore_markers entries(tRel i)=tRel i.
Proof. unfold nested_restore_markers. induction entries as[|entry entries ih];cbn;[reflexivity|]. now rw ih. Qed.
Lemma nested_restore_markers_lift0 k entries t:
 nested_restore_markers(nested_lift_entries k entries)(lift0 k t)=lift0 k(nested_restore_markers entries t).
Proof.
 unfold nested_restore_markers. induction entries as[|entry entries ih];cbn;[reflexivity|]. rw ih. apply nested_restore_marker_lift.
Qed.
Lemma nested_restore_markers_open entries md nrec actual:
 map(nested_restore_markers(nested_lift_entries(md.(ind_npars)-nrec)entries))(nested_open_arguments md nrec actual)=
 nested_open_arguments md nrec(map(nested_restore_markers entries)actual).
Proof.
 unfold nested_open_arguments. rw map_app !map_map firstn_map map_map. f_equal;apply map_ext=>t.
 - apply nested_restore_markers_lift0.
 - apply nested_restore_markers_tRel.
Qed.
Lemma nested_lift_entries_fresh {Σ:global_env} k entries:
 All(fun entry=>lookup_env Σ entry.(restoration_marker_head).(inductive_mind)=None)entries ->
 All(fun entry=>lookup_env Σ entry.(restoration_marker_head).(inductive_mind)=None)(nested_lift_entries k entries).
Proof. induction 1;cbn;constructor;assumption. Qed.

Section Opening.
Context {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(source_wf:wf_ext_wk Σ)(injectivity:DeepTypeCtorInjStatement Σ)(source_comparison:DeclarativeComparisonInjectivity Σ)
 (source_norm:TypingCertificates.DeepNormalizationIn Σ)
 (universes:universes_decl)(instance:Instance.t)
 (consistent:consistent_instance_ext (Σ.1,universes)Σ.2 instance).
Let target := (Σ.1,universes).
Let wfΣ : wf Σ := wf_ext_wk_wf _ source_wf.
Let neutral_heads : DeclarativeNeutralInjectivity Σ := comparison_neutral_injectivity source_comparison.
Lemma nested_restoration_instantiated_typing Γ parameters actual t T
 (local:wf_local target Γ)
 (valid:subslet target Γ(List.rev actual)(subst_instance instance parameters))
 (typed:typing Σ parameters t T):
 typing target Γ(nested_constructor_instance instance actual t)(nested_constructor_instance instance actual T).
Proof.
 pose proof(typing_subst_instance (wfΣ:=source_wf)consistent typed)as instantiated.
 pose proof(weaken_ctx (Σ:=target)(wfΣ:=wfΣ)Γ local instantiated)as weakened.
 exact(substitution (Σ:=target)(wfΣ:=wfΣ)(Δ:=[])valid weakened).
Qed.
Theorem nested_opening_restored_representative_from_typing entries owner marker nrec parameters Γ actual restored_actual output T
 (older:All(fun entry=>lookup_env Σ entry.(restoration_marker_head).(inductive_mind)=None)entries)
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (count:#|actual|=context_assumptions parameters)
 (marker_free:All(no_ind_occ marker.(inductive_mind))actual)
 (restored:typing Σ(smash_context [] parameters)
   (nested_restore_marker marker owner(firstn nrec(to_extended_list(smash_context [] parameters)))output)T)
 (same_actual:All2 lift_erasure(map(nested_restore_markers entries)actual)restored_actual)
 (local:wf_local target Γ)
 (valid:subslet target Γ(List.rev restored_actual)
    (subst_instance instance(smash_context [] parameters))):
 ∑ representative,typing target Γ representative (nested_constructor_instance instance restored_actual T) *
 lift_erasure(nested_restore_markers entries
   (nested_restore_marker marker owner(firstn nrec actual)(nested_constructor_instance instance actual output)))
  representative.
Proof.
 exists(nested_constructor_instance instance restored_actual
   (nested_restore_marker marker owner(firstn nrec(to_extended_list(smash_context [] parameters)))output)).
 split.
 - eapply nested_restoration_instantiated_typing;eassumption.
 - rw(nested_restore_marker_actual_instance marker owner parameters output instance actual nrec count marker_free).
   assert(free:All(fun entry=>no_ind_occ entry.(restoration_marker_head).(inductive_mind)
     (nested_restore_marker marker owner(firstn nrec(to_extended_list(smash_context [] parameters)))output))entries).
   { eapply All_impl;[exact older|]. intros entry missing.
     eapply typing_undeclared_inductive_absent;[exact wfΣ|exact missing|exact restored]. }
   eapply lift_erasure_trans;[exact(nested_restore_markers_fresh_instance_erasure entries instance actual _ free)|].
   unfold nested_constructor_instance. apply lift_erasure_subst;[|apply lift_erasure_refl].
   now apply All2_rev.
Qed.
Theorem nested_opening_restored_representative_at entries owner marker owner_instance nrec parameters Γ actual restored_actual source output T
 (older:All(fun entry=>lookup_env Σ entry.(restoration_marker_head).(inductive_mind)=None)entries)
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (count:#|actual|=context_assumptions parameters)
 (marker_free:All(no_ind_occ marker.(inductive_mind))actual)
 (abstraction:abstract_nested_constructor Σ owner marker owner_instance nrec
    (firstn nrec(to_extended_list(smash_context [] parameters)))
    (smash_context [] parameters)source output)
 (param_instance:nested_parameter_instance (Σ:=Σ) owner owner_instance(smash_context [] parameters)
    (firstn nrec(to_extended_list(smash_context [] parameters))))
 (typed:typing Σ(smash_context [] parameters)source T)
 (same_actual:All2 lift_erasure(map(nested_restore_markers entries)actual)restored_actual)
 (local:wf_local target Γ)
 (valid:subslet target Γ(List.rev restored_actual)
    (subst_instance instance(smash_context [] parameters))):
 ∑ representative,typing target Γ representative (nested_constructor_instance instance restored_actual T) *
 lift_erasure(nested_restore_markers entries
   (nested_restore_marker marker owner(firstn nrec actual)(nested_constructor_instance instance actual output)))
  representative.
Proof.
 eapply nested_opening_restored_representative_from_typing;try eassumption.
 eapply nested_fresh_abstraction_restoration_typing;[exact wfΣ|exact injectivity|exact neutral_heads|exact source_norm|exact source_comparison|exact fresh|exact abstraction|exact param_instance|exact typed].
Qed.
Theorem nested_typed_opening_restored_representative_at entries owner marker owner_instance nrec parameters Γ actual restored_actual source output T
 (older:All(fun entry=>lookup_env Σ entry.(restoration_marker_head).(inductive_mind)=None)entries)
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (count:#|actual|=context_assumptions parameters)
 (marker_free:All(no_ind_occ marker.(inductive_mind))actual)
 (abstraction:typed_abstract_nested_constructor Σ owner marker owner_instance nrec
    (firstn nrec(to_extended_list(smash_context [] parameters)))
    (smash_context [] parameters)source output)
 (typed:typing Σ(smash_context [] parameters)source T)
 (same_actual:All2 lift_erasure(map(nested_restore_markers entries)actual)restored_actual)
 (local:wf_local target Γ)
 (valid:subslet target Γ(List.rev restored_actual)
    (subst_instance instance(smash_context [] parameters))):
 ∑ representative,typing target Γ representative (nested_constructor_instance instance restored_actual T) *
 lift_erasure(nested_restore_markers entries
   (nested_restore_marker marker owner(firstn nrec actual)(nested_constructor_instance instance actual output)))
  representative.
Proof.
 eapply nested_opening_restored_representative_from_typing;try eassumption.
 eapply nested_fresh_typed_abstraction_restoration_typing;[exact wfΣ|exact injectivity|exact neutral_heads|exact source_norm|exact source_comparison|exact fresh|exact abstraction|exact typed].
Qed.
Theorem nested_opening_restored_representative entries owner marker owner_instance nrec parameters Γ actual restored_actual source output T
 (older:All(fun entry=>lookup_env Σ entry.(restoration_marker_head).(inductive_mind)=None)entries)
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (count:#|actual|=context_assumptions parameters)
 (marker_free:All(no_ind_occ marker.(inductive_mind))actual)
 (abstraction:abstract_nested_constructor Σ owner marker owner_instance nrec
    (firstn nrec(to_extended_list(smash_context [] parameters)))
    (smash_context [] parameters)source output)
 (param_instance:nested_parameter_instance (Σ:=Σ) owner owner_instance(smash_context [] parameters)
    (firstn nrec(to_extended_list(smash_context [] parameters))))
 (typed:typing Σ(smash_context [] parameters)source T)
 (same_actual:All2 lift_erasure(map(nested_restore_markers entries)actual)restored_actual)
 (local:wf_local target Γ)
 (valid:subslet target Γ(List.rev restored_actual)
    (subst_instance instance(smash_context [] parameters))):
 ∑ representative U,typing target Γ representative U *
 lift_erasure(nested_restore_markers entries
   (nested_restore_marker marker owner(firstn nrec actual)(nested_constructor_instance instance actual output)))
  representative.
Proof.
 destruct(nested_opening_restored_representative_at entries owner marker owner_instance nrec parameters Γ actual restored_actual
   source output T older fresh count marker_free abstraction param_instance typed same_actual local valid)as[representative[typed' same]].
 exists representative,(nested_constructor_instance instance restored_actual T). now split.
Qed.
Lemma nested_open_restoration_instantiated_typing md nrec Γ actual t T
 (bounded:nrec<=md.(ind_npars))(npars:md.(ind_npars)=context_assumptions md.(ind_params))
 (local:wf_local target Γ)
 (valid:subslet target Γ(List.rev actual)(subst_instance instance(smash_context [] md.(ind_params))))
 (typed:typing Σ(smash_context [] md.(ind_params))t T):
 typing target(Γ,,,nested_open_context instance md nrec actual)
   (nested_constructor_instance instance(nested_open_arguments md nrec actual)t)
   (nested_constructor_instance instance(nested_open_arguments md nrec actual)T).
Proof.
 set(P:=subst_instance instance(smash_context [] md.(ind_params))) in valid.
 set(k:=md.(ind_npars)-nrec).
 have lenP:#|P|=md.(ind_npars) by rw /P subst_instance_length smash_context_length npars.
 have count:#|actual|=md.(ind_npars).
 { pose proof(subslet_length valid)as l. rw List.length_rev in l. lia. }
 pose proof(typing_subst_instance (wfΣ:=source_wf)consistent typed)as instantiated.
 pose proof(weaken_ctx (Σ:=target)(wfΣ:=wfΣ)Γ local instantiated)as weakened.
 fold P in weakened.
 assert(shape:P=skipn k P,,,firstn k P) by (unfold app_context; symmetry; apply firstn_skipn).
 rw shape app_context_assoc in weakened. rw shape in valid.
 destruct(subslet_app_inv valid)as[prefix _].
 have lk:#|firstn k P|=k by rw length_firstn; lia.
 rw lk (PCUICCtxInst.skipn_rev_firstn actual k) in prefix; [lia|].
 have nk:#|actual| - k=nrec by lia. rw nk in prefix.
 pose proof(PCUICSubstitution.substitution (Σ:=target)(wfΣ:=wfΣ)(Δ:=firstn k P) prefix weakened)as sub.
 rw lk in sub.
 pose proof(PCUICClosedTyp.subject_closed (Σ:=target) (wfΣ:=wfΣ) instantiated)as tc.
 pose proof(PCUICClosedTyp.type_closed (Σ:=target) (wfΣ:=wfΣ) instantiated)as Tc.
 rw subst_instance_length smash_context_length -npars in tc Tc.
 unfold nested_constructor_instance.
 rw !nested_open_arguments_subst; try lia; try assumption.
 unfold nested_open_context. fold k.
 enough(e:firstn k P=(firstn k (smash_context [] (ind_params md)))@[instance]) by (rw -e; exact sub).
 rw /P. unfold subst_instance, subst_instance_context, map_context. now rw firstn_map.
Qed.
(* MERGE-CHECK: theirs' opening theorem ported from annotation_skeleton equality to ours' lift_erasure invariant; also passes source_norm to the restoration corollary *)
Theorem nested_typed_open_restored_representative_at entries owner marker owner_instance nrec md Γ actual restored_actual source output T
 (older:All(fun entry=>lookup_env Σ entry.(restoration_marker_head).(inductive_mind)=None)entries)
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (bounded:nrec<=md.(ind_npars))(npars:md.(ind_npars)=context_assumptions md.(ind_params))
 (count:#|actual|=context_assumptions md.(ind_params))
 (marker_free:All(no_ind_occ marker.(inductive_mind))actual)
 (abstraction:typed_abstract_nested_constructor Σ owner marker owner_instance nrec
    (firstn nrec(to_extended_list(smash_context [] md.(ind_params))))
    (smash_context [] md.(ind_params))source output)
 (typed:typing Σ(smash_context [] md.(ind_params))source T)
 (same_actual:All2 lift_erasure(map(nested_restore_markers entries)actual)restored_actual)
 (local:wf_local target Γ)
 (valid:subslet target Γ(List.rev restored_actual)
    (subst_instance instance(smash_context [] md.(ind_params)))):
 ∑ representative,typing target(Γ,,,nested_open_context instance md nrec restored_actual)representative
   (nested_constructor_instance instance(nested_open_arguments md nrec restored_actual)T) *
 lift_erasure(nested_restore_markers(nested_lift_entries(md.(ind_npars)-nrec)entries)
   (nested_restore_marker marker owner(firstn nrec(nested_open_arguments md nrec actual))
     (nested_constructor_instance instance(nested_open_arguments md nrec actual)output)))
  representative.
Proof.
 assert(restored:typing Σ(smash_context [] md.(ind_params))(nested_restore_marker marker owner(firstn nrec(to_extended_list(smash_context [] md.(ind_params))))output)T).
 { eapply nested_fresh_typed_abstraction_restoration_typing;[exact wfΣ|exact injectivity|exact neutral_heads|exact source_norm|exact source_comparison|exact fresh|exact abstraction|exact typed]. }
 have open_count:#|nested_open_arguments md nrec actual|=context_assumptions md.(ind_params).
 { rw nested_open_arguments_length; lia. }
 have open_free:All(no_ind_occ marker.(inductive_mind))(nested_open_arguments md nrec actual).
 { unfold nested_open_arguments. apply All_app_inv.
   - apply All_map. apply (All_firstn (n:=nrec)) in marker_free. eapply All_impl;[exact marker_free|].
     intros t0 h. cbn. now rw no_ind_occ_lift.
   - apply All_map. apply Forall_All, Forall_forall. intros. reflexivity. }
 exists(nested_constructor_instance instance(nested_open_arguments md nrec restored_actual)
   (nested_restore_marker marker owner(firstn nrec(to_extended_list(smash_context [] md.(ind_params))))output)).
 split.
 - eapply nested_open_restoration_instantiated_typing;eassumption.
 - rw(nested_restore_marker_actual_instance marker owner md.(ind_params) output instance _ nrec open_count open_free).
   assert(free:All(fun entry=>no_ind_occ entry.(restoration_marker_head).(inductive_mind)
     (nested_restore_marker marker owner(firstn nrec(to_extended_list(smash_context [] md.(ind_params))))output))
     (nested_lift_entries(md.(ind_npars)-nrec)entries)).
   { eapply All_impl;[exact(nested_lift_entries_fresh _ _ older)|]. intros entry missing.
     eapply typing_undeclared_inductive_absent;[exact wfΣ|exact missing|exact restored]. }
   eapply lift_erasure_trans;[exact(nested_restore_markers_fresh_instance_erasure _ instance _ _ free)|].
   rw nested_restore_markers_open.
   unfold nested_constructor_instance. apply lift_erasure_subst;[|apply lift_erasure_refl].
   apply All2_rev. apply nested_open_arguments_erasure. now apply All2_firstn.
Qed.
Context(target_injectivity:DeepTypeCtorInjStatement target)(normalization:TypingCertificates.DeepNormalizationIn target)
 (comparison:DeclarativeComparisonInjectivity target)(prop_mode:use_sprop=false).
Theorem nested_opening_symbolic_source_accessible entries owner marker owner_instance nrec parameters Γ actual restored_actual source output T
 (older:All(fun entry=>lookup_env Σ entry.(restoration_marker_head).(inductive_mind)=None)entries)
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (count:#|actual|=context_assumptions parameters)
 (marker_free:All(no_ind_occ marker.(inductive_mind))actual)
 (abstraction:abstract_nested_constructor Σ owner marker owner_instance nrec
    (firstn nrec(to_extended_list(smash_context [] parameters)))
    (smash_context [] parameters)source output)
 (param_instance:nested_parameter_instance (Σ:=Σ) owner owner_instance(smash_context [] parameters)
    (firstn nrec(to_extended_list(smash_context [] parameters))))
 (typed:typing Σ(smash_context [] parameters)source T)
 (same_actual:All2 lift_erasure(map(nested_restore_markers entries)actual)restored_actual)
 (local:wf_local target Γ)
 (valid:subslet target Γ(List.rev restored_actual)
    (subst_instance instance(smash_context [] parameters))):
 Acc(nested_source_descent target)(Γ,nested_constructor_instance instance actual output).
Proof.
 destruct(nested_opening_restored_representative entries owner marker owner_instance nrec parameters Γ actual restored_actual
    source output T older fresh count marker_free abstraction param_instance typed same_actual local valid)
  as[representative[U[well_typed same]]].
 eapply nested_restoration_accessibility with(marker:=marker)(owner:=owner)(parameters:=firstn nrec actual);
 [exact wfΣ|exact fresh|].
 eapply nested_restorations_accessibility with(entries:=entries);[exact wfΣ|exact older|].
 eapply nested_source_accessibility_erasure;[|exact same].
 exact(nested_typed_prop_source_accessible (Σ:=target) wfΣ target_injectivity (comparison_neutral_injectivity comparison) normalization comparison prop_mode _ _ _ well_typed).
Qed.
End Opening.
Section DeclaredOpening.
Context {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(assumptions:direct_kernel_assumptions).
Lemma nested_declared_restoration_heads entries ind md body
 (declared:declared_inductive Σ ind md body)
 (fresh:All(fun entry=>lookup_env Σ entry.(restoration_marker_head).(inductive_mind)=None)entries):
 All(fun entry=>ind<>entry.(restoration_marker_head))entries.
Proof.
 destruct(declared_inductive_to_gen (wfΣ:=wfΣ)declared)as[found selected].
 eapply All_impl;[exact fresh|]. intros entry missing same. subst ind.
 unfold declared_minductive_gen in found. rw missing in found. discriminate.
Qed.
End DeclaredOpening.
Section DeclaredOpeningResult.
Context {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(assumptions:direct_kernel_assumptions).
Theorem nested_declared_opening_sorted entries name c md body cd marker nrec Γ u args representative T output
 (older:All(fun entry=>lookup_env Σ entry.(restoration_marker_head).(inductive_mind)=None)entries)
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (marker_free:All(no_ind_occ marker.(inductive_mind))args)
 (declared:declared_constructor Σ(mkInd name 0,c)md body cd)
 (typed:typing Σ Γ representative T)
 (represents:lift_erasure(nested_restore_markers entries(tInd(mkInd name 0)u args))representative)
 (abstraction:abstract_nested_constructor Σ(mkInd name 0)marker(abstract_ind_instance md)nrec
    (firstn nrec(to_extended_list(smash_context [] md.(ind_params))))
    (smash_context [] md.(ind_params))(nested_constructor_source name md body cd)output):
 ∥∑ field s,typing Σ Γ field (tSort s) *
  lift_erasure(nested_restore_markers entries
    (nested_restore_marker marker(mkInd name 0)(firstn nrec(firstn md.(ind_npars)args))
      (nested_constructor_instance u(firstn md.(ind_npars)args)output)))field∥.
Proof.
 destruct Σ as[global universes].
 rw(nested_restore_markers_inductive entries(mkInd name 0)u args
   (nested_declared_restoration_heads wfΣ entries _ _ _ (proj1 declared)older))in represents.
 destruct(lift_erasure_ind_inv _ _ _ _ represents)as[represented[head same]]. subst representative.
 destruct(nested_typed_inductive_parameters wfΣ _ _ _ _ _ _ _ (proj1 declared)typed)
   as[consistent valid].
 assert(prefix_same:All2 lift_erasure(map(nested_restore_markers entries)(firstn md.(ind_npars)args))
   (firstn md.(ind_npars)represented)).
 { rw -firstn_map. now apply All2_firstn. }
 assert(count:#|firstn md.(ind_npars)args|=context_assumptions md.(ind_params)).
 { pose proof(subslet_length valid)as count.
   rw List.length_rev subst_instance_length smash_context_length in count.
   pose proof(All2_length prefix_same)as lengths.
   rw !length_map in lengths. cbn in count. exact(eq_trans lengths count). }
 destruct(kernel_injectivity assumptions (global,md.(ind_universes))wfΣ)as[source_injectivity].
 destruct(kernel_comparison assumptions (global,md.(ind_universes))wfΣ)as[source_comparison].
 pose proof(declared_inductive_wf_ext_wk global md name wfΣ(proj1(proj1 declared)))as source_wf.
 destruct(nested_declared_constructor_source_sorted (Σ:=(global,universes))(wfΣ:=wfΣ)name md body cd c declared)
   as[S source_typed].
 destruct(kernel_normalization assumptions (global,md.(ind_universes))wfΣ)as[source_norm].
 assert(source_abstraction:abstract_nested_constructor (global,md.(ind_universes))
   (mkInd name 0)marker(abstract_ind_instance md)nrec
   (firstn nrec(to_extended_list(smash_context [] md.(ind_params))))
   (smash_context [] md.(ind_params))(nested_constructor_source name md body cd)output).
 { eapply abstract_nested_constructor_red_impl;[|exact abstraction].
   intros Δ a b reduced. exact(nested_positivity_reduction_universes global universes md.(ind_universes)Δ a b reduced). }
 pose proof(onNpars (on_declared_inductive (proj1 declared)).1)as npars_count.
 assert(param_instance:nested_parameter_instance (Σ:=(global,md.(ind_universes)))(mkInd name 0)(abstract_ind_instance md)
   (smash_context [] md.(ind_params))(firstn nrec(to_extended_list(smash_context [] md.(ind_params))))).
 { rw(nested_constructor_formal_parameters _ _ nrec npars_count).
   exact(nested_formal_parameter_instance (Σ:=(global,universes)) wfΣ name md (mkInd name 0) body nrec
     (proj1 declared) eq_refl npars_count (typing_wf_local source_typed)). }
 destruct(nested_opening_restored_representative_at source_wf source_injectivity source_comparison source_norm universes u consistent
     entries (mkInd name 0)marker(abstract_ind_instance md)nrec md.(ind_params)Γ
     (firstn md.(ind_npars)args)(firstn md.(ind_npars)represented)
     (nested_constructor_source name md body cd)output (tSort S) older fresh count
     (All_firstn (n:=md.(ind_npars))marker_free)source_abstraction param_instance source_typed prefix_same
     (typing_wf_local typed)valid)as[field[well_typed same_field]].
 apply sq. exists field,(subst_instance u S). split;[exact well_typed|exact same_field].
Qed.

Theorem nested_declared_typed_opening_sorted entries name c md body cd marker nrec Γ u args representative T output
 (older:All(fun entry=>lookup_env Σ entry.(restoration_marker_head).(inductive_mind)=None)entries)
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (marker_free:All(no_ind_occ marker.(inductive_mind))args)
 (declared:declared_constructor Σ(mkInd name 0,c)md body cd)
 (typed:typing Σ Γ representative T)
 (represents:lift_erasure(nested_restore_markers entries(tInd(mkInd name 0)u args))representative)
 (abstraction:typed_abstract_nested_constructor (Σ.1,md.(ind_universes))(mkInd name 0)marker(abstract_ind_instance md)nrec
    (firstn nrec(to_extended_list(smash_context [] md.(ind_params))))
    (smash_context [] md.(ind_params))(nested_constructor_source name md body cd)output):
 ∥∑ field s,typing Σ Γ field (tSort s) *
  lift_erasure(nested_restore_markers entries
    (nested_restore_marker marker(mkInd name 0)(firstn nrec(firstn md.(ind_npars)args))
      (nested_constructor_instance u(firstn md.(ind_npars)args)output)))field∥.
Proof.
 destruct Σ as[global universes].
 rw(nested_restore_markers_inductive entries(mkInd name 0)u args
   (nested_declared_restoration_heads wfΣ entries _ _ _ (proj1 declared)older))in represents.
 destruct(lift_erasure_ind_inv _ _ _ _ represents)as[represented[head same]]. subst representative.
 destruct(nested_typed_inductive_parameters wfΣ _ _ _ _ _ _ _ (proj1 declared)typed)
   as[consistent valid].
 assert(prefix_same:All2 lift_erasure(map(nested_restore_markers entries)(firstn md.(ind_npars)args))
   (firstn md.(ind_npars)represented)).
 { rw -firstn_map. now apply All2_firstn. }
 assert(count:#|firstn md.(ind_npars)args|=context_assumptions md.(ind_params)).
 { pose proof(subslet_length valid)as count.
   rw List.length_rev subst_instance_length smash_context_length in count.
   pose proof(All2_length prefix_same)as lengths.
   rw !length_map in lengths. cbn in count. exact(eq_trans lengths count). }
 destruct(kernel_injectivity assumptions (global,md.(ind_universes))wfΣ)as[source_injectivity].
 destruct(kernel_comparison assumptions (global,md.(ind_universes))wfΣ)as[source_comparison].
 pose proof(declared_inductive_wf_ext_wk global md name wfΣ(proj1(proj1 declared)))as source_wf.
 destruct(nested_declared_constructor_source_sorted (Σ:=(global,universes))(wfΣ:=wfΣ)name md body cd c declared)
   as[S source_typed].
 destruct(kernel_normalization assumptions (global,md.(ind_universes))wfΣ)as[source_norm].
 destruct(nested_typed_opening_restored_representative_at source_wf source_injectivity source_comparison source_norm universes u consistent
     entries (mkInd name 0)marker(abstract_ind_instance md)nrec md.(ind_params)Γ
     (firstn md.(ind_npars)args)(firstn md.(ind_npars)represented)
     (nested_constructor_source name md body cd)output (tSort S) older fresh count
     (All_firstn (n:=md.(ind_npars))marker_free)abstraction source_typed prefix_same
     (typing_wf_local typed)valid)as[field[well_typed same_field]].
 apply sq. exists field,(subst_instance u S). split;[exact well_typed|exact same_field].
Qed.

Theorem nested_declared_opening_represented entries name c md body cd marker nrec Γ u args representative T output
 (older:All(fun entry=>lookup_env Σ entry.(restoration_marker_head).(inductive_mind)=None)entries)
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (marker_free:All(no_ind_occ marker.(inductive_mind))args)
 (declared:declared_constructor Σ(mkInd name 0,c)md body cd)
 (typed:typing Σ Γ representative T)
 (represents:lift_erasure(nested_restore_markers entries(tInd(mkInd name 0)u args))representative)
 (abstraction:abstract_nested_constructor Σ(mkInd name 0)marker(abstract_ind_instance md)nrec
    (firstn nrec(to_extended_list(smash_context [] md.(ind_params))))
    (smash_context [] md.(ind_params))(nested_constructor_source name md body cd)output):
 ∥∑ field U,typing Σ Γ field U *
  lift_erasure(nested_restore_markers entries
    (nested_restore_marker marker(mkInd name 0)(firstn nrec(firstn md.(ind_npars)args))
      (nested_constructor_instance u(firstn md.(ind_npars)args)output)))field∥.
Proof.
 destruct(nested_declared_opening_sorted entries name c md body cd marker nrec Γ u args representative T output
   older fresh marker_free declared typed represents abstraction)as[[field[s[sorted same]]]].
 apply sq. exists field,(tSort s). now split.
Qed.

Theorem nested_declared_opening_type_accessible entries name c md body cd marker nrec Γ u args representative T output
 (older:All(fun entry=>lookup_env Σ entry.(restoration_marker_head).(inductive_mind)=None)entries)
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (marker_free:All(no_ind_occ marker.(inductive_mind))args)
 (declared:declared_constructor Σ(mkInd name 0,c)md body cd)
 (typed:typing Σ Γ representative T)
 (represents:lift_erasure(nested_restore_markers entries(tInd(mkInd name 0)u args))representative)
 (abstraction:abstract_nested_constructor Σ(mkInd name 0)marker(abstract_ind_instance md)nrec
    (firstn nrec(to_extended_list(smash_context [] md.(ind_params))))
    (smash_context [] md.(ind_params))(nested_constructor_source name md body cd)output):
 Acc(nested_type_descent Σ)
   (Γ,nested_constructor_instance u(firstn md.(ind_npars)args)output).
Proof.
 destruct(nested_declared_opening_sorted entries name c md body cd marker nrec Γ u args representative T output
   older fresh marker_free declared typed represents abstraction)as[[field[s[sorted same]]]].
 destruct(kernel_injectivity assumptions Σ wfΣ)as[injectivity].
 destruct(kernel_normalization assumptions Σ wfΣ)as[normalization].
 destruct(kernel_comparison assumptions Σ wfΣ)as[comparison].
 eapply nested_restoration_type_accessibility with(marker:=marker)(owner:=mkInd name 0)
   (parameters:=firstn nrec(firstn md.(ind_npars)args));[exact wfΣ|exact fresh|].
 eapply nested_restorations_type_accessibility with(entries:=entries);[exact wfΣ|exact older|].
 eapply nested_type_accessibility_erasure;[|exact same].
 exact(nested_sorted_type_accessible wfΣ injectivity (comparison_neutral_injectivity comparison) normalization comparison _ _ _ sorted).
Qed.

Theorem nested_declared_typed_opening_type_accessible entries name c md body cd marker nrec Γ u args representative T output
 (older:All(fun entry=>lookup_env Σ entry.(restoration_marker_head).(inductive_mind)=None)entries)
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (marker_free:All(no_ind_occ marker.(inductive_mind))args)
 (declared:declared_constructor Σ(mkInd name 0,c)md body cd)
 (typed:typing Σ Γ representative T)
 (represents:lift_erasure(nested_restore_markers entries(tInd(mkInd name 0)u args))representative)
 (abstraction:typed_abstract_nested_constructor (Σ.1,md.(ind_universes))(mkInd name 0)marker(abstract_ind_instance md)nrec
    (firstn nrec(to_extended_list(smash_context [] md.(ind_params))))
    (smash_context [] md.(ind_params))(nested_constructor_source name md body cd)output):
 Acc(nested_type_descent Σ)
   (Γ,nested_constructor_instance u(firstn md.(ind_npars)args)output).
Proof.
 destruct(nested_declared_typed_opening_sorted entries name c md body cd marker nrec Γ u args representative T output
   older fresh marker_free declared typed represents abstraction)as[[field[s[sorted same]]]].
 destruct(kernel_injectivity assumptions Σ wfΣ)as[injectivity].
 destruct(kernel_normalization assumptions Σ wfΣ)as[normalization].
 destruct(kernel_comparison assumptions Σ wfΣ)as[comparison].
 eapply nested_restoration_type_accessibility with(marker:=marker)(owner:=mkInd name 0)
   (parameters:=firstn nrec(firstn md.(ind_npars)args));[exact wfΣ|exact fresh|].
 eapply nested_restorations_type_accessibility with(entries:=entries);[exact wfΣ|exact older|].
 eapply nested_type_accessibility_erasure;[|exact same].
 exact(nested_sorted_type_accessible wfΣ injectivity (comparison_neutral_injectivity comparison) normalization comparison _ _ _ sorted).
Qed.
(** Openings keep the nonuniform parameters of the container abstract: the
    instantiated constructor lives in the context extended by them. *)
(* MERGE-CHECK: theirs' theorem ported to lift_erasure (lift_erasure_ind_inv, All2 prefix) and given source_norm from kernel_normalization *)
Theorem nested_declared_typed_open_sorted entries name c md body cd marker nrec Γ u args representative T output
 (older:All(fun entry=>lookup_env Σ entry.(restoration_marker_head).(inductive_mind)=None)entries)
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (marker_free:All(no_ind_occ marker.(inductive_mind))args)
 (bounded:nrec<=md.(ind_npars))(npars:md.(ind_npars)=context_assumptions md.(ind_params))
 (declared:declared_constructor Σ(mkInd name 0,c)md body cd)
 (typed:typing Σ Γ representative T)
 (represents:lift_erasure(nested_restore_markers entries(tInd(mkInd name 0)u args))representative)
 (abstraction:typed_abstract_nested_constructor (Σ.1,md.(ind_universes))(mkInd name 0)marker(abstract_ind_instance md)nrec
    (firstn nrec(to_extended_list(smash_context [] md.(ind_params))))
    (smash_context [] md.(ind_params))(nested_constructor_source name md body cd)output):
 ∥∑ Δ field s,(#|Δ|=md.(ind_npars)-nrec) * (typing Σ(Γ,,,Δ)field (tSort s) *
  lift_erasure(nested_restore_markers(nested_lift_entries(md.(ind_npars)-nrec)entries)
    (nested_restore_marker marker(mkInd name 0)(firstn nrec(nested_open_arguments md nrec args))
      (nested_constructor_instance u(nested_open_arguments md nrec args)output)))field)∥.
Proof.
 destruct Σ as[global universes].
 rw(nested_restore_markers_inductive entries(mkInd name 0)u args
   (nested_declared_restoration_heads wfΣ entries _ _ _ (proj1 declared)older))in represents.
 destruct(lift_erasure_ind_inv _ _ _ _ represents)as[represented[head same]]. subst representative.
 destruct(nested_typed_inductive_parameters wfΣ _ _ _ _ _ _ _ (proj1 declared)typed)
   as[consistent valid].
 assert(prefix_same:All2 lift_erasure(map(nested_restore_markers entries)(firstn md.(ind_npars)args))
   (firstn md.(ind_npars)represented)).
 { rw -firstn_map. now apply All2_firstn. }
 assert(count:#|firstn md.(ind_npars)args|=context_assumptions md.(ind_params)).
 { pose proof(subslet_length valid)as count.
   rw List.length_rev subst_instance_length smash_context_length in count.
   pose proof(All2_length prefix_same)as lengths.
   rw !length_map in lengths. cbn in count. exact(eq_trans lengths count). }
 destruct(kernel_injectivity assumptions (global,md.(ind_universes))wfΣ)as[source_injectivity].
 destruct(kernel_comparison assumptions (global,md.(ind_universes))wfΣ)as[source_comparison].
 pose proof(declared_inductive_wf_ext_wk global md name wfΣ(proj1(proj1 declared)))as source_wf.
 destruct(nested_declared_constructor_source_sorted (Σ:=(global,universes))(wfΣ:=wfΣ)name md body cd c declared)
   as[S source_typed].
 destruct(kernel_normalization assumptions (global,md.(ind_universes))wfΣ)as[source_norm].
 destruct(nested_typed_open_restored_representative_at source_wf source_injectivity source_comparison source_norm universes u consistent
     entries (mkInd name 0)marker(abstract_ind_instance md)nrec md Γ
     (firstn md.(ind_npars)args)(firstn md.(ind_npars)represented)
     (nested_constructor_source name md body cd)output (tSort S) older fresh bounded npars count
     (All_firstn (n:=md.(ind_npars))marker_free)abstraction source_typed prefix_same
     (typing_wf_local typed)valid)as[field[well_typed same_field]].
 rw nested_open_arguments_firstn in same_field;[exact bounded|].
 apply sq. exists(nested_open_context u md nrec(firstn md.(ind_npars)represented)),field,(subst_instance u S).
 split;[now apply nested_open_context_length|]. split;[exact well_typed|exact same_field].
Qed.
Theorem nested_declared_typed_open_type_accessible entries name c md body cd marker nrec Γ u args representative T output
 (older:All(fun entry=>lookup_env Σ entry.(restoration_marker_head).(inductive_mind)=None)entries)
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (marker_free:All(no_ind_occ marker.(inductive_mind))args)
 (bounded:nrec<=md.(ind_npars))(npars:md.(ind_npars)=context_assumptions md.(ind_params))
 (declared:declared_constructor Σ(mkInd name 0,c)md body cd)
 (typed:typing Σ Γ representative T)
 (represents:lift_erasure(nested_restore_markers entries(tInd(mkInd name 0)u args))representative)
 (abstraction:typed_abstract_nested_constructor (Σ.1,md.(ind_universes))(mkInd name 0)marker(abstract_ind_instance md)nrec
    (firstn nrec(to_extended_list(smash_context [] md.(ind_params))))
    (smash_context [] md.(ind_params))(nested_constructor_source name md body cd)output) Γ':
 Acc(nested_type_descent Σ)
   (Γ',nested_constructor_instance u(nested_open_arguments md nrec args)output).
Proof.
 destruct(nested_declared_typed_open_sorted entries name c md body cd marker nrec Γ u args representative T output
   older fresh marker_free bounded npars declared typed represents abstraction)as[[Δ[field[s[_[sorted same]]]]]].
 destruct(kernel_injectivity assumptions Σ wfΣ)as[injectivity].
 destruct(kernel_normalization assumptions Σ wfΣ)as[normalization].
 destruct(kernel_comparison assumptions Σ wfΣ)as[comparison].
 eapply nested_restoration_type_accessibility with(marker:=marker)(owner:=mkInd name 0)
   (parameters:=firstn nrec(nested_open_arguments md nrec args));[exact wfΣ|exact fresh|].
 eapply nested_restorations_type_accessibility with(entries:=nested_lift_entries(md.(ind_npars)-nrec)entries);
   [exact wfΣ|exact(nested_lift_entries_fresh _ _ older)|].
 eapply nested_type_accessibility_erasure;[|exact same].
 exact(nested_sorted_type_accessible wfΣ injectivity (comparison_neutral_injectivity comparison) normalization comparison _ _ _ sorted).
Qed.

Context(prop_mode:use_sprop=false).
Theorem nested_declared_opening_restoration entries name c md body cd marker nrec Γ u args representative T output
 (older:All(fun entry=>lookup_env Σ entry.(restoration_marker_head).(inductive_mind)=None)entries)
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (marker_free:All(no_ind_occ marker.(inductive_mind))args)
 (declared:declared_constructor Σ(mkInd name 0,c)md body cd)
 (typed:typing Σ Γ representative T)
 (represents:lift_erasure(nested_restore_markers entries(tInd(mkInd name 0)u args))representative)
 (abstraction:abstract_nested_constructor Σ(mkInd name 0)marker(abstract_ind_instance md)nrec
    (firstn nrec(to_extended_list(smash_context [] md.(ind_params))))
    (smash_context [] md.(ind_params))(nested_constructor_source name md body cd)output):
 (∥∑ field U,typing Σ Γ field U *
  lift_erasure(nested_restore_markers entries
    (nested_restore_marker marker(mkInd name 0)(firstn nrec(firstn md.(ind_npars)args))
      (nested_constructor_instance u(firstn md.(ind_npars)args)output)))field∥) /\
 Acc(nested_source_descent Σ)
   (Γ,nested_constructor_instance u(firstn md.(ind_npars)args)output).
Proof.
 pose proof(nested_declared_opening_represented entries name c md body cd marker nrec Γ u args
   representative T output older fresh marker_free declared typed represents abstraction)as represented.
 split;[exact represented|].
 destruct represented as[[field[U[well_typed same]]]].
 destruct(kernel_injectivity assumptions Σ wfΣ)as[injectivity].
 destruct(kernel_normalization assumptions Σ wfΣ)as[normalization].
 destruct(kernel_comparison assumptions Σ wfΣ)as[comparison].
 eapply nested_restoration_accessibility with(marker:=marker)(owner:=mkInd name 0)
   (parameters:=firstn nrec(firstn md.(ind_npars)args));[exact wfΣ|exact fresh|].
 eapply nested_restorations_accessibility with(entries:=entries);[exact wfΣ|exact older|].
 eapply nested_source_accessibility_erasure;[|exact same].
 exact(nested_typed_prop_source_accessible wfΣ injectivity (comparison_neutral_injectivity comparison) normalization comparison prop_mode _ _ _ well_typed).
Qed.
End DeclaredOpeningResult.

(** * TemplateNestedPositivityRepresentativeInvariant *)

Import PCUICNormalComparisonInduction.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
(** A typed computational representative is preserved along annotated source
    descent and declared container openings. Context depth is preserved, while
    the restoration stack adjusts under binders and extends at openings.
    Representation preservation works in both Prop and SProp modes.
    Every state on a finite path has hereditary source accessibility in Prop
    mode. This does not make the opening relation well founded, or assert that
    arbitrary raw syntax has the required annotated opening witnesses. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping PCUICGuardSpecification.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICNestedPositivityNormalization TemplateNestedPositivityReflection TemplateDirectInductiveCorrectness PCUICNestedPositivitySpec.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool Relations.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICWeakeningEnvTyp.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Invariant.
Context {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect} (Σ:global_env_ext).
Definition nested_represented_source (state:context * term):Prop :=
 ∥∑ entries Γ representative T,
 All(fun entry=>lookup_env Σ entry.(restoration_marker_head).(inductive_mind)=None)entries *
 (typing Σ Γ representative T *
  (lift_erasure(nested_restore_markers entries(snd state))representative *
   (#|Γ|=#|fst state|)))∥.

(** Annotated computational calls and declared constructor openings. This relation
    records the source of a raw opening; its reflexive-transitive closure only
    describes finite paths, and imposes no well-foundedness claim. *)
Inductive nested_representative_transition : (context * term)->(context * term)->Prop :=
| nrt_computation child parent : nested_source_descent Σ child parent ->
 nested_representative_transition child parent
| nrt_open Γ name c md body cd marker nrec u args output:
 declared_constructor Σ(mkInd name 0,c)md body cd ->
 lookup_env Σ marker.(inductive_mind)=None ->
 All(no_ind_occ marker.(inductive_mind))args ->
 abstract_nested_constructor Σ(mkInd name 0)marker(abstract_ind_instance md)nrec
   (firstn nrec(to_extended_list(smash_context [] md.(ind_params))))
   (smash_context [] md.(ind_params))(nested_constructor_source name md body cd)output ->
 nested_representative_transition
   (Γ,nested_constructor_instance u(firstn md.(ind_npars)args)output)
   (Γ,tInd(mkInd name 0)u args).

Lemma nested_typed_source_represented Γ source T (typed:typing Σ Γ source T):
 nested_represented_source(Γ,source).
Proof.
 apply sq. exists [],Γ,source,T. split;[constructor|]. split;[exact typed|split;[apply lift_erasure_refl|reflexivity]].
Qed.
Context(wfΣ:wf Σ)(assumptions:direct_kernel_assumptions).
Theorem nested_represented_source_transition child parent
 (step:nested_representative_transition child parent):
 nested_represented_source parent -> nested_represented_source child.
Proof.
 destruct step as[ [Δ child] [Γ source] edge|Γ name c md body cd marker nrec u args output declared fresh marker_free abstraction];
 intros[[entries[represented_context[representative[T[older[typed[same depth]]]]]]]];
 cbn in same,depth.
 - destruct(kernel_injectivity assumptions Σ wfΣ)as[injectivity].
   destruct(kernel_comparison assumptions Σ wfΣ)as[comparison].
   destruct(kernel_normalization assumptions Σ wfΣ)as[normalization].
   destruct(nested_representative_source_descent wfΣ injectivity (comparison_neutral_injectivity comparison) normalization entries Γ source Δ child
     represented_context representative T edge older typed same depth)
    as[[entries'[Δ'[child'[U[names[child_typed[aligned count]]]]]]]].
   apply sq. exists entries',Δ',child',U. split;[exact names|]. split;[exact child_typed|now split].
 - destruct(nested_declared_opening_represented wfΣ assumptions entries name c md body cd
     marker nrec represented_context u args representative T output older fresh marker_free declared typed same abstraction)
    as[[field[U[well_typed aligned]]]].
   apply sq. exists(entries++[{|restoration_marker_head:=marker;restoration_owner_head:=mkInd name 0;
     restoration_omitted_parameters:=firstn nrec(firstn md.(ind_npars)args)|}]),represented_context,field,U.
   split;[apply All_app_inv;[exact older|constructor;[exact fresh|constructor]]|].
   split;[exact well_typed|]. split;[|exact depth].
   rw nested_restore_markers_app. exact aligned.
Qed.
Theorem nested_represented_source_path child parent
 (path:clos_refl_trans _ nested_representative_transition child parent):
 nested_represented_source parent -> nested_represented_source child.
Proof.
 induction path;intro represented.
 - eapply nested_represented_source_transition;eassumption.
 - exact represented.
 - apply IHpath1,IHpath2,represented.
Qed.
(** An opened field is a restored constructor type even when its parent is
    represented only by an existential typing judgment. *)
Theorem nested_represented_opening_type_accessible Γ name c md body cd marker nrec u args output
 (declared:declared_constructor Σ(mkInd name 0,c)md body cd)
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (marker_free:All(no_ind_occ marker.(inductive_mind))args)
 (abstraction:abstract_nested_constructor Σ(mkInd name 0)marker(abstract_ind_instance md)nrec
   (firstn nrec(to_extended_list(smash_context [] md.(ind_params))))
   (smash_context [] md.(ind_params))(nested_constructor_source name md body cd)output)
 (represented:nested_represented_source(Γ,tInd(mkInd name 0)u args)):
 Acc(nested_type_descent Σ)(Γ,nested_constructor_instance u(firstn md.(ind_npars)args)output).
Proof.
 destruct represented as[[entries[base[representative[T[older[typed[same depth]]]]]]]].
 pose proof(nested_declared_opening_type_accessible wfΣ assumptions entries name c md body cd
   marker nrec base u args representative T output older fresh marker_free declared typed same abstraction)as normal.
 eapply nested_type_accessibility_erasure;[exact normal|apply lift_erasure_refl].
Qed.
Context(prop_mode:use_sprop=false).
Theorem nested_represented_source_accessible state
 (represented:nested_represented_source state):Acc(nested_source_descent Σ)state.
Proof.
 destruct state as[Γ source]. destruct represented as[[entries[represented_context[representative[T[older[typed[same depth]]]]]]]].
 destruct(kernel_injectivity assumptions Σ wfΣ)as[injectivity].
 destruct(kernel_normalization assumptions Σ wfΣ)as[normalization].
 destruct(kernel_comparison assumptions Σ wfΣ)as[comparison].
 apply(nested_restorations_accessibility wfΣ entries Γ source older).
 eapply nested_source_accessibility_erasure;[|exact same].
 exact(nested_typed_prop_source_accessible wfΣ injectivity (comparison_neutral_injectivity comparison) normalization comparison prop_mode _ _ _ typed).
Qed.
Corollary nested_represented_path_source_accessible child parent
 (path:clos_refl_trans _ nested_representative_transition child parent)
 (represented:nested_represented_source parent):Acc(nested_source_descent Σ)child.
Proof. apply nested_represented_source_accessible. eapply nested_represented_source_path;eassumption. Qed.
End Invariant.

(** * TemplateNestedPositivitySymbolicComputation *)

(** Exact reflection and local termination of non-opening inspection calls.
    Symbolic sources need saturation and accessibility for product/head
    inspection, but no typing judgment. Sorted sources derive this narrower
    accessibility in either sort mode; hereditary source accessibility also
    suffices. Computational representatives may be typed in a checked
    extension of the completed prefix used by raw declaration lookup. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping PCUICGuardSpecification.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICNormalCertificate PCUICNormalInjectivity.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversionFoundations TemplateConversionEnvironmentModel TemplateConversionSimulations TemplateNestedPositivityChecker TemplateNestedPositivitySoundness TemplateNestedPositivityReflection PCUICNestedPositivitySpec PCUICNestedPositivityNormalization.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool Wellfounded.Inclusion.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICWeakeningEnvTyp.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Relation_Operators Operators_Properties.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversionTranslation TemplateConversionEnvironment TemplateConversionSimulation.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Definition nested_inspection_depth q : nat :=
 match q with nt_argument _ _ rec depth _ | nt_constructor _ _ rec depth _ _ _ _ => depth | _=>0 end.
Section Reflection.
Context {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations)
 (signature:nested_head_signature)(models:nested_signature_models Σ signature).
Lemma nested_type_step_rt (x y z:context*term) :
 nested_type_descent Σ x y -> clos_refl_trans _ (nested_type_descent Σ) y z ->
 clos_trans _ (nested_type_descent Σ) x z.
Proof.
 intros edge path. apply Operators_Properties.clos_rt_rt1n in path. revert x edge.
 induction path as [a|a b c next rest ih]; intros p edge; [now apply t_step|].
 eapply t_trans; [apply t_step; exact edge|exact(ih a next)].
Qed.
Lemma nested_type_core_rt Γ t :
 clos_refl_trans _ (nested_type_descent Σ)(Γ,source_surface_core t)(Γ,t).
Proof.
 induction t; cbn [source_surface_core]; try apply rt_refl;
 (eapply rt_trans; [|apply rt_step; first [apply ntd_up|apply ntd_upA]]; eassumption).
Qed.
Lemma nested_type_peel_rt Γ t u :
 positivity_peel_reduction Σ Γ t u -> clos_refl_trans _ (nested_type_descent Σ)(Γ,u)(Γ,t).
Proof.
 induction 1 as [x|s0 s1 A v chain ih|x y v first chain ih]; [apply rt_refl| |].
 - eapply rt_trans; [exact ih|apply rt_step; apply ntd_up].
 - eapply rt_trans; [exact ih|apply rt_step; apply ntd_reduction; exact first].
Qed.
Lemma nested_type_core_edge Γ t Δ child :
 nested_type_descent Σ(Δ,child)(Γ,source_surface_core t) ->
 clos_trans _ (nested_type_descent Σ)(Δ,child)(Γ,t).
Proof. intro edge. exact(nested_type_step_rt _ _ _ edge(nested_type_core_rt Γ t)). Qed.
Lemma nested_symbolic_raw_type_reduct Γ t raw
 (saturated:nested_head_saturated signature t)
 (step:nested_template_reduct declarations(trans t)=Some raw):
 ∥∑ child,clos_trans _ (nested_type_descent Σ)(Γ,child)(Γ,t) *
  (nested_head_saturated signature child * (trans child=raw))∥.
Proof.
 destruct(nested_positivity_reduct_reflect wfΣ translated signature models t Γ raw saturated step)
   as[[middle[child[[[chain _] last] erased]]]].
 apply sq. exists child. split.
 - eapply nested_type_step_rt; [apply ntd_reduction; exact last|exact(nested_type_peel_rt _ _ _ chain)].
 - split;[|exact erased].
   exact(nested_head_saturated_step wfΣ signature models _ _ _ last
     (positivity_peel_saturated wfΣ signature models _ _ _ chain saturated)).
Qed.
Lemma nested_computation_type_reflect kn child parent
 (edge:nested_computation_descent declarations kn child parent):
 forall Γ source,#|Γ|=nested_inspection_depth parent -> trans source=nested_inspection_term parent ->
 nested_head_saturated signature source ->
 ∥∑ Δ t,(#|Δ|=nested_inspection_depth child) *
  (clos_trans _ (nested_type_descent Σ)(Δ,t)(Γ,source) *
   (nested_head_saturated signature t * (trans t=nested_inspection_term child)))∥.
Proof.
 destruct edge as[edge ordinary]. destruct edge;cbn[nested_opens_container]in ordinary;try discriminate;
 intros Γ original context_depth erased saturated;cbn[nested_inspection_term nested_inspection_depth]in *.
 all: try (destruct(template_trans_product_inv _ _ _ _ erased)as[sa[sb[domain[body[[same domain_erased]body_erased]]]]];
   rw -saturated_core same in saturated;
   apply andb_and in saturated as[left right]).
 - apply sq. exists(vass na sa domain::Γ),body.
   split;[cbn;now rw context_depth|]. split;[apply nested_type_core_edge;rw same;apply ntd_product_body|now split].
 - assert(step:nested_template_reduct declarations(trans original)=Some(Ast.subst0[b]B))by(now rw erased).
   destruct(nested_symbolic_raw_type_reduct Γ original _ saturated step)as[[source_next[reduced[valid same]]]].
   apply sq. exists Γ,source_next. split;[exact context_depth|]. split;[exact reduced|now split].
 - rw -erased in H. destruct(nested_symbolic_raw_type_reduct Γ original _ saturated (nested_inspection_reduct_selected _ _ _ _ _ H))as[[source_next[reduced[valid same]]]].
   apply sq. exists Γ,source_next. split;[exact context_depth|]. split;[exact reduced|now split].
 - apply sq. exists Γ,domain.
   split;[exact context_depth|]. split;[apply nested_type_core_edge;rw same;apply ntd_product_domain|now split].
 - apply sq. exists(vass na sa domain::Γ),body.
   split;[cbn;now rw context_depth|]. split;[apply nested_type_core_edge;rw same;apply ntd_product_body|now split].
 - assert(step:nested_template_reduct declarations(trans original)=Some(Ast.subst0[b]B))by(now rw erased).
   destruct(nested_symbolic_raw_type_reduct Γ original _ saturated step)as[[source_next[reduced[valid same]]]].
   apply sq. exists Γ,source_next. split;[exact context_depth|]. split;[exact reduced|now split].
 - rw -erased in H. destruct(nested_symbolic_raw_type_reduct Γ original _ saturated (nested_inspection_reduct_selected _ _ _ _ _ H))as[[source_next[reduced[valid same]]]].
   apply sq. exists Γ,source_next. split;[exact context_depth|]. split;[exact reduced|now split].
Qed.
Theorem nested_symbolic_type_computation_accessible Γ source
 (normal:Acc(nested_type_descent Σ)(Γ,source)):
 forall q,#|Γ|=nested_inspection_depth q -> trans source=nested_inspection_term q ->
 nested_head_saturated signature source -> forall kn,Acc(nested_computation_descent declarations kn)q.
Proof.
 apply Transitive_Closure.Acc_clos_trans in normal.
 remember(Γ,source)as state eqn:erased in normal. revert Γ source erased.
 induction normal as[state children ih]. intros Γ source erased q depth same saturated kn. subst state.
 constructor. intros next edge.
 destruct(nested_computation_type_reflect kn next q edge Γ source depth same saturated)
   as[[Δ[t[count[reduced[valid matched]]]]]].
 eapply(ih (Δ,t)reduced Δ t eq_refl next count matched valid kn).
Qed.
Lemma nested_type_descent_source_path x y :
 clos_trans _ (nested_type_descent Σ) x y -> clos_trans _ (nested_source_descent Σ) x y.
Proof.
 induction 1; [apply t_step; now apply nested_type_descent_source|eapply t_trans; eassumption].
Qed.
Lemma nested_computation_reflect kn child parent
 (edge:nested_computation_descent declarations kn child parent):
 forall Γ source,#|Γ|=nested_inspection_depth parent -> trans source=nested_inspection_term parent ->
 nested_head_saturated signature source ->
 ∥∑ Δ t,(#|Δ|=nested_inspection_depth child) *
  (clos_trans _ (nested_source_descent Σ)(Δ,t)(Γ,source) *
   (nested_head_saturated signature t * (trans t=nested_inspection_term child)))∥.
Proof.
 intros Γ source depth erased saturated.
 destruct(nested_computation_type_reflect kn child parent edge Γ source depth erased saturated)
   as[[Δ[t[count[reduced rest]]]]].
 apply sq. exists Δ,t. split;[exact count|]. split;[exact(nested_type_descent_source_path _ _ reduced)|exact rest].
Qed.

Theorem nested_symbolic_computation_accessible Γ source
 (normal:Acc(nested_source_descent Σ)(Γ,source)):
 forall q,#|Γ|=nested_inspection_depth q -> trans source=nested_inspection_term q ->
 nested_head_saturated signature source -> forall kn,Acc(nested_computation_descent declarations kn)q.
Proof.
 eapply nested_symbolic_type_computation_accessible.
 eapply Acc_incl;[intros child parent;apply nested_type_descent_source|exact normal].
Qed.

(** A sorted source has the required local accessibility in either sort
    mode. This theorem concerns inspection calls; abstraction/uniformity
    helper termination and successive openings remain separate. *)
Theorem nested_sorted_computation_accessible
 (injectivity:PCUICNormalInjectivity.DeepTypeCtorInjStatement Σ)
 (neutral_heads:PCUICNormalInjectivity.DeclarativeNeutralInjectivity Σ)
 (normalization:TypingCertificates.DeepNormalizationIn Σ)
 (comparison:PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ) Γ source s
 (typed:typing Σ Γ source(tSort s)):
 forall q,#|Γ|=nested_inspection_depth q -> trans source=nested_inspection_term q ->
 nested_head_saturated signature source -> forall kn,Acc(nested_computation_descent declarations kn)q.
Proof.
 apply nested_symbolic_type_computation_accessible.
 exact(nested_sorted_type_accessible wfΣ injectivity neutral_heads normalization comparison _ _ _ typed).
Qed.
End Reflection.

(** * TemplateNestedPositivityRepresentedComputation *)

Import PCUICNormalComparisonInduction.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
(** Raw non-opening calls preserve the represented-source invariant and terminate
    locally. The representative may be typed in a checked extension (including
    staged arities), while raw lookup and saturation use the completed prefix.
    This bridge consumes exact source erasure and saturation; it neither assumes
    typing of symbolic outputs nor proves repeated container opening finite. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping PCUICGuardSpecification.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversionFoundations TemplateConversionEnvironmentModel TemplateNestedPositivityReflection PCUICNestedPositivityNormalization PCUICNestedPositivitySpec TemplateDirectInductiveCorrectness.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool Relations.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICWeakeningEnvTyp.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversionTranslation TemplateConversionEnvironment.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Definition nested_represented_request {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}
 (full:global_env_ext)(signature:nested_head_signature)q:Prop :=
 ∥∑ Γ source,(#|Γ|=nested_inspection_depth q) *
  ((trans source=nested_inspection_term q) *
   (nested_head_saturated signature source * nested_represented_source full(Γ,source)))∥.
Section Representation.
Context {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations)
 (signature:nested_head_signature)(models:nested_signature_models Σ signature)
 (full:global_env_ext)(wfFull:wf full)(extends_prefix:extends Σ.1 full.1)
 (assumptions:direct_kernel_assumptions).
Theorem nested_represented_computation_transition kn child parent
 (edge:nested_computation_descent declarations kn child parent):
 nested_represented_request full signature parent -> nested_represented_request full signature child.
Proof.
 intros[[Γ[source[depth[erased[saturated represented]]]]]].
 destruct(nested_computation_reflect wfΣ translated signature models kn child parent edge Γ source depth erased saturated)
   as[[Δ[t[count[reduced[valid matched]]]]]].
 apply sq. exists Δ,t. split;[exact count|]. split;[exact matched|]. split;[exact valid|].
 eapply nested_represented_source_path;[exact wfFull|exact assumptions| |exact represented].
 clear -reduced wfFull extends_prefix pc pst. induction reduced as[x y edge|x y z _ left _ right].
 - apply rt_step. apply nrt_computation. eapply nested_source_descent_extension;eassumption.
 - eapply rt_trans;eassumption.
Qed.
Theorem nested_represented_computation_path kn child parent
 (path:clos_refl_trans _ (nested_computation_descent declarations kn)child parent):
 nested_represented_request full signature parent -> nested_represented_request full signature child.
Proof.
 induction path;intro represented.
 - eapply nested_represented_computation_transition;eassumption.
 - exact represented.
 - apply IHpath1,IHpath2,represented.
Qed.
(** Sorted sources need only the type-inspection relation, so their local
    computation terminates under the existing contract in SProp mode too. *)
Theorem nested_typed_sorted_request_accessible Γ source s q kn
 (typed:typing full Γ source(tSort s))
 (depth:#|Γ|=nested_inspection_depth q)
 (erased:trans source=nested_inspection_term q)
 (saturated:nested_head_saturated signature source):
 Acc(nested_computation_descent declarations kn)q.
Proof.
 destruct(kernel_injectivity assumptions full wfFull)as[injectivity].
 destruct(kernel_comparison assumptions full wfFull)as[comparison].
 destruct(kernel_normalization assumptions full wfFull)as[normalization].
 eapply nested_symbolic_type_computation_accessible;
   [exact wfΣ|exact translated|exact models| |exact depth|exact erased|exact saturated].
 eapply nested_type_accessibility_prefix;[exact wfFull|exact extends_prefix|].
 exact(nested_sorted_type_accessible wfFull injectivity (comparison_neutral_injectivity comparison) normalization comparison _ _ _ typed).
Qed.
Context(prop_mode:use_sprop=false).
Theorem nested_represented_computation_accessible kn q
 (represented:nested_represented_request full signature q):
 Acc(nested_computation_descent declarations kn)q.
Proof.
 destruct represented as[[Γ[source[depth[erased[saturated represented]]]]]].
 eapply(nested_symbolic_computation_accessible wfΣ translated signature models Γ source);
 [|exact depth|exact erased|exact saturated].
 eapply nested_source_accessibility_prefix;[exact wfFull|exact extends_prefix|].
 eapply nested_represented_source_accessible;eassumption.
Qed.
Corollary nested_represented_annotated_path_computation kn Γ source root q
 (path:clos_refl_trans _ (nested_representative_transition full)(Γ,source)root)
 (represented:nested_represented_source full root)
 (depth:#|Γ|=nested_inspection_depth q)
 (erased:trans source=nested_inspection_term q)
 (saturated:nested_head_saturated signature source):
 Acc(nested_computation_descent declarations kn)q.
Proof.
 apply nested_represented_computation_accessible.
 apply sq. exists Γ,source. split;[exact depth|]. split;[exact erased|]. split;[exact saturated|].
 eapply nested_represented_source_path;eassumption.
Qed.
Lemma nested_typed_request_represented Γ source T q
 (typed:typing full Γ source T)
 (depth:#|Γ|=nested_inspection_depth q)
 (erased:trans source=nested_inspection_term q)
 (saturated:nested_head_saturated signature source):nested_represented_request full signature q.
Proof.
 apply sq. exists Γ,source. split;[exact depth|]. split;[exact erased|]. split;[exact saturated|].
 eapply nested_typed_source_represented;exact typed.
Qed.
End Representation.

(** * TemplateNestedPositivityRepresentedInspection *)

Import PCUICNormalComparisonInduction.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
(** Every raw inspection edge preserves a typed computational representative in
    staged arities and a symbolic head signature over the completed prefix.
    Openings recover original declared sources and extend the signature with
    the actual fresh marker. Under existing Prop-mode resources, all reachable
    local computation is accessible. Full inspection accessibility is therefore
    equivalent to opening-frontier accessibility; no decreasing opening measure
    or universal termination theorem is asserted here. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICNormalInjectivity.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateNestedPositivityChecker TemplateDirectPositivity TemplateNestedPositivitySoundness TemplateNestedPositivityReflection TemplateConversion TemplateConversionFoundations TemplateConversionEnvironmentModel PCUICNestedPositivityTransport PCUICNestedPositivitySpec PCUICNestedPositivityNormalization TemplateDirectInductiveCorrectness.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool Lia Relations Operators_Properties.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversionTranslation TemplateConversionEnvironment.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Local Open Scope type_scope.
Set Default Goal Selector "!".
(** Surface lifts are peeled by computational calls, so a represented source
    also represents its surface core. *)
Lemma nested_surface_core_represented {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}
 (Σ:global_env_ext)(wfΣ:wf Σ)(assumptions:direct_kernel_assumptions) Γ t :
 nested_represented_source Σ(Γ,t) -> nested_represented_source Σ(Γ,TemplateConversionSimulations.TemplateConversionReduction.source_surface_core t).
Proof.
 induction t using PCUICInduction.term_forall_list_ind;intros represented;cbn;try exact represented.
 all: match goal with IH:nested_represented_source _ _ -> _ |- _ => apply IH end.
 all: eapply nested_represented_source_transition;[exact wfΣ|exact assumptions| |exact represented].
 all: apply nrt_computation.
 all: first[apply TemplateNestedPositivityReflection.nsd_up|apply TemplateNestedPositivityReflection.nsd_upA].
Qed.
Lemma nested_surface_core_saturated signature t :
 nested_head_saturated signature t -> nested_head_saturated signature(TemplateConversionSimulations.TemplateConversionReduction.source_surface_core t).
Proof.
 induction t using PCUICInduction.term_forall_list_ind;intros saturated;cbn in *;try exact saturated.
 all: match goal with IH:is_true(nested_head_saturated _ _) -> _ |- _ => apply IH end; exact saturated.
Qed.
Section Opening.
Context {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations)
 (kn:kername)(md:mutual_inductive_body)
 (full:global_env_ext)(wfFull:wf full)(extension:extends Σ.1 full.1)
 (assumptions:direct_kernel_assumptions).
Lemma nested_opening_abstraction_extension owner marker u nrec parameters Γ source output
 (abstraction:abstract_nested_constructor Σ owner marker u nrec parameters Γ source output):
 abstract_nested_constructor full owner marker u nrec parameters Γ source output.
Proof.
 eapply abstract_nested_constructor_red_impl;[|exact abstraction].
 intros Δ t next reduced. destruct Σ as[small v],full as[large w].
 eapply nested_positivity_reduction_universes.
 eapply weakening_env_positivity_reduction;eassumption.
Qed.
End Opening.
Definition nested_inspection_heads q :=
 match q with nt_argument heads bound _ _ _|nt_constructor heads bound _ _ _ _ _ _=>heads|_=>[]end.
Definition nested_represented_inspection {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}
 (Σ:global_env_ext)kn md q:Prop:=
 ∥∑ signature,nested_symbolic_signature Σ kn md(nested_inspection_heads q)signature *
 nested_represented_request(arities_env Σ kn md)signature q∥.
Section Staged.
Context {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations)
 (kn:kername)(md:mutual_inductive_body)(wfAr:wf(arities_env Σ kn md))
 (assumptions:direct_kernel_assumptions).
Lemma nested_represented_arities_extension:extends Σ.1(arities_env Σ kn md).1.
Proof.
 apply strictly_extends_decls_extends_subrel. split;cbn;try reflexivity.
 exists[(kn,InductiveDecl(arities_decl md))]. reflexivity.
Qed.
Lemma nested_selected_marker_arities_missing marker heads args sources
 (fresh:nested_template_freshb declarations kn marker heads args sources):
 lookup_env(arities_env Σ kn md)marker=None.
Proof.
 unfold nested_template_freshb in fresh.
 apply andb_and in fresh as[fresh _]. apply andb_and in fresh as[fresh _].
 apply andb_and in fresh as[fresh _]. apply andb_and in fresh as[missing different].
 apply ReflectEq.neqb in different.
 assert(raw_missing:template_lookup declarations marker=None).
 { destruct(template_lookup declarations marker);[discriminate|reflexivity]. }
 pose proof(nested_translated_fresh _ _ _ translated raw_missing)as absent.
 change((if eqb marker kn then Some(InductiveDecl(arities_decl md)) else lookup_env Σ marker)=None).
 destruct(eqb_spec marker kn);[contradiction|exact absent].
Qed.
Theorem nested_typed_constructor_inspection_local Γ source T q ind
 (fresh:lookup_env Σ kn=None)
 (shape:nested_constructor_telescope ind source)
 (typed:typing(arities_env Σ kn md)Γ source T)
 (depth:#|Γ|=nested_inspection_depth q)(erased:trans source=nested_inspection_term q):
 Acc(nested_computation_descent declarations kn)q.
Proof.
 pose proof(nested_arities_symbolic_signature wfΣ kn md wfAr fresh)as signature.
 destruct(kernel_injectivity assumptions(arities_env Σ kn md)wfAr)as[injectivity].
 destruct(kernel_comparison assumptions(arities_env Σ kn md)wfAr)as[comparison].
 destruct(kernel_normalization assumptions(arities_env Σ kn md)wfAr)as[normalization].
 eapply nested_symbolic_type_computation_accessible;
 [exact wfΣ|exact translated|exact(nested_symbolic_models signature)| |exact depth|exact erased|].
 - eapply nested_type_accessibility_prefix;[exact wfAr|exact nested_represented_arities_extension|].
   exact(nested_constructor_type_accessible wfAr injectivity (comparison_neutral_injectivity comparison) normalization comparison ind Γ source T shape typed).
 - exact(nested_typed_head_saturated wfAr typed).
Qed.
Context(prop_mode:use_sprop=false).
Theorem nested_represented_inspection_local q
 (represented:nested_represented_inspection Σ kn md q):
 Acc(nested_computation_descent declarations kn)q.
Proof.
 destruct represented as[[signature[valid represented]]].
 eapply nested_represented_computation_accessible;
 [exact wfΣ|exact translated|exact(nested_symbolic_models valid)|exact wfAr|
  exact nested_represented_arities_extension|exact assumptions|exact prop_mode|exact represented].
Qed.
Lemma nested_typed_initial_inspection Γ source T q
 (fresh:lookup_env Σ kn=None)(heads:nested_inspection_heads q=[])
 (typed:typing(arities_env Σ kn md)Γ source T)
 (depth:#|Γ|=nested_inspection_depth q)(erased:trans source=nested_inspection_term q):
 nested_represented_inspection Σ kn md q.
Proof.
 apply sq. exists(nested_declared_signature(arities_env Σ kn md).1). split.
 - rw heads. exact(nested_arities_symbolic_signature wfΣ kn md wfAr fresh).
 - eapply nested_typed_request_represented;[exact typed|exact depth|exact erased|].
   exact(nested_typed_head_saturated wfAr typed).
Qed.
End Staged.

(** * TemplateNestedPositivityOpeningCertificate *)

(** Checked constructor inputs initialize the represented inspection invariant.
    The existing kernel resources discharge every local computation obligation
    in either sort mode. In Prop mode they also discharge source-helper
    normalization. Opening-frontier accessibility, proved from the boundary
    bound ([nested_opening_frontier_wf]), constructs the termination certificate and exhaustive
    block domain for every checked block. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAstUtils PCUICClosed PCUICCaseInstantiation PCUICPositivityReduction PCUICGlobalEnv PCUICNestedPositivity.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICClosedTyp.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplateOccurrence.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversion TemplateNestedPositivitySoundness TemplateNestedPositivityChecker TemplateConversionSimulations TemplateNestedPositivityReflection PCUICNestedPositivitySpec PCUICNestedPositivityTransport PCUICNestedPositivityAbstraction TemplateDirectConstructorCheck TemplateConstructorReadback PartialFixpoint PCUICNestedPositivityNormalization TemplateDirectPositivity TemplateNestedPositivityCompleteness.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Lia.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import DepElim.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping PCUICGuardSpecification.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversionFoundations TemplateConversionEnvironmentModel TemplateNestedPositivitySoundness TemplateNestedPositivityReflection TemplateBlockReadback TemplateIndCheck TemplateNestedPositivityChecker TemplateDirectInductiveCorrectness.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool Program.Equality.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Equations.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICWeakeningEnvTyp.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversionTranslation TemplateConversionEnvironment.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Definition nested_constructor_request kn(rawmd:Ast.Env.mutual_inductive_body)i(raw:Ast.Env.constructor_body):=
 nt_constructor [] None [] 0(mkInd kn i)(nested_template_instance rawmd)false
  (name_inductive_block kn #|rawmd.(Ast.Env.ind_bodies)| 0(nested_template_instance rawmd)raw.(Ast.Env.cstr_type)).

(** * TemplateNestedPositivityTypedHelpersTotal *)

Import PCUICPrimitiveFree.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
(** Totality of typed preferred abstraction and exhaustive candidate generation
    on typed original sources. SProp leaves do not traverse proof bodies. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICAnnotatedSpine PCUICTelescopeWf.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplate PCUICToTemplateOccurrence.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateNestedPositivityChecker TemplateNestedPositivityTypedChecker TemplateNestedPositivitySoundness TemplateNestedPositivityReflection PCUICNestedPositivityNormalization PCUICNestedPositivityAbstraction PCUICNestedPositivitySpec TemplateDirectInductiveCorrectness TemplateDirectPositivity TemplateConversion TemplateConversionFoundations TemplateConversionSimulations TemplateConversionEnvironmentModel TemplateConversionTwoContexts TemplateDirectConversionModel PartialFixpoint.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICWeakeningEnvTyp.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversionTranslation TemplateConversionSimulation TemplateConversionEnvironment.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Inductive nested_typed_call_descent declarations:
 nested_typed_abstraction_request->nested_typed_abstraction_request->Prop:=
| ntcd_product_domain Γ ps na A B:
 nested_typed_call_descent declarations(Γ,(ps,A))(Γ,(ps,Ast.tProd na A B))
| ntcd_product_body Γ ps na A B:
 nested_typed_call_descent declarations
 (TemplateBasicAst.mkdecl na None A::Γ,(map(TemplateSyntaxSharing.shared_lift 1 0)ps,B))(Γ,(ps,Ast.tProd na A B))
| ntcd_lambda_domain Γ ps na A B:
 nested_typed_call_descent declarations(Γ,(ps,A))(Γ,(ps,Ast.tLambda na A B))
| ntcd_lambda_body Γ ps na A B:
 nested_typed_call_descent declarations
 (TemplateBasicAst.mkdecl na None A::Γ,(map(TemplateSyntaxSharing.shared_lift 1 0)ps,B))(Γ,(ps,Ast.tLambda na A B))
| ntcd_argument Γ ps t ind u args a:
 AstUtils.decompose_app t=(Ast.tInd ind u,args)->In a args->
 nested_typed_call_descent declarations(Γ,(ps,a))(Γ,(ps,t))
| ntcd_reduction Γ ps t next:direct_positivity_reduct declarations t=Some next->
 nested_typed_call_descent declarations(Γ,(ps,next))(Γ,(ps,t)).

Section RawTotal.
Context(declarations:Ast.Env.global_declarations)
 (run:nested_typed_reader)(owner marker:inductive)(u:Instance.t)(nrec:nat).
Let preferred:=nested_typed_abstraction_body declarations run owner marker u nrec.
Let candidates:=nested_typed_candidate_body declarations run owner marker u nrec.
Lemma nested_typed_preferred_arguments_total Γ ps args:
 All(fun t=>exists result,graph preferred(Γ,(ps,t))result)args->
 exists result,orec_returns preferred(nested_typed_abstraction_args Γ ps args)result.
Proof.
 intro ready. induction ready as[|a args[first checked]ready[rest tail]].
 - exists(Some []). constructor.
 - cbn[nested_typed_abstraction_args]. destruct first as[first|].
   + eexists. eapply returns_call;[exact checked|]. eapply orec_returns_bind;[exact tail|constructor].
   + exists None. eapply returns_call;[exact checked|constructor].
Qed.
Lemma nested_typed_candidate_arguments_total Γ ps args:
 All(fun t=>exists result,graph candidates(Γ,(ps,t))result)args->
 exists result,orec_returns candidates(nested_typed_candidate_arguments Γ ps args)result.
Proof.
 intro ready. induction ready as[|a args[first checked]ready[rest tail]].
 - eexists. constructor.
 - cbn[nested_typed_candidate_arguments]. eexists.
   eapply returns_call;[exact checked|]. eapply orec_returns_bind;[exact tail|constructor].
Qed.
Lemma nested_typed_preferred_nonproof_total Γ ps t
 (children:forall q,nested_typed_call_descent declarations q(Γ,(ps,t))->exists result,graph preferred q result)
 (uniform:forall args,AstUtils.decompose_app t=(Ast.tInd owner u,args)->
   exists answer,nested_typed_uniform_with run Γ(firstn nrec args)ps ↦ Some answer):
 exists result,orec_returns preferred(nested_typed_abstraction_nonproof declarations run owner marker u nrec Γ ps t)result.
Proof.
 unfold nested_typed_abstraction_nonproof.
 destruct(nested_template_abstraction_shortcut owner ps t);[eexists;constructor|].
 assert(reduce:exists result,orec_returns preferred
   (match direct_positivity_reduct declarations t with
    |Some next=>nested_typed_abstraction_call Γ ps next o_ret
    |None=>o_ret (if template_no_ind_occ owner.(inductive_mind)t then Some t else None) end)result).
 { destruct(direct_positivity_reduct declarations t)as[next|]eqn:step.
   - destruct(children _ (ntcd_reduction _ _ _ _ _ step))as[result checked].
     eexists. eapply returns_call;[exact checked|constructor].
   - eexists. constructor. }
 assert(fallback:exists result,orec_returns preferred
  (let '(head,args):=AstUtils.decompose_app t in
   match head with
   |Ast.tInd ind v=>
     if eqb ind.(inductive_mind)owner.(inductive_mind)then
       if eqb ind owner && eqb v u && forallb(template_no_ind_occ owner.(inductive_mind))args then
         orec_bind(o_lift(nested_typed_uniform_with run Γ(firstn nrec args)ps))(fun answer=>
           o_ret(match answer with|Some true=>Some(Ast.mkApps(Ast.tInd marker u)(skipn nrec args))|_=>None end))
       else o_ret None
     else orec_bind(nested_typed_abstraction_args Γ ps args)
       (fun results=>o_ret(option_map(Ast.mkApps(Ast.tInd ind v))results))
   |_=>match direct_positivity_reduct declarations t with
     |Some next=>nested_typed_abstraction_call Γ ps next o_ret
     |None=>o_ret (if template_no_ind_occ owner.(inductive_mind)t then Some t else None) end end)result).
 { destruct(AstUtils.decompose_app t)as[head args]eqn:shape.
   destruct head;try exact reduce.
   destruct(eqb ind.(inductive_mind)owner.(inductive_mind)).
   - destruct(eqb ind owner && eqb u0 u && forallb(template_no_ind_occ owner.(inductive_mind))args) eqn:guard.
     + apply andb_true_iff in guard as [guard _]. apply andb_true_iff in guard as [g1 g2].
       apply eqb_eq in g1. apply eqb_eq in g2. subst ind u0.
       destruct(uniform _ eq_refl)as[answer checked]. eexists.
       eapply orec_returns_bind;[apply nested_candidate_lift_returns;exact checked|constructor].
     + eexists. constructor.
   - assert(ready:All(fun a=>exists result,graph preferred(Γ,(ps,a))result)args).
     { apply In_All. intros a member. apply children. eapply ntcd_argument;eassumption. }
     destruct(nested_typed_preferred_arguments_total _ _ _ ready)as[result checked].
     eexists. eapply orec_returns_bind;[exact checked|constructor]. }
 destruct t;try exact fallback.
 all: destruct(children _ (ltac:(apply ntcd_product_domain||apply ntcd_lambda_domain)))as[[left|]checked].
  all: try(exists None;eapply returns_call;[exact checked|constructor]).
  all: destruct(children _ (ltac:(apply ntcd_product_body||apply ntcd_lambda_body)))as[right checked_right].
  all: eexists;eapply returns_call;[exact checked|];eapply returns_call;[exact checked_right|constructor].
Qed.
Lemma nested_typed_candidate_children_total Γ ps t
 (children:forall q,nested_typed_call_descent declarations q(Γ,(ps,t))->exists result,graph candidates q result)
 (uniform:forall args,AstUtils.decompose_app t=(Ast.tInd owner u,args)->
   exists answer,nested_typed_uniform_with run Γ(firstn nrec args)ps ↦ Some answer):
 exists result,orec_returns candidates(nested_typed_candidate_children declarations run owner marker u nrec Γ ps t)result.
Proof.
 unfold nested_typed_candidate_children.
 assert(reduce:exists result,orec_returns candidates
   (match direct_positivity_reduct declarations t with
    |Some next=>nested_typed_candidate_call Γ ps next o_ret
    |None=>o_ret [] end)result).
 { destruct(direct_positivity_reduct declarations t)as[next|]eqn:step.
   - destruct(children _ (ntcd_reduction _ _ _ _ _ step))as[result checked].
     eexists. eapply returns_call;[exact checked|constructor].
   - eexists. constructor. }
 assert(fallback:exists result,orec_returns candidates
  (let '(head,args):=AstUtils.decompose_app t in
   match head with
   |Ast.tInd ind v=>
     if eqb ind.(inductive_mind)owner.(inductive_mind)then
       if eqb ind owner && eqb v u && forallb(template_no_ind_occ owner.(inductive_mind))args then
         orec_bind(o_lift(nested_typed_uniform_with run Γ(firstn nrec args)ps))(fun answer=>
           o_ret(match answer with|Some true=>[Ast.mkApps(Ast.tInd marker u)(skipn nrec args)]|_=>[] end))
       else o_ret []
     else orec_bind(nested_typed_candidate_arguments Γ ps args)
       (fun results=>o_ret(map(Ast.mkApps(Ast.tInd ind v))results))
   |_=>match direct_positivity_reduct declarations t with
     |Some next=>nested_typed_candidate_call Γ ps next o_ret
     |None=>o_ret [] end end)result).
 { destruct(AstUtils.decompose_app t)as[head args]eqn:shape.
   destruct head;try exact reduce.
   destruct(eqb ind.(inductive_mind)owner.(inductive_mind)).
   - destruct(eqb ind owner && eqb u0 u && forallb(template_no_ind_occ owner.(inductive_mind))args) eqn:guard.
     + apply andb_true_iff in guard as [guard _]. apply andb_true_iff in guard as [g1 g2].
       apply eqb_eq in g1. apply eqb_eq in g2. subst ind u0.
       destruct(uniform _ eq_refl)as[answer checked]. eexists.
       eapply orec_returns_bind;[apply nested_candidate_lift_returns;exact checked|constructor].
     + eexists. constructor.
   - assert(ready:All(fun a=>exists result,graph candidates(Γ,(ps,a))result)args).
     { apply In_All. intros a member. apply children. eapply ntcd_argument;eassumption. }
     destruct(nested_typed_candidate_arguments_total _ _ _ ready)as[result checked].
     eexists. eapply orec_returns_bind;[exact checked|constructor]. }
 destruct t;try exact fallback.
 all: destruct(children _ (ltac:(constructor)))as[left checked].
  all: destruct(children _ (ltac:(apply ntcd_product_body||apply ntcd_lambda_body)))as[right checked_right].
  all: eexists;eapply returns_call;[exact checked|];eapply returns_call;[exact checked_right|constructor].
Qed.
End RawTotal.

Section Typed.
Context {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(valid:wf Σ){hretroW:RetroknowledgeWellformed Σ}(injectivity:DeepTypeCtorInjStatement Σ)
 (normalization:TypingCertificates.DeepNormalizationIn Σ)(comparison:DeclarativeComparisonInjectivity Σ)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations).
Let view:=template_completed_environment_view valid declarations translated.
Let run:=@nested_backend_reader declarations(template_universes Σ) (template_completed_backend declarations (template_universes Σ)).
Lemma nested_typed_call_reflect_core q parent(step:nested_typed_call_descent declarations q parent):
 forall Γ ps source T,typing Σ Γ source T->nested_typed_nonproof Σ Γ source->
 match source with tUp _ _ _|tUpA _ _ _=>False|_=>True end->All(fun p=>∑ U,typing Σ Γ p U)ps->
 parent=(trans_local Γ,(map trans ps,trans source))->
 ∥∑ Δ child U formals,Relation_Operators.clos_trans _ (nested_typed_source_descent Σ)(Δ,child)(Γ,source)*
   (typing Σ Δ child U*(All(fun p=>∑ V,typing Σ Δ p V)formals*
     ((forall owner u,PCUICNestedPositivityAbstraction.nested_parameter_instance (Σ:=Σ) owner u Γ ps->PCUICNestedPositivityAbstraction.nested_parameter_instance (Σ:=Σ) owner u Δ formals)*
     (q=(trans_local Δ,(map trans formals,trans child))))))∥.
Proof.
 destruct step as[rawΓ rawps na A B|rawΓ rawps na A B|
   rawΓ rawps na A B|rawΓ rawps na A B|rawΓ rawps t ind u args a shape member|
   rawΓ rawps t next step];intros Γ ps source T typed nonproof root parameters erased;
   assert(plain:source_surface_core source=source) by (destruct source; first[reflexivity|contradiction]);
   injection erased as ctx params source_eq;subst rawΓ rawps.
 - destruct(template_trans_product_inv _ _ _ _ (eq_sym source_eq))as[sa[sb[domain[body[[shape left]right]]]]]. rw plain in shape. subst source.
   apply sq. exists Γ,domain,(tSort sa),ps. split;[apply Relation_Operators.t_step; split;[constructor|exact(sq nonproof)]|]. split.
   + exact(unlift_TypUniv(annotated_prod_decl typed)).
   + split;[exact parameters|]. split;[exact(fun _ _ i=>i)|]. now rw left.
 - destruct(template_trans_product_inv _ _ _ _ (eq_sym source_eq))as[sa[sb[domain[body[[shape left]right]]]]]. rw plain in shape. subst source.
   pose proof(inversion_Prod_codom typed)as body_typed.
   apply sq. exists(vass na sa domain::Γ),body,(tSort sb),(map(lift 1 0)ps). split;[apply Relation_Operators.t_step; split;[constructor|exact(sq nonproof)]|]. split;[exact body_typed|]. split.
   + apply(nested_typed_parameters_weaken valid);[exact(typing_wf_local body_typed)|exact parameters].
   + split;[exact(fun o v i=>PCUICNestedPositivityAbstraction.nested_parameter_instance_lift o v Γ ps _ i)|].
     rw nested_trans_lifted_parameters. rw -left -right. reflexivity.
 - destruct(nested_trans_lambda_inv source _ _ _ root (eq_sym source_eq))as[sa[sb[domain[cache[body[[shape left]right]]]]]]. subst source.
   destruct(nested_lambda_inputs typed)as[domain_typed body_typed].
   apply sq. exists Γ,domain,(tSort sa),ps. split;[apply Relation_Operators.t_step; split;[constructor|exact(sq nonproof)]|]. split.
   + exact(unlift_TypUniv domain_typed).
   + split;[exact parameters|]. split;[exact(fun _ _ i=>i)|]. now rw left.
 - destruct(nested_trans_lambda_inv source _ _ _ root (eq_sym source_eq))as[sa[sb[domain[cache[body[[shape left]right]]]]]]. subst source.
   destruct(nested_lambda_inputs typed)as[domain_typed body_typed].
   apply sq. exists(vass na sa domain::Γ),body,cache,(map(lift 1 0)ps). split;[apply Relation_Operators.t_step; split;[constructor|exact(sq nonproof)]|]. split;[exact body_typed|]. split.
   + apply(nested_typed_parameters_weaken valid);[exact(typing_wf_local body_typed)|exact parameters].
   + split;[exact(fun o v i=>PCUICNestedPositivityAbstraction.nested_parameter_instance_lift o v Γ ps _ i)|].
     rw nested_trans_lifted_parameters. rw -left -right. reflexivity.
 - subst t. destruct(template_trans_inductive_inv valid injectivity normalization typed shape)as[actual[core arguments]]. rw plain in core. subst source.
   rw -arguments in member. apply in_map_iff in member. destruct member as[child[same member]].
   destruct(All_In _ _ _ member(nested_inductive_arguments typed))as[[U checked]].
   apply sq. exists Γ,child,U,ps. split;[apply Relation_Operators.t_step; split;[now constructor|exact(sq nonproof)]|]. split;[exact checked|]. split;[exact parameters|]. split;[exact(fun _ _ i=>i)|]. now rw same.
 - subst t.
   assert (chain : nested_typed_nonproof Σ Γ source ->
     ∥∑ child U, Relation_Operators.clos_trans _ (nested_typed_source_descent Σ)(Γ,child)(Γ,source) *
        typing Σ Γ child U * (trans child = next)∥).
   { refine (direct_positivity_reduct_real_ind valid injectivity (comparison_neutral_injectivity comparison) normalization view Γ
       (fun x => nested_typed_nonproof Σ Γ x ->
          ∥∑ child U, Relation_Operators.clos_trans _ (nested_typed_source_descent Σ)(Γ,child)(Γ,x) *
             typing Σ Γ child U * (trans child = next)∥)
       _ _ step _ _ _ source T eq_refl typed).
     - intros s0 s1 A0 X typed_up inner notproof.
       destruct (inner (nested_up_body_nonproof valid _ _ _ _ _ typed_up)) as [[child [U [[edge typed_child] erased_child]]]].
       apply sq. exists child, U. split; [split; [|exact typed_child]|exact erased_child].
       eapply Relation_Operators.t_trans; [exact edge|].
       apply Relation_Operators.t_step. split; [apply nsd_up|exact (sq notproof)].
     - intros x y X typed_x silent inner notproof.
       destruct (inner (nested_step_nonproof valid injectivity (comparison_neutral_injectivity comparison) normalization _ _ _ silent notproof))
         as [[child [U [[edge typed_child] erased_child]]]].
       apply sq. exists child, U. split; [split; [|exact typed_child]|exact erased_child].
       eapply Relation_Operators.t_trans; [exact edge|].
       apply Relation_Operators.t_step. split; [apply nsd_reduction; exact silent|exact (sq notproof)].
     - intros x y X typed_x real erased_y notproof.
       apply sq. exists y, X. split; [split|exact erased_y].
       + apply Relation_Operators.t_step. split; [apply nsd_reduction; exact real|exact (sq notproof)].
       + exact (positivity_step_typing valid injectivity (comparison_neutral_injectivity comparison) normalization _ _ _ real _ typed_x).1. }
   destruct (chain nonproof) as [[child [U [[edge typed_child] erased_child]]]].
   apply sq. exists Γ,child,U,ps. split;[exact edge|]. split;[exact typed_child|].
   split;[exact parameters|]. split;[exact(fun _ _ i=>i)|]. now rw erased_child.
Qed.
Lemma nested_core_typed Γ t T (typed:typing Σ Γ t T) : ∑ U,typing Σ Γ (source_surface_core t) U.
Proof.
 revert T typed. induction t; intros T typed; try (exists T; exact typed); cbn [source_surface_core].
 - match goal with IH : forall T, typing _ _ ?a T -> _ |- ∑ U, typing _ _ (source_surface_core ?a) U =>
     exact (IH _ (PCUICConversionBoundary.inversion_tUp typed).1) end.
 - match goal with IH : forall T, typing _ _ ?a T -> _ |- ∑ U, typing _ _ (source_surface_core ?a) U =>
     exact (IH _ (nested_typed_upA_body typed)) end.
Qed.
Lemma nested_type_nonproof Γ A s (typed:typing Σ Γ A (tSort s)) : nested_typed_nonproof Σ Γ A.
Proof.
 exists (tSort s),(Sort.super s). split;[split;[exact typed|]|].
 - exact(type_Sort Σ Γ s (typing_wf_local typed) (PCUICWfUniverses.typing_wf_sort valid typed)).
 - destruct s; cbn; discriminate.
Qed.
Lemma nested_typed_core_descent Γ t : forall T (typed:typing Σ Γ t T) (nonproof:nested_typed_nonproof Σ Γ t) child,
 Relation_Operators.clos_trans _ (nested_typed_source_descent Σ) child (Γ,source_surface_core t) ->
 Relation_Operators.clos_trans _ (nested_typed_source_descent Σ) child (Γ,t).
Proof.
 induction t; intros T typed nonproof child edge; try exact edge; cbn [source_surface_core] in edge.
 - destruct(PCUICConversionBoundary.inversion_tUp typed) as [typedA _].
   eapply Relation_Operators.t_trans.
   + match goal with IH : forall T, typing _ _ ?a T -> _, e : Relation_Operators.clos_trans _ _ _ (_,source_surface_core ?a) |- _ =>
       eapply IH;[exact typedA|exact(nested_type_nonproof _ _ _ typedA)|exact e] end.
   + apply Relation_Operators.t_step. split;[apply nsd_up|exact(sq nonproof)].
 - eapply Relation_Operators.t_trans.
   + match goal with IH : forall T, typing _ _ ?a T -> _, e : Relation_Operators.clos_trans _ _ _ (_,source_surface_core ?a) |- _ =>
       eapply IH;[exact(nested_typed_upA_body typed)
         |exact(nested_upA_body_nonproof valid injectivity (comparison_neutral_injectivity comparison) normalization _ _ _ _ _ typed)|exact e] end.
   + apply Relation_Operators.t_step. split;[apply nsd_upA|exact(sq nonproof)].
Qed.
Lemma nested_typed_call_reflect q parent(step:nested_typed_call_descent declarations q parent):
 forall Γ ps source T,typing Σ Γ source T->nested_typed_nonproof Σ Γ source->All(fun p=>∑ U,typing Σ Γ p U)ps->
 parent=(trans_local Γ,(map trans ps,trans source))->
 ∥∑ Δ child U formals,Relation_Operators.clos_trans _ (nested_typed_source_descent Σ)(Δ,child)(Γ,source)*
   (typing Σ Δ child U*(All(fun p=>∑ V,typing Σ Δ p V)formals*
     ((forall owner u,PCUICNestedPositivityAbstraction.nested_parameter_instance (Σ:=Σ) owner u Γ ps->PCUICNestedPositivityAbstraction.nested_parameter_instance (Σ:=Σ) owner u Δ formals)*
     (q=(trans_local Δ,(map trans formals,trans child))))))∥.
Proof.
 intros Γ ps source T typed nonproof parameters erased.
 destruct(nested_core_typed _ _ _ typed) as [Uc typedc].
 rw -(template_trans_source_surface_core source) in erased.
 destruct(nested_typed_call_reflect_core q parent step Γ ps _ Uc typedc
   (nested_core_nonproof valid injectivity (comparison_neutral_injectivity comparison) normalization _ _ _ typed nonproof)
   (source_surface_core_not_lift source) parameters erased)
   as [[Δ[child[U[formals[edge rest]]]]]].
 apply sq. exists Δ,child,U,formals. split;[|exact rest].
 exact(nested_typed_core_descent Γ source T typed nonproof _ edge).
Qed.

Context(owner marker:inductive)(u:Instance.t)(nrec:nat).
Let preferred:=nested_typed_abstraction_body declarations run owner marker u nrec.
Let candidates:=nested_typed_candidate_body declarations run owner marker u nrec.
Theorem nested_typed_helpers_accessible Γ t
 (accessible:Acc(nested_typed_source_descent Σ)(Γ,t)):
 forall T ps,typing Σ Γ t T->All(fun p=>∑ U,typing Σ Γ p U)ps->
 PCUICNestedPositivityAbstraction.nested_parameter_instance (Σ:=Σ) owner u Γ ps->
 (exists result,graph preferred(trans_local Γ,(map trans ps,trans t))result)/\
 (exists results,graph candidates(trans_local Γ,(map trans ps,trans t))results).
Proof.
 apply Transitive_Closure.Acc_clos_trans in accessible.
 remember(Γ,t)as state eqn:same in accessible. revert Γ t same.
 induction accessible as[state smaller ih]. intros Γ t same T ps typed parameters instance. subst state.
 destruct(nested_source_sort_total valid injectivity normalization comparison translated Γ t T typed)
   as[[A[s[r[[[inferred sorted]classified]agree]]]]].
 assert(nonproof:r<>sSProp->nested_typed_nonproof Σ Γ t).
 { intro relevant. exists A,s. split;[split;assumption|].
   intro e. subst s. apply relevant. destruct r; cbn in agree; first[reflexivity|discriminate]. }
 assert(ready: r<>sSProp->forall q,
   nested_typed_call_descent declarations q(trans_local Γ,(map trans ps,trans t))->
   (exists result,graph preferred q result)/\(exists results,graph candidates q results)).
 { intros relevant q edge.
   destruct(nested_typed_call_reflect _ _ edge Γ ps t T typed (nonproof relevant) parameters eq_refl)
     as[[Δ[child[U[formals[step[checked[params[inst erased]]]]]]]]].
   subst q. eapply(ih(Δ,child));[exact step|reflexivity|exact checked|exact params|exact(inst _ _ instance)]. }
 assert(uniform:forall args,AstUtils.decompose_app(trans t)=(Ast.tInd owner u,args)->
   exists answer,nested_typed_uniform_with run(trans_local Γ)(firstn nrec args)(map trans ps) ↦ Some answer).
 { intros args shape.
   destruct(template_trans_inductive_inv valid injectivity normalization typed shape)as[actual[shapeT shapeArgs]].
   destruct(nested_core_typed _ _ _ typed) as [Uc typedc]. rw shapeT in typedc.
   rw -shapeArgs firstn_map.
   destruct(nested_typed_uniform_total valid
     (completed_direct_conversion_contract valid injectivity (comparison_neutral_injectivity comparison) normalization comparison declarations translated)
     Γ(firstn nrec actual)ps
     ltac:(eapply TemplateNestedPositivitySoundness.nested_parameter_instance_uniform_typed;[exact valid|exact instance|exact typedc]))
     as[answer[computed correct]]. exists answer. exact computed. }
 destruct r.
 - split.
   + eexists. apply orec_returns_graph. cbn[preferred nested_typed_abstraction_body].
     eapply orec_returns_bind;[apply nested_candidate_lift_returns;exact classified|constructor].
   + eexists. apply orec_returns_graph. cbn[candidates nested_typed_candidate_body].
     eapply orec_returns_bind;[apply nested_candidate_lift_returns;exact classified|constructor].
 - split.
   + destruct(nested_typed_preferred_nonproof_total declarations run owner marker u nrec _ _ _
       (fun q edge=>proj1(ready (ltac:(discriminate)) q edge))uniform)as[result executed].
     exists result. apply orec_returns_graph. cbn[preferred nested_typed_abstraction_body].
     eapply orec_returns_bind;[apply nested_candidate_lift_returns;exact classified|exact executed].
   + destruct(nested_typed_candidate_children_total declarations run owner marker u nrec _ _ _
       (fun q edge=>proj2(ready (ltac:(discriminate)) q edge))uniform)as[result executed].
     eexists. apply orec_returns_graph. cbn[candidates nested_typed_candidate_body].
     eapply orec_returns_bind;[apply nested_candidate_lift_returns;exact classified|].
     eapply orec_returns_bind;[exact executed|constructor].
 - split.
   + destruct(nested_typed_preferred_nonproof_total declarations run owner marker u nrec _ _ _
       (fun q edge=>proj1(ready (ltac:(discriminate)) q edge))uniform)as[result executed].
     exists result. apply orec_returns_graph. cbn[preferred nested_typed_abstraction_body].
     eapply orec_returns_bind;[apply nested_candidate_lift_returns;exact classified|exact executed].
   + destruct(nested_typed_candidate_children_total declarations run owner marker u nrec _ _ _
       (fun q edge=>proj2(ready (ltac:(discriminate)) q edge))uniform)as[result executed].
     eexists. apply orec_returns_graph. cbn[candidates nested_typed_candidate_body].
     eapply orec_returns_bind;[apply nested_candidate_lift_returns;exact classified|].
     eapply orec_returns_bind;[exact executed|constructor].
Qed.
Theorem nested_typed_helpers_total Γ t T ps(typed:typing Σ Γ t T)
 (parameters:All(fun p=>∑ U,typing Σ Γ p U)ps)
 (instance:PCUICNestedPositivityAbstraction.nested_parameter_instance (Σ:=Σ) owner u Γ ps):
 (exists result,nested_typed_abstraction declarations run owner marker u nrec
    (trans_local Γ)(map trans ps)(trans t) ↦ result)/\
 (exists results,nested_typed_candidates declarations run owner marker u nrec
    (trans_local Γ)(map trans ps)(trans t) ↦ results).
Proof.
 destruct(nested_typed_helpers_accessible Γ t
   (nested_typed_source_accessible valid injectivity normalization comparison _ _ _ typed)
   T ps typed parameters instance)as[[result first][results second]]. split.
 - exists result. now apply computational_pfix_graph_iff.
 - exists results. now apply computational_pfix_graph_iff.
Qed.
End Typed.


Section Kernel.
Context {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(valid:wf Σ){hretroW:RetroknowledgeWellformed Σ}(kernel:direct_kernel_assumptions)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations).
Theorem nested_kernel_helpers_total owner marker u nrec Γ t T ps
 (typed:typing Σ Γ t T)(parameters:All(fun p=>∑ U,typing Σ Γ p U)ps)
 (instance:PCUICNestedPositivityAbstraction.nested_parameter_instance (Σ:=Σ) owner u Γ ps):
 (exists result,nested_typed_abstraction declarations
   (nested_completed_reader declarations(template_universes Σ))owner marker u nrec
   (trans_local Γ)(map trans ps)(trans t) ↦ result)/\
 (exists results,nested_typed_candidates declarations
   (nested_completed_reader declarations(template_universes Σ))owner marker u nrec
   (trans_local Γ)(map trans ps)(trans t) ↦ results).
Proof.
 destruct(kernel_injectivity kernel Σ valid)as[injectivity].
 destruct(kernel_normalization kernel Σ valid)as[normalization].
 destruct(kernel_comparison kernel Σ valid)as[comparison].
 exact(nested_typed_helpers_total valid injectivity normalization comparison translated
   owner marker u nrec Γ t T ps typed parameters instance).
Qed.
End Kernel.

Section Search.
Context {Q:Type}{R:Q->Type}(worker:forall q,orec Q R(R q))
 (declarations:Ast.Env.global_declarations)(run:nested_typed_reader)
 (owner marker:inductive)(u:Instance.t)(nrec:nat)(Γ:list(TemplateBasicAst.context_decl Ast.term))(ps:list Ast.term)(source:Ast.term)
 (check:Ast.term->orec Q R bool).
Theorem nested_typed_candidate_preferred_total
 (preferred:exists result,nested_typed_abstraction declarations run owner marker u nrec Γ ps source ↦ result)
 (enumeration:exists results,nested_typed_candidates declarations run owner marker u nrec Γ ps source ↦ results)
 (fields:forall output,nested_typed_raw_abstraction declarations run owner marker u nrec Γ ps source output->
   exists accepted,orec_returns worker(check output)accepted):
 exists accepted,orec_returns worker
   (nested_typed_candidate_preferred declarations run owner marker u nrec Γ ps source check)accepted.
Proof.
 destruct enumeration as[results enumerated].
 destruct(nested_typed_candidates_sound declarations run owner marker u nrec _ _ _ _ enumerated)as[abstractions].
 assert(ready:All(fun output=>exists accepted,orec_returns worker(check output)accepted)results).
 { eapply All_impl;[exact abstractions|exact fields]. }
 destruct(nested_candidate_search_total worker check _ ready)as[accepted searched].
 assert(fallback:orec_returns worker
   (orec_bind(o_lift(nested_typed_candidates declarations run owner marker u nrec Γ ps source))
      (nested_candidate_search check))accepted).
 { eapply orec_returns_bind;[apply nested_candidate_lift_returns;exact enumerated|exact searched]. }
 destruct preferred as[[output|]computed];unfold nested_typed_candidate_preferred.
 - destruct(nested_typed_abstraction_sound declarations run owner marker u nrec _ _ _ _ computed)as[abstracted].
   destruct(fields _ abstracted)as[answer checked]. destruct answer.
   + exists true. eapply orec_returns_bind;[apply nested_candidate_lift_returns;exact computed|].
     eapply orec_returns_bind;[exact checked|constructor].
   + exists accepted. eapply orec_returns_bind;[apply nested_candidate_lift_returns;exact computed|].
     eapply orec_returns_bind;[exact checked|exact fallback].
 - exists accepted. eapply orec_returns_bind;[apply nested_candidate_lift_returns;exact computed|exact fallback].
Qed.
End Search.

(** * TemplateNestedPositivityTypedInspectionTotal *)

Set Default Goal Selector "1".
(** Inspection descent for the production typed checker. The opening edges
    record typed abstraction, including proof-irrelevant uniformity. Original
    helper termination is discharged separately; accessibility of these
    inspection edges is the remaining recursive premise. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import BasicAst Universes config.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateIndCheck TemplateConversion TemplateDirectPositivity TemplateNestedPositivityChecker TemplateNestedPositivitySoundness TemplateNestedPositivityTypedChecker PartialFixpoint.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool Lia.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Local Open Scope type_scope.
Inductive nested_typed_inspection_descent declarations constraints kn :
 nested_template_request -> nested_template_request -> Prop :=
| ntid_argument_product heads bound rec depth na A B :
 nested_template_absent kn depth (Ast.tProd na A B)=false ->
 nested_template_absent kn depth A=true ->
 nested_typed_inspection_descent declarations constraints kn (nt_argument heads bound (nested_template_binder_flag declarations rec A :: rec) (S depth) B)
   (nt_argument heads bound rec depth (Ast.tProd na A B))
| ntid_argument_let heads bound rec depth na b A B :
 nested_template_absent kn depth (Ast.tLetIn na b A B)=false ->
 nested_typed_inspection_descent declarations constraints kn (nt_argument heads bound rec depth (TemplateSyntaxSharing.shared_subst0 [b] B))
   (nt_argument heads bound rec depth (Ast.tLetIn na b A B))
| ntid_argument_reduction heads bound rec depth t next :
 nested_inspection_reduct declarations kn heads t=Some next ->
 nested_template_absent kn depth t=false ->
 nested_typed_inspection_descent declarations constraints kn (nt_argument heads bound rec depth next) (nt_argument heads bound rec depth t)
| ntid_constructor_domain heads bound rec depth head u reduce na A B :
 nested_typed_inspection_descent declarations constraints kn (nt_argument heads bound rec depth A)
   (nt_constructor heads bound rec depth head u reduce (Ast.tProd na A B))
| ntid_constructor_body heads bound rec depth head u reduce na A B :
 nested_typed_inspection_descent declarations constraints kn (nt_constructor heads bound (nested_template_binder_flag declarations rec A :: rec) (S depth) head u reduce B)
   (nt_constructor heads bound rec depth head u reduce (Ast.tProd na A B))
| ntid_constructor_let heads bound rec depth head u reduce na b A B :
 nested_typed_inspection_descent declarations constraints kn
   (nt_constructor heads bound rec depth head u reduce (TemplateSyntaxSharing.shared_subst0 [b] B))
   (nt_constructor heads bound rec depth head u reduce (Ast.tLetIn na b A B))
| ntid_constructor_reduction heads bound rec depth head u t next :
 nested_inspection_reduct declarations kn heads t=Some next ->
 nested_typed_inspection_descent declarations constraints kn (nt_constructor heads bound rec depth head u true next)
   (nt_constructor heads bound rec depth head u true t)
| ntid_nested heads bound rec depth t ind u args md body marker nrec source abstracted :
 nested_template_absent kn depth t=false ->
 AstUtils.decompose_app t=(Ast.tInd ind u,args) ->
 existsb(fun h=>eqb h (ind,u)) heads=false ->
 template_inductive declarations ind=Some(md,body) ->
 nested_raw_open_valid kn depth ind u args md body ->
 nested_bound_admits bound (nested_boundary declarations ind u args) ->
 nested_template_capture_free rec 0 (Ast.mkApps (Ast.tInd ind u) args) ->
 nested_template_freshb declarations kn marker heads args
   (map(nested_template_source ind md) body.(Ast.Env.ind_ctors)) ->
 In nrec (seq (nested_template_prefix kn (firstn md.(Ast.Env.ind_npars) args))
   (S (nested_template_uniform_bound md)-nested_template_prefix kn (firstn md.(Ast.Env.ind_npars) args))) ->
 In source (map(nested_template_source ind md) body.(Ast.Env.ind_ctors)) ->
 nested_typed_constructor_abstraction declarations constraints ind (mkInd marker 0) md nrec source abstracted ->
 nested_typed_inspection_descent declarations constraints kn
   (nt_constructor ((mkInd marker 0,u)::heads) (Some (nested_boundary declarations ind u args))
     (nested_template_open_flags declarations u md nrec (firstn md.(Ast.Env.ind_npars) args) (rec))
     (md.(Ast.Env.ind_npars) - nrec + depth) (mkInd marker 0) u true
     (TemplateSyntaxSharing.shared_subst0 (List.rev(nested_template_open_arguments md nrec (firstn md.(Ast.Env.ind_npars) args))) (subst_instance u abstracted)))
   (nt_argument heads bound rec depth t).

Definition nested_typed_sources_ready declarations constraints kn : Type :=
 forall depth ind u args md body,
 template_inductive declarations ind=Some(md,body)->nested_raw_open_valid kn depth ind u args md body->
 forall marker nrec,
 All(fun source=>
   (exists output,nested_typed_abstraction declarations(nested_typed_container_reader declarations constraints md)
     ind marker(nested_template_instance md)nrec(nested_typed_parameter_context md.(Ast.Env.ind_params))
     (firstn nrec(map Ast.tRel(List.rev(seq 0 md.(Ast.Env.ind_npars)))))source ↦ output)/\
   (exists outputs,nested_typed_candidates declarations(nested_typed_container_reader declarations constraints md)
     ind marker(nested_template_instance md)nrec(nested_typed_parameter_context md.(Ast.Env.ind_params))
     (firstn nrec(map Ast.tRel(List.rev(seq 0 md.(Ast.Env.ind_npars)))))source ↦ outputs))
 (map(nested_template_source ind md)body.(Ast.Env.ind_ctors)).
Section Total.
Context(declarations:Ast.Env.global_declarations)(constraints:nested_positivity_environment)(kn:kername)(instance:Instance.t)(arities:list nat).
Let worker:=nested_typed_exhaustive_body declarations constraints kn instance arities.
Let search:=nested_typed_constructor_search declarations constraints.
Lemma nested_typed_fresh_total heads args sources candidate :
 exists marker,graph worker(nt_fresh candidate heads args sources)marker /\
 nested_template_freshb declarations kn marker heads args sources=true.
Proof.
 remember(nested_fresh_bound declarations kn heads args sources)as bound.
 assert(search_fresh:forall distance candidate,bound<nested_name_depth candidate+distance->
   exists marker,graph worker(nt_fresh candidate heads args sources)marker /\
   nested_template_freshb declarations kn marker heads args sources=true).
 { induction distance as[|distance ih];intros current remaining.
   - assert(fresh:nested_template_freshb declarations kn current heads args sources=true)
       by(apply nested_freshb_deeper;subst bound;lia).
     exists current. split;[|exact fresh]. apply orec_returns_graph.
     change(orec_returns worker(nested_template_fresh_body declarations kn current heads args sources)current).
     unfold nested_template_fresh_body. rw fresh. constructor.
   - destruct(nested_template_freshb declarations kn current heads args sources)eqn:fresh.
     + exists current. split;[|exact fresh]. apply orec_returns_graph.
       change(orec_returns worker(nested_template_fresh_body declarations kn current heads args sources)current).
       unfold nested_template_fresh_body. rw fresh. constructor.
     + destruct(ih(MPdot current.1 "_nested",current.2)(ltac:(cbn[nested_name_depth nested_module_depth fst];unfold nested_name_depth in remaining;lia)))
         as[marker[checked valid]]. exists marker. split;[|exact valid].
       apply orec_returns_graph.
       change(orec_returns worker(nested_template_fresh_body declarations kn current heads args sources)marker).
       unfold nested_template_fresh_body. rw fresh. eapply returns_call;[exact checked|constructor]. }
 apply(search_fresh(S bound)candidate). lia.
Qed.
Lemma nested_typed_constructors_total heads bound rec depth ind marker u md nrec actual sources
 (normal:All(fun source=>
   (exists output,nested_typed_abstraction declarations(nested_typed_container_reader declarations constraints md)
     ind marker(nested_template_instance md)nrec(nested_typed_parameter_context md.(Ast.Env.ind_params))
     (firstn nrec(map Ast.tRel(List.rev(seq 0 md.(Ast.Env.ind_npars)))))source ↦ output)/\
   (exists outputs,nested_typed_candidates declarations(nested_typed_container_reader declarations constraints md)
     ind marker(nested_template_instance md)nrec(nested_typed_parameter_context md.(Ast.Env.ind_params))
     (firstn nrec(map Ast.tRel(List.rev(seq 0 md.(Ast.Env.ind_npars)))))source ↦ outputs))sources)
 (fields:forall source,In source sources -> forall abstracted,
   nested_typed_constructor_abstraction declarations constraints ind marker md nrec source abstracted ->
   exists accepted,graph worker(nt_constructor((marker,u)::heads) bound
     (nested_template_open_flags declarations u md nrec actual rec) (md.(Ast.Env.ind_npars) - nrec + depth) marker u true
     (Ast.subst0(List.rev (nested_template_open_arguments md nrec actual))(subst_instance u abstracted)))accepted) :
 exists accepted,orec_returns worker
   (nested_exhaustive_constructors_with declarations search heads bound rec depth ind marker u md nrec actual sources)accepted.
Proof.
 induction normal as [|source sources [preferred enumeration] normal ih].
 - exists true. constructor.
 - destruct(nested_typed_candidate_preferred_total worker declarations (nested_typed_container_reader declarations constraints md) ind marker
     (nested_template_instance md)nrec(nested_typed_parameter_context md.(Ast.Env.ind_params))(firstn nrec(map Ast.tRel(List.rev(seq 0 md.(Ast.Env.ind_npars)))))source
     (fun abstracted=>nested_template_call(nt_constructor((marker,u)::heads) bound
       (nested_template_open_flags declarations u md nrec actual rec) (md.(Ast.Env.ind_npars) - nrec + depth) marker u true
       (Ast.subst0(List.rev (nested_template_open_arguments md nrec actual))(subst_instance u abstracted)))o_ret)preferred enumeration)
     as [accepted checked].
   + intros output abstracted. destruct(fields source(or_introl eq_refl)output abstracted)as[result inspected].
     exists result. eapply returns_call;[exact inspected|constructor].
   + destruct accepted.
     * destruct ih as [result continued].
       { intros child member output abstracted. apply(fields child(or_intror member)output abstracted). }
       exists result. cbn[nested_exhaustive_constructors_with].
       unfold search at 1. rw nested_typed_constructor_search_unfold.
       eapply orec_returns_bind;[exact checked|exact continued].
     * exists false. cbn[nested_exhaustive_constructors_with].
       unfold search at 1. rw nested_typed_constructor_search_unfold.
       eapply orec_returns_bind;[exact checked|constructor].
Qed.
Lemma nested_typed_prefixes_total heads bound rec depth ind marker u md actual sources candidates
 (terminates:forall nrec,In nrec candidates -> exists accepted,orec_returns worker
   (nested_exhaustive_constructors_with declarations search heads bound rec depth ind marker u md nrec actual sources)accepted):
 exists accepted,orec_returns worker
   (nested_exhaustive_prefixes_with declarations search heads bound rec depth ind marker u md actual sources candidates)accepted.
Proof.
 induction candidates as [|n candidates ih].
 - exists false. constructor.
 - destruct(terminates n(or_introl eq_refl))as[accepted tested]. destruct accepted.
   + exists true. cbn[nested_exhaustive_prefixes_with]. eapply orec_returns_bind;[exact tested|constructor].
   + destruct ih as [result continued].
     * intros k member. apply terminates. now right.
     * exists result. cbn[nested_exhaustive_prefixes_with]. eapply orec_returns_bind;[exact tested|exact continued].
Qed.
Context (sources_ready:nested_typed_sources_ready declarations constraints kn).

Lemma nested_typed_open_total heads bound rec depth t ind u args
 (present:nested_template_absent kn depth t=false)
 (shape:AstUtils.decompose_app t=(Ast.tInd ind u,args))
 (inactive:existsb(fun h=>eqb h (ind,u)) heads=false)
 (children:forall child, nested_typed_inspection_descent declarations constraints kn child (nt_argument heads bound rec depth t) ->
   nested_inspection_request child -> exists result, graph worker child result) :
 exists result, orec_returns worker (nested_exhaustive_open_with declarations kn search heads bound rec depth ind u args) result.
Proof.
 unfold nested_exhaustive_open_with.
 destruct(template_inductive declarations ind) as [[md body]|] eqn:declared; [|exists false; constructor].
 change(exists result, orec_returns worker
   (if nested_raw_open_valid kn depth ind u args md body then if nested_bound_admits bound (nested_boundary declarations ind u args) then if nested_template_capture_free rec 0 (Ast.mkApps (Ast.tInd ind u) args) then
      nested_template_call
        (nt_fresh (kn.1,(kn.2++"_nested")%bs) heads args
          (map(nested_template_source ind md) body.(Ast.Env.ind_ctors)))
        (fun marker=>nested_exhaustive_prefixes_with declarations search heads (Some (nested_boundary declarations ind u args)) rec depth ind (mkInd marker 0) u md
          (firstn md.(Ast.Env.ind_npars) args)
          (map(nested_template_source ind md) body.(Ast.Env.ind_ctors))
          (seq (nested_template_prefix kn (firstn md.(Ast.Env.ind_npars) args))
            (S (nested_template_uniform_bound md)-nested_template_prefix kn (firstn md.(Ast.Env.ind_npars) args))))
    else o_ret false else o_ret false else o_ret false) result).
 destruct(nested_raw_open_valid kn depth ind u args md body) eqn:valid; [|exists false; constructor].
 destruct(nested_bound_admits bound (nested_boundary declarations ind u args)) eqn:admits; [|exists false; constructor].
destruct(nested_template_capture_free rec 0 (Ast.mkApps (Ast.tInd ind u) args)) eqn:captures; [|exists false; constructor].
 destruct(nested_typed_fresh_total heads args
   (map(nested_template_source ind md) body.(Ast.Env.ind_ctors)) (kn.1,(kn.2++"_nested")%bs))
   as [marker [fresh fresh_ok]].
 destruct(nested_typed_prefixes_total heads (Some (nested_boundary declarations ind u args)) rec depth ind (mkInd marker 0) u md
   (firstn md.(Ast.Env.ind_npars) args)
   (map(nested_template_source ind md) body.(Ast.Env.ind_ctors))
   (seq (nested_template_prefix kn (firstn md.(Ast.Env.ind_npars) args))
     (S (nested_template_uniform_bound md)-nested_template_prefix kn (firstn md.(Ast.Env.ind_npars) args))))
   as [result prefixes].
 - intros nrec candidate. apply nested_typed_constructors_total.
   + exact(sources_ready depth ind u args md body declared valid (mkInd marker 0) nrec).
   + intros source member abstracted abstraction.
     apply children; [eapply ntid_nested; eassumption|exact I].
 - exists result. eapply returns_call; [exact fresh|exact prefixes].
Qed.
Theorem nested_typed_inspection_total q
 (accessible:Acc(nested_typed_inspection_descent declarations constraints kn) q) :
 nested_inspection_request q -> exists result, graph worker q result.
Proof.
 induction accessible as [q children ih]. intro inspected.
 destruct q; cbn[nested_inspection_request] in inspected; try contradiction.
 - assert(total:exists result, orec_returns worker
     (nested_exhaustive_argument_body_with declarations (nested_declared_set declarations) kn instance arities search heads bound rec depth t) result).
   { unfold nested_exhaustive_argument_body_with.
     destruct(nested_template_absent kn depth t) eqn:present; [exists true; constructor|].
     assert(reduce_total:exists result, orec_returns worker
       (match nested_inspection_reduct declarations kn heads t with
        | Some next=>nested_template_call(nt_argument heads bound rec depth next) o_ret
        | None=>o_ret false end) result).
     { destruct(nested_inspection_reduct declarations kn heads t) as [next|] eqn:reduced.
       - destruct(ih (nt_argument heads bound rec depth next) (ntid_argument_reduction _ _ _ _ _ _ _ _ _ reduced present) I)
           as [result checked]. exists result. eapply returns_call; [exact checked|constructor].
       - exists false. constructor. }
     assert(fallback:exists result, orec_returns worker
       (let '(head,args):=AstUtils.decompose_app t in
        match head with
        | Ast.tInd ind u=>
          if existsb(fun h=>eqb h (ind,u)) heads then o_ret(forallb(nested_template_absent kn depth) args)
          else if eqb ind.(inductive_mind) kn then
            o_ret(direct_positive_occurrence kn instance arities t && forallb(nested_template_absent kn depth) args)
          else nested_exhaustive_open_with declarations kn search heads bound rec depth ind u args
        | _=>match nested_inspection_reduct declarations kn heads t with
          | Some next=>nested_template_call(nt_argument heads bound rec depth next) o_ret
          | None=>o_ret false end end) result).
     { destruct(AstUtils.decompose_app t) as [head args] eqn:shape.
       destruct head; try exact reduce_total.
       destruct(existsb(fun h=>eqb h (ind,u)) heads) eqn:inactive; [eexists; constructor|].
       destruct(eqb ind.(inductive_mind) kn); [eexists; constructor|].
       eapply nested_typed_open_total; [exact present|exact shape|exact inactive|exact ih]. }
     destruct t; try exact fallback.
     - destruct(nested_template_absent kn depth t1) eqn:domain; [|exists false; constructor].
       destruct(ih (nt_argument heads bound (nested_template_binder_flag declarations rec t1 :: rec) (S depth) t2) (ltac:(constructor; assumption)) I) as [result checked].
       exists result. eapply returns_call; [exact checked|constructor].
     }
   destruct total as [result checked]. exists result.
   unfold graph. now apply orec_returns_graph.
 - assert(total:exists result, orec_returns worker
     (nested_template_constructor_body declarations (nested_declared_set declarations) kn heads bound rec depth head u reduce t) result).
   { unfold nested_template_constructor_body.
     assert(reduce_total:exists result, orec_returns worker
       (if reduce then match nested_inspection_reduct declarations kn heads t with
        | Some next=>nested_template_call(nt_constructor heads bound rec depth head u reduce next) o_ret
        | None=>o_ret false end else o_ret false) result).
     { destruct reduce; [|exists false; constructor].
       destruct(nested_inspection_reduct declarations kn heads t) as [next|] eqn:reduced.
       - destruct(ih (nt_constructor heads bound rec depth head u true next)
           (ntid_constructor_reduction _ _ _ _ _ _ _ _ _ _ _ reduced) I) as [result checked].
         exists result. eapply returns_call; [exact checked|constructor].
       - exists false. constructor. }
     assert(fallback:exists result, orec_returns worker
       (let '(h,args):=AstUtils.decompose_app t in
        if match h with Ast.tInd i v=>eqb i head && eqb v u && forallb(nested_template_absent kn depth) args
           | _=>false end then o_ret true else
        if reduce then match nested_inspection_reduct declarations kn heads t with
          | Some next=>nested_template_call(nt_constructor heads bound rec depth head u reduce next) o_ret
          | None=>o_ret false end else o_ret false) result).
     { destruct(AstUtils.decompose_app t) as [h args]. destruct h; try exact reduce_total.
       destruct(eqb ind head && eqb u0 u && forallb(nested_template_absent kn depth) args);
         [exists true; constructor|exact reduce_total]. }
     destruct t; try exact fallback.
     - destruct(ih (nt_argument heads bound rec depth t1) (ltac:(constructor)) I) as [[|] domain].
       + destruct(ih (nt_constructor heads bound (nested_template_binder_flag declarations rec t1 :: rec) (S depth) head u reduce t2) (ltac:(constructor)) I)
           as [result codomain]. exists result.
         eapply returns_call; [exact domain|]. eapply returns_call; [exact codomain|constructor].
       + exists false. eapply returns_call; [exact domain|constructor].
     - destruct(ih (nt_constructor heads bound rec depth head u reduce (Ast.subst0 [t1] t3)) (ltac:(constructor)) I)
         as [result checked]. exists result. eapply returns_call; [exact checked|constructor]. }
   destruct total as [result checked]. exists result.
   unfold graph. now apply orec_returns_graph.
Qed.

Corollary template_nested_typed_argument_terminates heads bound rec depth t
 (accessible:Acc(nested_typed_inspection_descent declarations constraints kn) (nt_argument heads bound rec depth t)) :
 exists result, template_nested_typed_exhaustive declarations constraints kn instance arities (nt_argument heads bound rec depth t) ↦ result.
Proof.
 destruct(nested_typed_inspection_total _ accessible I) as [result checked].
 exists result. now apply computational_pfix_graph_iff.
Qed.
Corollary template_nested_typed_constructor_terminates heads bound rec depth head u reduce t
 (accessible:Acc(nested_typed_inspection_descent declarations constraints kn) (nt_constructor heads bound rec depth head u reduce t)) :
 exists result, template_nested_typed_exhaustive declarations constraints kn instance arities
   (nt_constructor heads bound rec depth head u reduce t) ↦ result.
Proof.
 destruct(nested_typed_inspection_total _ accessible I) as [result checked].
 exists result. now apply computational_pfix_graph_iff.
Qed.
End Total.

(** * TemplateNestedPositivityTypedDeclaredTotal *)

Import PCUICPrimitiveFree.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
(** Both abstraction helpers terminate on original declared constructor fields,
    including every prefix tried by the exhaustive checker. The only remaining
    recursive obligation of a field search is inspection of its instantiated
    candidates; this module does not assume those inspections terminate. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping PCUICGuardSpecification.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateNestedPositivityChecker TemplateNestedPositivitySoundness TemplateNestedPositivityTypedChecker PartialFixpoint TemplateNestedPositivityReflection PCUICNestedPositivitySpec TemplateConversionFoundations TemplateConversionTwoContexts TemplateConversion TemplateDirectInductiveCorrectness.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICWeakeningEnvTyp.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversionTranslation.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Declared.
Context {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(valid:wf Σ){hretroW:RetroknowledgeWellformed Σ}(kernel:direct_kernel_assumptions)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations).
Lemma nested_original_typed_helpers_total name md body cd raw marker nrec T
 (block:trans_minductive_body name md=Some raw)
 (count:context_assumptions md.(ind_params)=md.(ind_npars))
 {ind other}(declared:declared_inductive Σ.1 ind md other)(named:ind.(inductive_mind)=name)
 (typed:typing (Σ.1,md.(ind_universes))(smash_context [] md.(ind_params))
   (nested_constructor_source name md body cd)T):
 let run:=nested_typed_container_reader declarations(nested_positivity_environment_of Σ.1)raw in
 let Γ:=nested_typed_parameter_context raw.(Ast.Env.ind_params)in
 let ps:=firstn nrec(map Ast.tRel(List.rev(seq 0 raw.(Ast.Env.ind_npars))))in
 let source:=nested_template_source(mkInd name 0)raw
   (trans_constructor_body name 1 #|md.(ind_params)|(abstract_ind_instance md)cd)in
 (exists result,nested_typed_abstraction declarations run(mkInd name 0)marker
   (nested_template_instance raw)nrec Γ ps source ↦ result)/\
 (exists results,nested_typed_candidates declarations run(mkInd name 0)marker
   (nested_template_instance raw)nrec Γ ps source ↦ results).
Proof.
 cbn zeta.
 destruct(nested_translated_block_data _ _ _ block)as[params[instance npars]].
 assert(universes:raw.(Ast.Env.ind_universes)=md.(ind_universes)).
 { unfold trans_minductive_body in block. destruct(map_option_out _)as[bodies|];cbn in block;
   inversion block;reflexivity. }
 rw (nested_typed_container_reader_environment declarations Σ.1 raw translated)universes params
   nested_typed_parameter_context_trans instance
   (nested_constructor_source_trans name md body cd raw block)npars firstn_map.
 replace(map Ast.tRel(firstn nrec(List.rev(seq 0 md.(ind_npars)))))with
   (map trans(map tRel(firstn nrec(List.rev(seq 0 md.(ind_npars))))))by(now rw map_map).
 change((exists result,nested_typed_abstraction declarations
   (nested_completed_reader declarations(template_universes(Σ.1,md.(ind_universes))))
   (mkInd name 0)marker(abstract_ind_instance md)nrec
   (trans_local(smash_context [] md.(ind_params)))
   (map trans(map tRel(firstn nrec(List.rev(seq 0 md.(ind_npars))))))
   (trans(nested_constructor_source name md body cd)) ↦ result)/\
   (exists results,nested_typed_candidates declarations
   (nested_completed_reader declarations(template_universes(Σ.1,md.(ind_universes))))
   (mkInd name 0)marker(abstract_ind_instance md)nrec
   (trans_local(smash_context [] md.(ind_params)))
   (map trans(map tRel(firstn nrec(List.rev(seq 0 md.(ind_npars))))))
   (trans(nested_constructor_source name md body cd)) ↦ results)).
 eapply(nested_kernel_helpers_total (Σ:=(Σ.1,md.(ind_universes))) (hretroW:=hretroW)valid kernel translated);
   [exact typed| |].
 - pose proof(nested_formal_prefix_typed _ nrec(typing_wf_local typed))as ready.
   rw smash_context_length /= count in ready. exact ready.
 - exact(TemplateNestedPositivitySoundness.nested_formal_parameter_instance valid
     name md ind other nrec declared named count(typing_wf_local typed)).
Qed.
Theorem nested_declared_typed_helpers_total name md body cd c raw marker nrec
 (declared:declared_constructor Σ(mkInd name 0,c)md body cd)
 (block:trans_minductive_body name md=Some raw)
 (count:context_assumptions md.(ind_params)=md.(ind_npars)):
 let run:=nested_typed_container_reader declarations(nested_positivity_environment_of Σ.1)raw in
 let Γ:=nested_typed_parameter_context raw.(Ast.Env.ind_params)in
 let ps:=firstn nrec(map Ast.tRel(List.rev(seq 0 raw.(Ast.Env.ind_npars))))in
 let source:=nested_template_source(mkInd name 0)raw
   (trans_constructor_body name 1 #|md.(ind_params)|(abstract_ind_instance md)cd)in
 defined(nested_typed_abstraction declarations run(mkInd name 0)marker
   (nested_template_instance raw)nrec Γ ps source)/\
 defined(nested_typed_candidates declarations run(mkInd name 0)marker
   (nested_template_instance raw)nrec Γ ps source).
Proof.
 destruct(nested_declared_constructor_source_typed(wfΣ:=valid)name md body cd c declared)as[T typed].
 destruct(nested_original_typed_helpers_total _ _ _ _ _ marker nrec _ block count(proj1 declared)eq_refl typed)
   as[[result[first checked]][results[second enumerated]]].
 split;assumption.
Qed.

Theorem nested_declared_typed_search_total
 (worker:forall q,orec nested_template_request nested_template_response(nested_template_response q))name md body cd c raw marker nrec
 (check:Ast.term->orec nested_template_request nested_template_response bool)
 (declared:declared_constructor Σ(mkInd name 0,c)md body cd)
 (block:trans_minductive_body name md=Some raw)
 (count:context_assumptions md.(ind_params)=md.(ind_npars))
 (fields:forall output,nested_typed_constructor_abstraction declarations(nested_positivity_environment_of Σ.1)
   (mkInd name 0)marker raw nrec
   (nested_template_source(mkInd name 0)raw
     (trans_constructor_body name 1 #|md.(ind_params)|(abstract_ind_instance md)cd))output->
   exists accepted,orec_returns worker(check output)accepted):
 exists accepted,orec_returns worker
   (nested_typed_constructor_search declarations(nested_positivity_environment_of Σ.1)(mkInd name 0)marker raw nrec
     (firstn nrec(map Ast.tRel(List.rev(seq 0 raw.(Ast.Env.ind_npars)))))
     (nested_template_source(mkInd name 0)raw
       (trans_constructor_body name 1 #|md.(ind_params)|(abstract_ind_instance md)cd))check)accepted.
Proof.
 destruct(nested_declared_constructor_source_typed(wfΣ:=valid)name md body cd c declared)as[T typed].
 destruct(nested_original_typed_helpers_total _ _ _ _ _ marker nrec _ block count(proj1 declared)eq_refl typed)
   as[preferred enumerated].
 rw nested_typed_constructor_search_unfold. eapply nested_typed_candidate_preferred_total;
   [exact preferred|exact enumerated|exact fields].
Qed.
End Declared.

(** * TemplateNestedPositivityTypedOpeningTermination *)

(** The production opening frontier uses typed abstraction. This module proves
    the exact split between local computation and repeated openings, and
    connects that split to executions. The decreasing measure for the opening
    frontier is the boundary bound carried by each request: the checker opens
    a container only below the bound of the enclosing opening. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplateOccurrence.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversion TemplateNestedPositivitySoundness TemplateNestedPositivityChecker PartialFixpoint.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateIndCheck TemplateDirectPositivity TemplateNestedPositivityChecker TemplateNestedPositivitySoundness TemplateNestedPositivityTypedChecker PartialFixpoint.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool Program.Equality Relations Operators_Properties Wellfounded.Inclusion Wellfounded.Inverse_Image Wellfounded.Transitive_Closure.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Definition nested_typed_computation_descent declarations constraints kn child parent : Prop :=
 nested_typed_inspection_descent declarations constraints kn child parent /\
 nested_opens_container child parent=false.
Definition nested_typed_container_descent declarations constraints kn child parent : Prop :=
 nested_typed_inspection_descent declarations constraints kn child parent /\
 nested_opens_container child parent=true.
Definition nested_typed_opening_frontier declarations constraints kn child parent : Prop :=
 exists boundary,
 clos_refl_trans _ (nested_typed_computation_descent declarations constraints kn) boundary parent /\
 nested_typed_container_descent declarations constraints kn child boundary.
Definition nested_typed_opening_local_normalization declarations constraints kn root : Prop :=
 forall node,clos_refl_trans _ (nested_typed_opening_frontier declarations constraints kn) node root ->
 Acc(nested_typed_computation_descent declarations constraints kn)node.

Lemma nested_typed_frontier_inspection_path declarations constraints kn child parent :
 nested_typed_opening_frontier declarations constraints kn child parent ->
 clos_trans _ (nested_typed_inspection_descent declarations constraints kn)child parent.
Proof.
 intros[boundary[path[opened opening]]].
 assert(first:clos_trans _ (nested_typed_inspection_descent declarations constraints kn)child boundary)
   by(now apply t_step).
 clear opening opened. induction path.
 - eapply t_trans;[exact first|apply t_step;exact(proj1 H)].
 - exact first.
 - apply IHpath2,IHpath1;exact first.
Qed.

Lemma nested_typed_computation_inspection_accessible declarations constraints kn root
 (normal:Acc(nested_typed_computation_descent declarations constraints kn)root)
 (opened:forall child,nested_typed_opening_frontier declarations constraints kn child root ->
   Acc(nested_typed_inspection_descent declarations constraints kn)child):
 Acc(nested_typed_inspection_descent declarations constraints kn)root.
Proof.
 assert(finish:forall node,Acc(nested_typed_computation_descent declarations constraints kn)node ->
   clos_refl_trans _ (nested_typed_computation_descent declarations constraints kn)node root ->
   Acc(nested_typed_inspection_descent declarations constraints kn)node).
 { intros node accessible. induction accessible as[node smaller inner]. intro path.
   constructor. intros child edge. destruct(nested_opens_container child node)eqn:opening.
   - apply opened. exists node. split;[exact path|now split].
   - apply(inner child(conj edge opening)). eapply rt_trans;[|exact path].
     apply rt_step. now split. }
 apply finish;[exact normal|apply rt_refl].
Qed.

Theorem nested_typed_inspection_accessibility_split declarations constraints kn root :
 Acc(nested_typed_inspection_descent declarations constraints kn)root <->
 Acc(nested_typed_opening_frontier declarations constraints kn)root /\
 nested_typed_opening_local_normalization declarations constraints kn root.
Proof.
 split.
 - intro accessible. split.
   + eapply Acc_incl;[intros child parent;apply nested_typed_frontier_inspection_path|].
     now apply Acc_clos_trans.
   + intros node path. eapply Acc_incl;[intros child parent edge;exact(proj1 edge)|].
     eapply nested_path_accessible;[|exact accessible].
     clear accessible. induction path.
     * pose proof(nested_typed_frontier_inspection_path _ _ _ _ _ H)as steps.
       now apply clos_t_clos_rt.
     * apply rt_refl.
     * eapply rt_trans;eassumption.
 - intros[openings normal]. revert normal.
   induction openings as[root children outer]. intro normal.
   apply nested_typed_computation_inspection_accessible.
   + apply normal,rt_refl.
   + intros child frontier. apply(outer child frontier).
     intros descendant reachable. apply normal.
     eapply rt_trans;[exact reachable|now apply rt_step].
Qed.

Theorem nested_typed_inspection_opening_measure {A} declarations constraints kn root
 (order:A->A->Prop)(wellfounded:well_founded order)(measure:nested_template_request->A)
 (decreases:forall child parent,nested_typed_opening_frontier declarations constraints kn child parent ->
   order(measure child)(measure parent))
 (normal:nested_typed_opening_local_normalization declarations constraints kn root):
 Acc(nested_typed_inspection_descent declarations constraints kn)root.
Proof.
 apply(proj2(nested_typed_inspection_accessibility_split declarations constraints kn root)). split;[|exact normal].
 clear normal. pose proof(wellfounded(measure root))as accessible.
 remember(measure root)as value eqn:measured. revert root measured.
 induction accessible as[value children ih]. intros root measured. subst value.
 constructor. intros child edge. eapply ih;[exact(decreases _ _ edge)|reflexivity].
Qed.

Corollary nested_typed_inspection_opening_rank declarations constraints kn root (rank:nested_template_request->nat)
 (decreases:forall child parent,nested_typed_opening_frontier declarations constraints kn child parent -> rank child<rank parent)
 (normal:nested_typed_opening_local_normalization declarations constraints kn root):
 Acc(nested_typed_inspection_descent declarations constraints kn)root.
Proof.
 eapply nested_typed_inspection_opening_measure;[exact lt_wf|exact decreases|exact normal].
Qed.
Corollary nested_typed_exhaustive_opening_terminates declarations constraints kn instance arities q
 (sources:nested_typed_sources_ready declarations constraints kn)
 (openings:Acc(nested_typed_opening_frontier declarations constraints kn)q)
 (normal:nested_typed_opening_local_normalization declarations constraints kn q)
 (inspected:nested_inspection_request q):
 exists result,graph(nested_typed_exhaustive_body declarations constraints kn instance arities)q result.
Proof.
 eapply nested_typed_inspection_total;[exact sources| |exact inspected].
 apply(proj2(nested_typed_inspection_accessibility_split declarations constraints kn q)). now split.
Qed.

Lemma nested_typed_computation_bound declarations constraints kn child parent :
 nested_typed_computation_descent declarations constraints kn child parent ->
 nested_request_bound child=nested_request_bound parent.
Proof. intros[edge opening]. revert opening. destruct edge;cbn;trivial;discriminate. Qed.

Lemma nested_typed_container_bound declarations constraints kn child parent :
 nested_typed_container_descent declarations constraints kn child parent ->
 nested_bound_lt(nested_request_bound child)(nested_request_bound parent).
Proof.
 intros[edge opening]. revert opening. destruct edge;cbn;try discriminate.
 intros _. now apply nested_bound_admits_lt.
Qed.

Lemma nested_typed_frontier_bound declarations constraints kn child parent :
 nested_typed_opening_frontier declarations constraints kn child parent ->
 nested_bound_lt(nested_request_bound child)(nested_request_bound parent).
Proof.
 intros[boundary[path opening]].
 assert(same:nested_request_bound boundary=nested_request_bound parent).
 { clear opening. induction path as[x y step| |x y z _ first _ second].
   - exact(nested_typed_computation_bound _ _ _ _ _ step).
   - reflexivity.
   - now rw first. }
 rw -same. exact(nested_typed_container_bound _ _ _ _ _ opening).
Qed.

(** Repeated openings terminate for every request. *)
Theorem nested_typed_opening_frontier_wf declarations constraints kn :
 well_founded(nested_typed_opening_frontier declarations constraints kn).
Proof.
 eapply wf_incl;[|exact(wf_inverse_image _ _ _ nested_request_bound nested_bound_lt_wf)].
 intros child parent frontier. exact(nested_typed_frontier_bound _ _ _ _ _ frontier).
Qed.

(** Inspection therefore terminates wherever local computation does. *)
Corollary nested_typed_inspection_bounded_accessible declarations constraints kn root
 (normal:nested_typed_opening_local_normalization declarations constraints kn root):
 Acc(nested_typed_inspection_descent declarations constraints kn)root.
Proof.
 exact(nested_typed_inspection_opening_measure declarations constraints kn root
   nested_bound_lt nested_bound_lt_wf nested_request_bound
   (nested_typed_frontier_bound declarations constraints kn) normal).
Qed.

(** * TemplateNestedPositivityTypedRepresentedInspection *)

Import PCUICNormalComparisonInduction.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICPrimitiveFree.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateNestedPositivityTypedChecker.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
(** Local normalization and representation for production typed openings.
    Original sources retain their comparison evidence through environment
    extension. Repeated-opening accessibility remains a separate hypothesis. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICNormalInjectivity.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateNestedPositivityChecker TemplateDirectPositivity TemplateNestedPositivitySoundness TemplateNestedPositivityReflection TemplateConversion TemplateConversionFoundations TemplateConversionEnvironmentModel PCUICNestedPositivityTransport PCUICNestedPositivitySpec PCUICNestedPositivityNormalization TemplateDirectInductiveCorrectness PCUICNestedPositivityAbstraction.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool Lia Relations Operators_Properties Wellfounded.Inclusion.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversionTranslation TemplateConversionEnvironment.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Lemma nested_typed_computation_old declarations constraints kn child parent:
 nested_typed_computation_descent declarations constraints kn child parent ->
 nested_computation_descent declarations kn child parent.
Proof. intros[edge same]. split;[|exact same]. destruct edge;
 cbn[nested_opens_container]in same;try discriminate;constructor;assumption. Qed.
Lemma nested_typed_computation_accessible declarations constraints kn root:
 Acc(nested_computation_descent declarations kn)root ->
 Acc(nested_typed_computation_descent declarations constraints kn)root.
Proof. eapply Acc_incl. intros child parent;apply nested_typed_computation_old. Qed.
Section Representative.
Context {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ){hretroW:RetroknowledgeWellformed Σ}(assumptions:direct_kernel_assumptions).
Theorem nested_represented_typed_opening Γ name c md body cd marker nrec u args output
 (declared:declared_constructor Σ(mkInd name 0,c)md body cd)
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (marker_free:All(no_ind_occ marker.(inductive_mind))args)
 (abstraction:typed_abstract_nested_constructor (Σ.1,md.(ind_universes))(mkInd name 0)marker(abstract_ind_instance md)nrec
   (firstn nrec(to_extended_list(smash_context [] md.(ind_params))))
   (smash_context [] md.(ind_params))(nested_constructor_source name md body cd)output)
 (represented:nested_represented_source Σ(Γ,tInd(mkInd name 0)u args)):
 nested_represented_source Σ(Γ,nested_constructor_instance u(firstn md.(ind_npars)args)output) /\
 Acc(nested_type_descent Σ)(Γ,nested_constructor_instance u(firstn md.(ind_npars)args)output).
Proof.
 destruct represented as[[entries[base[representative[T[older[typed[same depth]]]]]]]]. split.
 - destruct(nested_declared_typed_opening_sorted wfΣ assumptions entries name c md body cd marker nrec
     base u args representative T output older fresh marker_free declared typed same abstraction)
     as[[field[s[checked aligned]]]].
   apply sq. exists(entries++[{|restoration_marker_head:=marker;restoration_owner_head:=mkInd name 0;
     restoration_omitted_parameters:=firstn nrec(firstn md.(ind_npars)args)|}]),base,field,(tSort s).
   split;[apply All_app_inv;[exact older|constructor;[exact fresh|constructor]]|].
   split;[exact checked|]. split;[|exact depth]. rw nested_restore_markers_app. exact aligned.
 - pose proof(nested_declared_typed_opening_type_accessible wfΣ assumptions entries name c md body cd
     marker nrec base u args representative T output older fresh marker_free declared typed same abstraction)as normal.
   eapply nested_type_accessibility_erasure;[exact normal|apply PCUICPositivitySkeleton.lift_erasure_refl].
Qed.
Theorem nested_represented_typed_open Γ name c md body cd marker nrec u args output
 (bounded:nrec<=md.(ind_npars))(npars:md.(ind_npars)=context_assumptions md.(ind_params))
 (declared:declared_constructor Σ(mkInd name 0,c)md body cd)
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (marker_free:All(no_ind_occ marker.(inductive_mind))args)
 (abstraction:typed_abstract_nested_constructor (Σ.1,md.(ind_universes))(mkInd name 0)marker(abstract_ind_instance md)nrec
   (firstn nrec(to_extended_list(smash_context [] md.(ind_params))))
   (smash_context [] md.(ind_params))(nested_constructor_source name md body cd)output)
 (represented:nested_represented_source Σ(Γ,tInd(mkInd name 0)u args)):
 nested_represented_source Σ((Γ,,,nested_open_context u md nrec args),
   nested_constructor_instance u(nested_open_arguments md nrec args)output) /\
 Acc(nested_type_descent Σ)((Γ,,,nested_open_context u md nrec args),
   nested_constructor_instance u(nested_open_arguments md nrec args)output).
Proof.
 destruct represented as[[entries[base[representative[T[older[typed[same depth]]]]]]]]. split.
 - destruct(nested_declared_typed_open_sorted wfΣ assumptions entries name c md body cd marker nrec
     base u args representative T output older fresh marker_free bounded npars declared typed same abstraction)
     as[[Δ[field[s[lenΔ[checked aligned]]]]]].
   apply sq. exists(nested_lift_entries(md.(ind_npars)-nrec)entries++[{|restoration_marker_head:=marker;restoration_owner_head:=mkInd name 0;
     restoration_omitted_parameters:=firstn nrec(nested_open_arguments md nrec args)|}]),(base,,,Δ),field,(tSort s).
   split;[apply All_app_inv;[exact(nested_lift_entries_fresh _ _ older)|constructor;[exact fresh|constructor]]|].
   split;[exact checked|]. split;[rw nested_restore_markers_app; exact aligned|].
   cbn. rw !app_context_length lenΔ (nested_open_context_length u md nrec args npars). cbn in depth. lia.
 - exact(nested_declared_typed_open_type_accessible wfΣ assumptions entries name c md body cd
     marker nrec base u args representative T output older fresh marker_free bounded npars declared typed same abstraction _).
Qed.
End Representative.
Section Opening.
Context {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ){hretroW:RetroknowledgeWellformed Σ}
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations)
 (kn:kername)(md:mutual_inductive_body)
 (full:global_env_ext)(wfFull:wf full)(extension:extends Σ.1 full.1)
 (assumptions:direct_kernel_assumptions).
Theorem nested_represented_typed_opening_transition_normal signature heads bound rec depth raw ind u args rawmd rawbody marker nrec source output
 (valid:nested_symbolic_signature Σ kn md heads signature)
 (represented:nested_represented_request full signature(nt_argument heads bound rec depth raw))
 (shape:AstUtils.decompose_app raw=(Ast.tInd ind u,args))
 (lookup:template_inductive declarations ind=Some(rawmd,rawbody))
 (opened:nested_raw_open_valid kn depth ind u args rawmd rawbody)
 (fresh:nested_template_freshb declarations kn marker heads args
   (map(nested_template_source ind rawmd)rawbody.(Ast.Env.ind_ctors)))
 (prefix:In nrec(seq(nested_template_prefix kn(firstn rawmd.(Ast.Env.ind_npars)args))
   (S(nested_template_uniform_bound rawmd)-nested_template_prefix kn(firstn rawmd.(Ast.Env.ind_npars)args))))
 (member:In source(map(nested_template_source ind rawmd)rawbody.(Ast.Env.ind_ctors)))
 (abstraction:nested_typed_constructor_abstraction declarations(nested_positivity_environment_of Σ.1)ind(mkInd marker 0)rawmd nrec source output)
 (missing_full:lookup_env full marker=None):
 ∥∑ signature', nested_symbolic_signature Σ kn md ((mkInd marker 0,u)::heads)signature' *
 nested_represented_request full signature'
  (nt_constructor ((mkInd marker 0,u)::heads) (Some (nested_boundary declarations ind u args)) (nested_template_open_flags declarations u rawmd nrec (firstn rawmd.(Ast.Env.ind_npars) args) (rec))
    (rawmd.(Ast.Env.ind_npars)-nrec+depth)(mkInd marker 0)u true
    (Ast.subst0(List.rev(nested_template_open_arguments rawmd nrec(firstn rawmd.(Ast.Env.ind_npars)args)))(subst_instance u output)))∥ /\
 Acc(nested_typed_computation_descent declarations(nested_positivity_environment_of Σ.1)kn)
  (nt_constructor ((mkInd marker 0,u)::heads) (Some (nested_boundary declarations ind u args)) (nested_template_open_flags declarations u rawmd nrec (firstn rawmd.(Ast.Env.ind_npars) args) (rec))
    (rawmd.(Ast.Env.ind_npars)-nrec+depth)(mkInd marker 0)u true
    (Ast.subst0(List.rev(nested_template_open_arguments rawmd nrec(firstn rawmd.(Ast.Env.ind_npars)args)))(subst_instance u output))).
Proof.
 destruct represented as[[Γ[t[depth_eq[erased[saturated represented]]]]]].
 cbn[nested_inspection_term] in erased. cbn[nested_inspection_depth] in depth_eq.
 rw -erased in shape.
 destruct(nested_foreign_field_readback wfΣ translated signature(nested_symbolic_models valid)
   kn depth t ind u args rawmd rawbody saturated shape lookup opened)
 as[container[body[actual[[[[declared block]body_translated]head]arguments]]]].
 pose proof(nested_surface_core_represented full wfFull assumptions Γ t represented)as represented_core.
 pose proof(nested_surface_core_saturated signature t saturated)as saturated_core.
 rw head in represented_core saturated_core. clear represented saturated.
 rename represented_core into represented. rename saturated_core into saturated.
 destruct(nested_translated_block_data _ _ _ block)as[params[abstract_instance npars]].
 pose proof opened as guards. unfold nested_raw_open_valid in guards. cbn zeta in guards.
 apply andb_and in guards as[guards raw_closed].
 apply andb_and in guards as[guards suffix].
 apply andb_and in guards as[guards independent].
 apply andb_and in guards as[guards full_count].
 apply andb_and in guards as[guards parameters].
 apply andb_and in guards as[guards foreign].
 apply andb_and in guards as[single index].
 apply Nat.eqb_eq in index.
 destruct ind as[name idx];cbn in index;subst idx.
 pose proof(nested_template_uniform_bound_parameters rawmd)as count_bound.
 pose proof prefix as bounds. apply in_seq in bounds. destruct bounds as[lower upper].
 assert(bounded:nrec<=container.(ind_npars)) by (rw -npars; lia).
 assert(npars_ctx:container.(ind_npars)=context_assumptions container.(ind_params)).
 { apply Nat.eqb_eq in parameters. rw -npars parameters params. apply trans_context_assumptions. }
 assert(single_source:container.(ind_bodies)=[body]).
 { pose proof(template_translated_block_length _ _ _ block)as dimensions.
   assert(raw_length:#|rawmd.(Ast.Env.ind_bodies)|=1).
   { destruct rawmd.(Ast.Env.ind_bodies)as[|a[|b rest]];cbn in single |- *;try discriminate;reflexivity. }
   rw raw_length in dimensions. pose proof(proj2 declared)as chosen.
   change(nth_error container.(ind_bodies)0=Some body)in chosen.
   destruct container.(ind_bodies)as[|a[|b rest]];cbn in dimensions,chosen|-*;try lia.
   now injection chosen as <-. }
 assert(fresh_actual:nested_template_freshb declarations kn marker heads(map trans actual)
   (map(nested_template_source(mkInd name 0)rawmd)rawbody.(Ast.Env.ind_ctors))).
 { now rw arguments. }
 destruct(nested_selected_fresh_readback translated _ _ _ _ _ fresh_actual)
   as[[[missing current]active]actual_fresh].
 pose proof(nested_symbolic_missing valid marker missing current active)as absent_signature.
 pose proof(nested_symbolic_extend _ _ _ _ _ _ u(ind_realargs body-nrec)valid missing current active)as extended.
 rw(template_translated_inductive_constructors _ _ _ _ _ _ body_translated)map_map single_source in member.
 apply in_map_iff in member. destruct member as[cd[equal selected]].
 apply In_nth_error in selected. destruct selected as[c selected].
 assert(ctor:declared_constructor Σ(mkInd name 0,c)container body cd)by now split.
 destruct(nested_declared_constructor_source_typed(wfΣ:=wfΣ)name container body cd c ctor)as[T typed].
 destruct(on_declared_constructor(wfΣ:=wfΣ)ctor)as[[formed _]_].
 rw -equal in abstraction.
 destruct(nested_original_typed_abstraction_reflect wfΣ assumptions declarations translated name container body cd rawmd
   (mkInd marker 0)nrec output T block(onNpars formed)(proj1 ctor)eq_refl typed abstraction)
   as[[result[abstracted result_erased]]].
 assert(source_saturated:nested_head_saturated signature(nested_constructor_source name container body cd)).
 { exact(env_prop_typing typing_head_saturation(Σ.1,container.(ind_universes))wfΣ _ _ _ typed signature(nested_symbolic_models valid)). }
 assert(actual_saturated:forallb(nested_head_saturated signature)actual).
 { cbn[nested_head_saturated]in saturated. now apply andb_and in saturated as[_ saturated]. }
 assert(field_saturated:nested_head_saturated(nested_signature_add signature(mkInd marker 0)(ind_realargs body-nrec))
  (nested_constructor_instance u(nested_open_arguments container nrec actual)result)).
 { eapply(nested_comparison_instance_saturated(convSpec0 typing)
     (cf:=cf)(gc:=gc)(gcc:=gcc)(Σ:=(Σ.1,container.(ind_universes))));
   [exact wfΣ|exact(nested_symbolic_models valid)| |exact absent_signature|exact abstracted|exact source_saturated|].
   - eapply nested_declared_signature_count;[exact wfΣ|exact(nested_symbolic_models valid)|exact declared].
   - apply nested_open_arguments_saturated. exact actual_saturated. }
 assert(ctor_full:declared_constructor full(mkInd name 0,c)container body cd).
 { eapply weakening_env_declared_constructor;eassumption. }
 assert(extended_abstraction:comparison_abstract_nested_constructor(convSpec0 typing)
   (full.1,container.(ind_universes))(mkInd name 0)(mkInd marker 0)(abstract_ind_instance container)nrec
   (firstn nrec(to_extended_list(smash_context [] container.(ind_params))))
   (smash_context [] container.(ind_params))(nested_constructor_source name container body cd)result).
 { eapply comparison_abstract_nested_constructor_impl;[| |exact abstracted].
   - intros Δ x y A conversion. exact(weakening_env_convSpec0 (Σ.1,container.(ind_universes)) Δ x y A conversion full.1 wfFull extension).
   - intros Δ x y reduced. eapply weakening_env_positivity_reduction;[exact wfFull|exact extension|exact reduced]. }
 destruct(nested_represented_typed_open wfFull assumptions Γ name c container body cd(mkInd marker 0)nrec u actual result
   bounded npars_ctx ctor_full missing_full actual_fresh
   (nested_common_abstraction_to_typed (Σ:=(full.1,container.(ind_universes)))wfFull _ _ _ _ _ _ _ _ extended_abstraction)
   represented)as[field_represented field_normal].
 assert(field_erased:trans(nested_constructor_instance u(nested_open_arguments container nrec actual)result)=
  Ast.subst0(List.rev(nested_template_open_arguments rawmd nrec(firstn rawmd.(Ast.Env.ind_npars)args)))(subst_instance u output)).
 { rw nested_constructor_instance_trans result_erased nested_template_open_arguments_firstn;[rw npars; exact bounded|].
   rw -arguments (nested_template_open_arguments_trans rawmd container nrec actual npars). reflexivity. }
 assert(open_depth:#|Γ,,,nested_open_context u container nrec actual|=(rawmd.(Ast.Env.ind_npars)-nrec+depth)%nat).
 { rw app_context_length (nested_open_context_length u container nrec actual npars_ctx) npars depth_eq. reflexivity. }
 split.
 - apply sq. exists(nested_signature_add signature(mkInd marker 0)(ind_realargs body-nrec)).
   split;[exact extended|]. apply sq. exists(Γ,,,nested_open_context u container nrec actual),
     (nested_constructor_instance u(nested_open_arguments container nrec actual)result).
   split;[exact open_depth|]. split;[exact field_erased|now split].
 - apply nested_typed_computation_accessible. eapply nested_symbolic_type_computation_accessible;
   [exact wfΣ|exact translated|exact(nested_symbolic_models extended)| |exact open_depth|exact field_erased|exact field_saturated].
   eapply nested_type_accessibility_prefix;[exact wfFull|exact extension|exact field_normal].
Qed.
End Opening.
Section Staged.
Context {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ){hretroW:RetroknowledgeWellformed Σ}
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations)
 (kn:kername)(md:mutual_inductive_body)(wfAr:wf(arities_env Σ kn md))
 (assumptions:direct_kernel_assumptions).
Theorem nested_represented_typed_inspection_step child parent
 (edge:nested_typed_inspection_descent declarations(nested_positivity_environment_of Σ.1)kn child parent):
 nested_represented_inspection Σ kn md parent -> nested_represented_inspection Σ kn md child.
Proof.
 intros[[signature[valid represented]]]. pose proof edge as original.
 destruct edge;
 try solve[apply sq;exists signature;split;[exact valid|];
  eapply nested_represented_computation_transition;
  [exact wfΣ|exact translated|exact(nested_symbolic_models valid)|exact wfAr|
   exact (nested_represented_arities_extension kn md)|exact assumptions|
   eapply nested_typed_computation_old;split;[exact original|reflexivity]|exact represented]].
 eapply proj1. eapply nested_represented_typed_opening_transition_normal;
 [exact wfΣ|exact hretroW|exact translated|exact wfAr|exact (nested_represented_arities_extension kn md)|
  exact assumptions|exact valid|exact represented|try eassumption..].
 eapply (nested_selected_marker_arities_missing translated kn md);eassumption.
Qed.
Theorem nested_represented_typed_inspection_path child parent
 (path:clos_refl_trans _ (nested_typed_inspection_descent declarations(nested_positivity_environment_of Σ.1)kn)child parent):
 nested_represented_inspection Σ kn md parent -> nested_represented_inspection Σ kn md child.
Proof.
 induction path;intro represented.
 - eapply nested_represented_typed_inspection_step;eassumption.
 - exact represented.
 - apply IHpath1,IHpath2,represented.
Qed.
(** Every opening starts a locally terminating constructor inspection. This
    follows from the declared source's sort, independently of the sort mode. *)
Theorem nested_represented_typed_opening_computation_accessible child parent
 (edge:nested_typed_container_descent declarations(nested_positivity_environment_of Σ.1)kn child parent)
 (represented:nested_represented_inspection Σ kn md parent):
 Acc(nested_typed_computation_descent declarations(nested_positivity_environment_of Σ.1)kn)child.
Proof.
 destruct represented as[[signature[valid represented]]].
 destruct edge as[edge opening]. destruct edge;
 cbn[nested_opens_container]in opening;try discriminate opening.
 eapply proj2. eapply nested_represented_typed_opening_transition_normal;
 [exact wfΣ|exact hretroW|exact translated|exact wfAr|exact (nested_represented_arities_extension kn md)|
  exact assumptions|exact valid|exact represented|try eassumption..].
 eapply (nested_selected_marker_arities_missing translated kn md);eassumption.
Qed.
Theorem nested_represented_typed_inspection_computation_step child parent
 (edge:nested_typed_inspection_descent declarations(nested_positivity_environment_of Σ.1)kn child parent)
 (represented:nested_represented_inspection Σ kn md parent)
 (normal:Acc(nested_typed_computation_descent declarations(nested_positivity_environment_of Σ.1)kn)parent):
 Acc(nested_typed_computation_descent declarations(nested_positivity_environment_of Σ.1)kn)child.
Proof.
 destruct(nested_opens_container child parent)eqn:opens.
 - eapply nested_represented_typed_opening_computation_accessible;[split;eassumption|exact represented].
 - eapply Acc_inv;[exact normal|split;eassumption].
Qed.
Theorem nested_represented_typed_inspection_normal_path child parent
 (path:clos_refl_trans _ (nested_typed_inspection_descent declarations(nested_positivity_environment_of Σ.1)kn)child parent):
 nested_represented_inspection Σ kn md parent ->
 Acc(nested_typed_computation_descent declarations(nested_positivity_environment_of Σ.1)kn)parent ->
 Acc(nested_typed_computation_descent declarations(nested_positivity_environment_of Σ.1)kn)child.
Proof.
 induction path;intros represented normal.
 - eapply nested_represented_typed_inspection_computation_step;eassumption.
 - exact normal.
 - apply IHpath1.
   + eapply nested_represented_typed_inspection_path;[exact path2|exact represented].
   + exact(IHpath2 represented normal).
Qed.
Theorem nested_represented_typed_opening_normalization_from_root root
 (represented:nested_represented_inspection Σ kn md root)
 (normal:Acc(nested_typed_computation_descent declarations(nested_positivity_environment_of Σ.1)kn)root):
 nested_typed_opening_local_normalization declarations(nested_positivity_environment_of Σ.1)kn root.
Proof.
 intros node path. eapply nested_represented_typed_inspection_normal_path;
 [|exact represented|exact normal].
 clear represented normal. induction path.
 - apply clos_t_clos_rt. eapply nested_typed_frontier_inspection_path;exact H.
 - apply rt_refl.
 - eapply rt_trans;eassumption.
Qed.
Theorem nested_represented_typed_inspection_opening_iff_from_root root
 (represented:nested_represented_inspection Σ kn md root)
 (normal:Acc(nested_typed_computation_descent declarations(nested_positivity_environment_of Σ.1)kn)root):
 Acc(nested_typed_inspection_descent declarations(nested_positivity_environment_of Σ.1)kn)root <->
 Acc(nested_typed_opening_frontier declarations(nested_positivity_environment_of Σ.1)kn)root.
Proof.
 rw nested_typed_inspection_accessibility_split. split;[tauto|].
 intro openings. split;[exact openings|].
 exact(nested_represented_typed_opening_normalization_from_root root represented normal).
Qed.
Theorem nested_typed_constructor_inspection_local_production Γ source T q ind
 (fresh:lookup_env Σ kn=None)
 (shape:nested_constructor_telescope ind source)
 (typed:typing(arities_env Σ kn md)Γ source T)
 (depth:#|Γ|=nested_inspection_depth q)(erased:trans source=nested_inspection_term q):
 Acc(nested_typed_computation_descent declarations(nested_positivity_environment_of Σ.1)kn)q.
Proof.
 pose proof(nested_arities_symbolic_signature wfΣ kn md wfAr fresh)as signature.
 destruct(kernel_injectivity assumptions(arities_env Σ kn md)wfAr)as[injectivity].
 destruct(kernel_normalization assumptions(arities_env Σ kn md)wfAr)as[normalization].
 destruct(kernel_comparison assumptions(arities_env Σ kn md)wfAr)as[comparison].
 apply nested_typed_computation_accessible. eapply nested_symbolic_type_computation_accessible;
 [exact wfΣ|exact translated|exact(nested_symbolic_models signature)| |exact depth|exact erased|].
 - eapply nested_type_accessibility_prefix;[exact wfAr|exact (nested_represented_arities_extension kn md)|].
   exact(nested_constructor_type_accessible wfAr injectivity (comparison_neutral_injectivity comparison) normalization comparison ind Γ source T shape typed).
 - exact(nested_typed_head_saturated wfAr typed).
Qed.
End Staged.

(** * TemplateNestedPositivityTypedTotalReflection *)

Set Default Goal Selector "1".
Import PCUICToTemplateOccurrence.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateDirectPositivity PartialFixpoint.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICPrimitiveFree.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
(** Discharge all original helper obligations from existing kernel resources.
    The remaining hypotheses concern only the actual typed inspection graph. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping PCUICGlobalEnv PCUICClosed PCUICCaseInstantiation.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICNormalInjectivity.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversion TemplateConversionFoundations TemplateConversionEnvironmentModel TemplateNestedPositivityChecker TemplateNestedPositivitySoundness TemplateNestedPositivityReflection PCUICNestedPositivitySpec TemplateNestedPositivityTypedChecker TemplateDirectInductiveCorrectness PartialFixpoint.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool Lia.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICWeakeningEnvTyp.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversionTranslation TemplateConversionEnvironment.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Local Open Scope type_scope.
Section Sources.
Context {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ){hretroW:RetroknowledgeWellformed Σ}(kernel:direct_kernel_assumptions)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations).
Lemma nested_typed_opened_sources_ready
 kn depth ind u args rawmd rawbody
 (lookup:template_inductive declarations ind=Some(rawmd,rawbody))
 (opened:nested_raw_open_valid kn depth ind u args rawmd rawbody) marker nrec :
 All(fun source=>
   (exists output,nested_typed_abstraction declarations(nested_typed_container_reader declarations(nested_positivity_environment_of Σ.1)rawmd)
     ind marker(nested_template_instance rawmd)nrec(nested_typed_parameter_context rawmd.(Ast.Env.ind_params))
     (firstn nrec(map Ast.tRel(List.rev(seq 0 rawmd.(Ast.Env.ind_npars)))))source ↦ output)/\
   (exists outputs,nested_typed_candidates declarations(nested_typed_container_reader declarations(nested_positivity_environment_of Σ.1)rawmd)
     ind marker(nested_template_instance rawmd)nrec(nested_typed_parameter_context rawmd.(Ast.Env.ind_params))
     (firstn nrec(map Ast.tRel(List.rev(seq 0 rawmd.(Ast.Env.ind_npars)))))source ↦ outputs))
 (map(nested_template_source ind rawmd)rawbody.(Ast.Env.ind_ctors)).
Proof.
 destruct(nested_inductive_lookup_reflect translated _ _ _ lookup)
   as [container [body [[declared block] body_translated]]].
 unfold nested_raw_open_valid in opened. cbn zeta in opened.
 apply andb_and in opened as [opened _]. apply andb_and in opened as [opened _].
 apply andb_and in opened as [opened _]. apply andb_and in opened as [opened _].
 apply andb_and in opened as [opened _]. apply andb_and in opened as [opened _].
 apply andb_and in opened as [single index]. apply Nat.eqb_eq in index.
 destruct ind as [name idx]; cbn in index; subst idx.
 assert(single_source:container.(ind_bodies)=[body]).
 { pose proof(template_translated_block_length _ _ _ block) as dimensions.
   assert(raw_length:#|rawmd.(Ast.Env.ind_bodies)|=1).
   { destruct rawmd.(Ast.Env.ind_bodies) as [|a [|b rest]]; cbn in single |- *; try discriminate; reflexivity. }
   rw raw_length in dimensions. pose proof(proj2 declared) as present.
   change(nth_error container.(ind_bodies) 0=Some body) in present.
   destruct container.(ind_bodies) as [|a [|b rest]]; cbn in dimensions,present |- *; try lia.
   now injection present as <-. }
 pose proof(nested_declared_body_sources_typed (wfΣ:=wfΣ) name container body declared) as typed_sources.
 rw(template_translated_inductive_constructors _ _ _ _ _ _ body_translated)map_map single_source.
 apply All_map. eapply All_impl;[exact typed_sources|]. intros cd[T typed].
 eapply nested_original_typed_helpers_total;[exact wfΣ|exact hretroW|exact kernel|exact translated|exact block| |exact declared|reflexivity|exact typed].
 symmetry. exact(declared_minductive_ind_npars(wfΣ:=wfΣ)(proj1 declared)).
Qed.

Lemma nested_kernel_sources_ready kn : nested_typed_sources_ready declarations(nested_positivity_environment_of Σ.1)kn.
Proof. intros depth ind u args md body lookup opened marker nrec.
 exact(nested_typed_opened_sources_ready kn depth ind u args md body lookup opened marker nrec). Qed.

Theorem nested_kernel_inspection_terminates kn instance arities q
 (accessible:Acc(nested_typed_inspection_descent declarations(nested_positivity_environment_of Σ.1)kn)q)
 (inspected:nested_inspection_request q):
 exists result,template_nested_typed_exhaustive declarations(nested_positivity_environment_of Σ.1)kn instance arities q ↦ result.
Proof.
 destruct(nested_typed_inspection_total declarations(nested_positivity_environment_of Σ.1)kn instance arities
   (nested_kernel_sources_ready kn)q accessible inspected)as[result executed].
 exists result. now apply computational_pfix_graph_iff.
Qed.
Theorem nested_kernel_opening_terminates kn instance arities q
 (openings:Acc(nested_typed_opening_frontier declarations(nested_positivity_environment_of Σ.1)kn)q)
 (normal:nested_typed_opening_local_normalization declarations(nested_positivity_environment_of Σ.1)kn q)
 (inspected:nested_inspection_request q):
 exists result,template_nested_typed_exhaustive declarations(nested_positivity_environment_of Σ.1)kn instance arities q ↦ result.
Proof.
 apply nested_kernel_inspection_terminates;[|exact inspected].
 apply(proj2(nested_typed_inspection_accessibility_split _ _ _ _)). now split.
Qed.
End Sources.

(** * TemplateNestedPositivityTypedOpeningCertificate *)

Import PCUICAstUtils PCUICClosed PCUICCaseInstantiation PCUICPositivityReduction PCUICGlobalEnv PCUICNestedPositivity.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICClosedTyp.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplateOccurrence.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateNestedPositivitySoundness TemplateNestedPositivityChecker TemplateConversionSimulations TemplateNestedPositivityReflection PCUICNestedPositivitySpec PCUICNestedPositivityTransport PCUICNestedPositivityAbstraction TemplateDirectConstructorCheck TemplateConstructorReadback PartialFixpoint PCUICNestedPositivityNormalization TemplateDirectPositivity TemplateNestedPositivityCompleteness.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Lia.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import DepElim.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICPrimitiveFree.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
(** The production block checker terminates. All helper and local-computation
    premises are derived from the existing kernel contract, including for
    SProp; repeated openings are accessible because each opening lowers the
    boundary bound of its request ([nested_typed_opening_frontier_wf]). *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping PCUICGuardSpecification.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversion TemplateConversionFoundations TemplateConversionEnvironmentModel TemplateNestedPositivitySoundness TemplateNestedPositivityReflection TemplateBlockReadback TemplateIndCheck TemplateNestedPositivityChecker TemplateDirectInductiveCorrectness TemplateNestedPositivityTypedChecker.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool Program.Equality.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Equations.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICWeakeningEnvTyp.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversionTranslation TemplateConversionEnvironment.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Certificate.
Context {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ){hretroW:RetroknowledgeWellformed Σ}
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations)
 (kn:kername)(md:mutual_inductive_body)(wfAr:wf(arities_env Σ kn md))(fresh:lookup_env Σ kn=None)
 (assumptions:direct_kernel_assumptions).
Lemma nested_typed_checked_constructor_represented rawmd i raw cd
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (input:nested_typed_constructor_input(Σ:=Σ)kn md i raw cd):
 nested_represented_inspection Σ kn md(nested_constructor_request kn rawmd i raw).
Proof.
 destruct input as[[[T typed]encoded]shape].
 unfold nested_constructor_request. rw instance bodycount -encoded.
 destruct(translated_constructor_naming kn #|md.(ind_bodies)| #|md.(ind_params)|
  (abstract_ind_instance md)cd)as[args[indices erased]]. rw erased.
 eapply nested_typed_initial_inspection;
 [exact wfΣ|exact wfAr|exact fresh|reflexivity|exact typed|reflexivity|reflexivity].
Qed.
Lemma nested_typed_checked_constructor_local rawmd i raw cd
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (input:nested_typed_constructor_input(Σ:=Σ)kn md i raw cd):
 Acc(nested_typed_computation_descent declarations(nested_positivity_environment_of Σ.1)kn)(nested_constructor_request kn rawmd i raw).
Proof.
 destruct input as[[[T typed]encoded]shape].
 unfold nested_constructor_request. rw instance bodycount -encoded.
 destruct(translated_constructor_naming kn #|md.(ind_bodies)| #|md.(ind_params)|
  (abstract_ind_instance md)cd)as[args[indices erased]]. rw erased.
 eapply nested_typed_constructor_inspection_local_production;
 [exact wfΣ|exact translated|exact wfAr|exact assumptions|exact fresh|exact shape|exact typed|reflexivity|reflexivity].
Qed.
Theorem nested_typed_checked_constructor_opening_local_normalization rawmd i raw cd
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (input:nested_typed_constructor_input(Σ:=Σ)kn md i raw cd):
 nested_typed_opening_local_normalization declarations(nested_positivity_environment_of Σ.1)kn(nested_constructor_request kn rawmd i raw).
Proof.
 eapply nested_represented_typed_opening_normalization_from_root;
 [exact wfΣ|exact hretroW|exact translated|exact wfAr|exact assumptions| |].
 - exact(nested_typed_checked_constructor_represented rawmd i raw cd instance bodycount input).
 - exact(nested_typed_checked_constructor_local rawmd i raw cd instance bodycount input).
Qed.
Lemma nested_typed_checked_constructors_opening_accessibility rawmd i raws constructors
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (inputs:All2(nested_typed_constructor_input(Σ:=Σ)kn md i)raws constructors):
 All(fun raw=>Acc(nested_typed_inspection_descent declarations(nested_positivity_environment_of Σ.1)kn)(nested_constructor_request kn rawmd i raw))raws.
Proof.
 induction inputs as[|raw cd raws cds input inputs ih].
 - constructor.
 - constructor;[|exact ih].
   apply(proj2(nested_represented_typed_inspection_opening_iff_from_root wfΣ translated kn md wfAr assumptions
    (nested_constructor_request kn rawmd i raw)
    (nested_typed_checked_constructor_represented rawmd i raw cd instance bodycount input)
    (nested_typed_checked_constructor_local rawmd i raw cd instance bodycount input))). apply nested_typed_opening_frontier_wf.
Qed.
Lemma nested_typed_checked_bodies_opening_accessibility rawmd start raws bodies
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (inputs:All2i(fun i raw body=>All2(nested_typed_constructor_input(Σ:=Σ)kn md i)
  raw.(Ast.Env.ind_ctors)body.(ind_ctors))start raws bodies):
 Alli(fun i body=>All(fun raw=>Acc(nested_typed_inspection_descent declarations(nested_positivity_environment_of Σ.1)kn)
  (nested_constructor_request kn rawmd i raw))body.(Ast.Env.ind_ctors))start raws.
Proof.
 induction inputs as[|start raw body raws bodies head inputs ih].
 - constructor.
 - constructor.
   + eapply nested_typed_checked_constructors_opening_accessibility;eassumption.
   + eapply ih;eassumption.
Qed.
Lemma nested_typed_checked_constructors_terminate rawmd arities i raws constructors
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (inputs:All2(nested_typed_constructor_input(Σ:=Σ)kn md i)raws constructors):
 exists result,nested_typed_exhaustive_check_constructors declarations(nested_positivity_environment_of Σ.1)kn rawmd arities i raws ↦ result.
Proof.
 induction inputs as[|raw cd raws cds input inputs ih].
 - exists true;apply hasdef_ret.
 - assert(normal:nested_typed_opening_local_normalization declarations(nested_positivity_environment_of Σ.1)kn
     (nested_constructor_request kn rawmd i raw)).
   { eapply nested_typed_checked_constructor_opening_local_normalization;eassumption. }
   destruct(nested_kernel_opening_terminates wfΣ assumptions translated kn(nested_template_instance rawmd)arities
     (nested_constructor_request kn rawmd i raw)(nested_typed_opening_frontier_wf _ _ _ _)normal I)as[[|] checked].
   + destruct ih as[result rest]. exists result.
     cbn[nested_typed_exhaustive_check_constructors]. eapply hasdef_bind;[exact checked|exact rest].
   + exists false. cbn[nested_typed_exhaustive_check_constructors].
     eapply hasdef_bind;[exact checked|apply hasdef_ret].
Qed.
Lemma nested_typed_checked_bodies_terminate rawmd arities start raws bodies
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (inputs:All2i(fun i raw body=>All2(nested_typed_constructor_input(Σ:=Σ)kn md i)
   raw.(Ast.Env.ind_ctors)body.(ind_ctors))start raws bodies):
 exists result,nested_typed_exhaustive_check_bodies declarations(nested_positivity_environment_of Σ.1)kn rawmd arities start raws ↦ result.
Proof.
 induction inputs as[|i raw body raws bodies input inputs ih].
 - exists true;apply hasdef_ret.
 - destruct(nested_typed_checked_constructors_terminate rawmd arities i _ _ instance bodycount input)as[[|] checked].
   + destruct ih as[result rest]. exists result.
     cbn[nested_typed_exhaustive_check_bodies]. eapply hasdef_bind;[exact checked|exact rest].
   + exists false. cbn[nested_typed_exhaustive_check_bodies].
     eapply hasdef_bind;[exact checked|apply hasdef_ret].
Qed.
Theorem nested_typed_checked_block_domain rawmd
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (inputs:All2i(fun i raw body=>All2(nested_typed_constructor_input(Σ:=Σ)kn md i)
   raw.(Ast.Env.ind_ctors)body.(ind_ctors))0 rawmd.(Ast.Env.ind_bodies)md.(ind_bodies)):
 defined(template_nested_typed_positive_block declarations(nested_positivity_environment_of Σ.1)kn rawmd).
Proof.
 destruct(nested_typed_checked_bodies_terminate rawmd
   (map(fun body=>(rawmd.(Ast.Env.ind_npars)+template_assumptions body.(Ast.Env.ind_indices))%nat)rawmd.(Ast.Env.ind_bodies))
   _ _ _ instance bodycount inputs)
   as[result[domain execution]]. exact domain.
Qed.
End Certificate.
