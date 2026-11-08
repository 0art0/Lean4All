(* Distributed under the terms of the MIT license. *)
(** The nested worker preserves acceptance of ordinary positive constructors. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping
 PCUICPositivityReduction PCUICTelescopeWf PCUICAnnotatedSpine.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivity TemplateNestedPositivityReduction
 TemplateNestedPositivityReductionSimulation TemplateDirectPositivity TemplateDirectPositivityCompleteness
 TemplateDirectBlockPositivity TemplateDirectConstructorCheck TemplateBlockReadback
 TemplateConversionSimulations TemplateConversionFoundations TemplateConversionEnvironmentModel
 PCUICPositivityTypedReduction PCUICPositivityStaged PCUICPositivityReduce PartialFixpointGraph.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityExhaustive TemplateNestedPositivityExhaustiveCompleteness TemplateNestedPositivityOrdinaryCompleteness.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require PCUICConversionBoundary.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Local Open Scope type_scope.
Import TemplateConversionTranslation TemplateConversionSimulation.

Section Completeness.
Context {cf:checker_flags} {gc:GuardChecker} {gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext} (wfΣ:wf Σ) (hInj:Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm:PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ)
 {declarations:Ast.Env.global_declarations} (view:template_environment_view Σ declarations)
 (kn:kername) (md:mutual_inductive_body).
Let worker := nested_exhaustive_body declarations kn (abstract_ind_instance md) (map ind_realargs md.(ind_bodies)).



Lemma nested_exhaustive_ordinary_reduction_complete heads bound (closed:nested_opened kn heads=false) Γ t result (red:positivity_reduction Σ Γ t result) :
 forall T, typing Σ Γ t T -> graph worker (nt_argument heads bound #|Γ| (trans result)) true ->
 graph worker (nt_argument heads bound #|Γ| (trans t)) true.
Proof.
 induction red as [t|t u v reduction red ih]; intros T typed accepted; [exact accepted|].
 eapply nested_exhaustive_argument_step_complete.
 - rw (nested_inspection_reduct_unopened _ _ _ _ closed). exact(nested_positivity_step_trans wfΣ hInj hNorm view _ _ _ reduction _ typed).
 - exact(ih _ (positivity_step_typing wfΣ hInj hHeads hNorm _ _ _ reduction _ typed).1 accepted).
Qed.

Theorem nested_exhaustive_ordinary_argument_complete heads bound (closed:nested_opened kn heads=false) Γ t (positive:positive_cstr_arg Σ kn md Γ t) :
 forall T, typing Σ Γ t T -> graph worker (nt_argument heads bound #|Γ| (trans t)) true.
Proof.
 induction positive as
   [Γ ty free|Γ args ind body count free declared|Γ na s b ty ty' T positive ih|
    Γ na sa sb ty ty' free positive ih|Γ ty ty' reduction positive ih|Γ s s' ty positive ih]; intros result_type typed.
 - unfold graph,worker. cbn[nested_exhaustive_body]. unfold nested_exhaustive_argument_body, nested_exhaustive_argument_body_with.
   rw (nested_absent_trans _ _ _ free). constructor.
 - cbn[trans]. apply nested_exhaustive_argument_occurrence_complete.
   + exact(proj1 declared).
   + exact(direct_positive_occurrence_complete kn md Γ ind args body count free declared).
   + exact(nested_free_arguments kn _ _ free).
 - eapply nested_exhaustive_argument_step_complete.
   + rw (nested_inspection_reduct_unopened _ _ _ _ closed). exact(nested_positivity_step_trans wfΣ hInj hNorm view _ _ _ (pos_zeta Σ Γ na s b ty ty' T) _ typed).
   + exact(ih _ (positivity_step_typing wfΣ hInj hHeads hNorm _ _ _ (pos_zeta Σ Γ na s b ty ty' T) _ typed).1).
 - pose proof(ih _ (inversion_Prod_codom typed)) as accepted.
   unfold graph,worker. cbn[nested_exhaustive_body]. unfold nested_exhaustive_argument_body, nested_exhaustive_argument_body_with.
   destruct(nested_template_absent kn #|Γ| (trans(tProd na sa sb ty ty'))); [constructor|].
   cbn[trans]. rw (nested_absent_trans _ _ _ free).
   apply orec_returns_graph. eapply returns_call; [exact accepted|constructor].
 - eapply nested_exhaustive_ordinary_reduction_complete; [exact closed|exact reduction|exact typed|].
   exact(ih _ (positivity_reduction_typing wfΣ hInj hHeads hNorm _ _ _ reduction _ typed)).
 - cbn [trans]. exact (ih _ (PCUICConversionBoundary.inversion_tUp typed).1).
Qed.
Theorem nested_exhaustive_ordinary_constructor_complete heads bound (closed:nested_opened kn heads=false) reduce i Γ t
 (positive:positive_cstr Σ kn md i Γ t) :
 forall T, typing Σ Γ t T ->
 graph worker (nt_constructor heads bound #|Γ| (mkInd kn i) (abstract_ind_instance md) reduce (trans t)) true.
Proof.
 induction positive as [Γ args free|Γ na s b ty ty' T positive ih|Γ na sa sb ty ty' argument positive ih];
 intros result_type typed.
 - pose proof(nested_free_arguments kn _ _ free) as absent.
   unfold graph,worker. cbn[nested_exhaustive_body]. unfold nested_template_constructor_body.
   cbn[trans]. destruct args; cbn[map Ast.mkApps AstUtils.decompose_app] in absent |- *;
     rw !eqb_refl absent; constructor.
 - pose proof(ih _ (positivity_step_typing wfΣ hInj hHeads hNorm _ _ _
     (pos_zeta Σ Γ na s b ty ty' T) _ typed).1) as accepted.
   unfold graph,worker. cbn[nested_exhaustive_body nested_template_constructor_body trans].
   rw -(trans_subst ty' [b] 0).
   apply orec_returns_graph. eapply returns_call; [exact accepted|constructor].
 - pose proof(nested_exhaustive_ordinary_argument_complete heads bound closed _ _ argument _
     (unlift_TypUniv(annotated_prod_decl typed))) as domain.
   pose proof(ih _ (inversion_Prod_codom typed)) as codomain.
   unfold graph,worker. cbn[nested_exhaustive_body nested_template_constructor_body trans].
   apply orec_returns_graph. eapply returns_call; [exact domain|].
   eapply returns_call; [exact codomain|constructor].
Qed.

Corollary template_nested_exhaustive_ordinary_argument_complete Γ t T
 (typed:typing Σ Γ t T) (positive:positive_cstr_arg Σ kn md Γ t) :
 template_nested_exhaustive_argument declarations kn (abstract_ind_instance md)
   (map ind_realargs md.(ind_bodies)) #|Γ| (trans t) ↦ true.
Proof.
 apply template_nested_exhaustive_graph_value.
 exact(nested_exhaustive_ordinary_argument_complete [] None eq_refl _ _ positive _ typed).
Qed.

Corollary template_nested_exhaustive_ordinary_constructor_complete i t T
 (typed:typing Σ [] t T) (positive:positive_cstr Σ kn md i [] t) :
 template_nested_exhaustive_constructor declarations kn (abstract_ind_instance md)
   (map ind_realargs md.(ind_bodies)) i (trans t) ↦ true.
Proof.
 apply template_nested_exhaustive_graph_value.
 exact(nested_exhaustive_ordinary_constructor_complete [] None eq_refl false _ _ _ positive _ typed).
Qed.
(** Compatibility with the constructor evidence produced by SafeChecker.
    No normalization premise is needed for these successful executions. *)
Theorem template_nested_exhaustive_ordinary_checked_constructors_complete rawmd i cds datas
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (inputs:All2 (direct_positive_constructor_input Σ kn #|rawmd.(Ast.Env.ind_bodies)|
   #|md.(ind_params)| (abstract_ind_instance md)) cds datas)
 (positive:All(fun cd=>positive_cstr Σ kn md i [] cd.(cstr_type)) cds) :
 nested_exhaustive_check_constructors declarations kn rawmd (map ind_realargs md.(ind_bodies))
   i (map direct_constructor_checked datas) ↦ true.
Proof.
 induction inputs as [|cd data cds datas [[[s typed] encoded] shaped] inputs ih]; [apply hasdef_ret|].
 destruct(All_uncons positive) as [head tail].
 cbn[map nested_exhaustive_check_constructors]. rw instance -encoded.
 destruct(translated_constructor_naming kn #|rawmd.(Ast.Env.ind_bodies)| #|md.(ind_params)|
   (abstract_ind_instance md) cd) as [args [indices erased]]. rw erased.
 eapply hasdef_bind.
 - exact(template_nested_exhaustive_ordinary_constructor_complete i _ _ typed head).
 - exact(ih tail).
Qed.
End Completeness.
