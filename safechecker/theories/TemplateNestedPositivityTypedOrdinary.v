(* Distributed under the terms of the MIT license. *)
(** The nested worker preserves acceptance of ordinary positive constructors. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping
 PCUICPositivityReduction PCUICTelescopeWf PCUICAnnotatedSpine.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityCaptureBridge TemplateNestedPositivity TemplateNestedPositivityReduction
 TemplateNestedPositivityReductionSimulation TemplateDirectPositivity TemplateDirectPositivityCompleteness
 TemplateDirectBlockPositivity TemplateDirectConstructorCheck TemplateBlockReadback
 TemplateConversionSimulations TemplateConversionFoundations TemplateConversionEnvironmentModel
 PCUICPositivityTypedReduction PCUICPositivityStaged PCUICPositivityReduce PartialFixpoint PartialFixpointGraph.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityExhaustive TemplateNestedPositivityTypedExhaustive TemplateNestedPositivityOrdinaryCompleteness.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Local Open Scope type_scope.
Import TemplateConversionTranslation TemplateConversionSimulation.

Section RawStep.
Context (constraints:nested_positivity_environment)(declarations:Ast.Env.global_declarations) (kn:kername) (instance:Instance.t) (arities:list nat).
Let worker := nested_typed_exhaustive_body declarations constraints kn instance arities.
Lemma nested_typed_argument_step_complete heads bound rec depth t next
 (reduced:nested_inspection_reduct declarations kn heads t=Some next)
 (accepted:graph worker (nt_argument heads bound rec depth next) true) :
 graph worker (nt_argument heads bound rec depth t) true.
Proof.
 pose proof(nested_template_reduct_selected _ _ _ (nested_inspection_reduct_selected _ _ _ _ _ reduced)) as selected.
 unfold graph. apply orec_returns_graph.
 change(orec_returns worker (nested_exhaustive_argument_body_with declarations (nested_declared_set declarations) kn instance arities (nested_typed_constructor_search declarations constraints) heads bound rec depth t) true).
 unfold nested_exhaustive_argument_body_with.
 destruct(nested_template_absent kn depth t); [constructor|].
 assert(fallback:orec_returns worker
   (let '(head,args):=AstUtils.decompose_app t in
    match head with
    | Ast.tInd ind u=>
      if existsb(fun h=>eqb h (ind,u)) heads then o_ret(forallb(nested_template_absent kn depth) args)
      else if eqb ind.(inductive_mind) kn then
        o_ret(direct_positive_occurrence kn instance arities t && forallb(nested_template_absent kn depth) args)
      else nested_exhaustive_open_with declarations kn (nested_typed_constructor_search declarations constraints) heads bound rec depth ind u args
    | _=>match nested_inspection_reduct declarations kn heads t with
      | Some next=>nested_template_call(nt_argument heads bound rec depth next) o_ret
      | None=>o_ret false end end) true).
 { destruct(AstUtils.decompose_app t) as [head args] eqn:shape.
   destruct head; try (rw reduced; eapply returns_call; [exact accepted|constructor]).
   rw (nested_inductive_reduct_none _ _ _ _ _ shape) in selected. discriminate. }
 destruct t; try exact fallback.
 - cbn[direct_positivity_reduct] in selected. discriminate.
Qed.
Lemma nested_typed_argument_occurrence_complete heads bound rec depth ind u args
 (current:ind.(inductive_mind)=kn)
 (occurs:direct_positive_occurrence kn instance arities (Ast.mkApps(Ast.tInd ind u) args)=true)
 (absent:forallb(nested_template_absent kn depth) args=true) :
 graph worker (nt_argument heads bound rec depth (Ast.mkApps(Ast.tInd ind u) args)) true.
Proof.
 unfold graph. apply orec_returns_graph.
 change(orec_returns worker (nested_exhaustive_argument_body_with declarations (nested_declared_set declarations) kn instance arities (nested_typed_constructor_search declarations constraints) heads bound rec depth
   (Ast.mkApps(Ast.tInd ind u) args)) true).
 unfold nested_exhaustive_argument_body_with.
 destruct(nested_template_absent kn depth (Ast.mkApps(Ast.tInd ind u) args)); [constructor|].
 destruct args as [|a args]; cbn[Ast.mkApps AstUtils.decompose_app] in occurs |- *.
 all: destruct(existsb(fun h=>eqb h (ind,u)) heads); [rw absent; constructor|].
 all: rw current eqb_refl occurs absent; constructor.
Qed.
End RawStep.
Section Completeness.
Context {cf:checker_flags} {gc:GuardChecker} {gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext} (wfΣ:wf Σ) (hInj:Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 {declarations:Ast.Env.global_declarations} (view:template_environment_view Σ declarations)
 (constraints:nested_positivity_environment)(kn:kername) (md:mutual_inductive_body).
Let worker := nested_typed_exhaustive_body declarations constraints kn (abstract_ind_instance md) (map ind_realargs md.(ind_bodies)).



Lemma nested_typed_exhaustive_ordinary_reduction_complete heads bound rec (closed:nested_opened kn heads=false) Γ t result (red:positivity_reduction Σ Γ t result) :
 forall T, typing Σ Γ t T -> graph worker (nt_argument heads bound rec #|Γ| (trans result)) true ->
 graph worker (nt_argument heads bound rec #|Γ| (trans t)) true.
Proof.
 induction red as [t|t u v reduction red ih]; intros T typed accepted; [exact accepted|].
 eapply nested_typed_argument_step_complete.
 - rw (nested_inspection_reduct_unopened _ _ _ _ closed). exact(nested_positivity_step_trans wfΣ view _ _ _ reduction _ typed).
 - exact(ih _ (positivity_step_typing wfΣ hInj hHeads _ _ _ reduction _ typed).1 accepted).
Qed.

Theorem nested_typed_exhaustive_ordinary_argument_complete heads bound (closed:nested_opened kn heads=false) Γ t (positive:positive_cstr_arg Σ kn md Γ t) :
 forall rec T, typing Σ Γ t T -> graph worker (nt_argument heads bound rec #|Γ| (trans t)) true.
Proof.
 induction positive as
   [Γ ty free|Γ args ind body count free declared|Γ na s b ty ty' T positive ih|
    Γ na sa sb ty ty' free positive ih|Γ ty ty' reduction positive ih]; intros rec result_type typed.
 - unfold graph,worker. cbn[nested_typed_exhaustive_body]. unfold nested_exhaustive_argument_body_with.
   rw (nested_absent_trans _ _ _ free). constructor.
 - cbn[trans]. apply nested_typed_argument_occurrence_complete.
   + exact(proj1 declared).
   + exact(direct_positive_occurrence_complete kn md Γ ind args body count free declared).
   + exact(nested_free_arguments kn _ _ free).
 - eapply nested_typed_argument_step_complete.
   + rw (nested_inspection_reduct_unopened _ _ _ _ closed). exact(nested_positivity_step_trans wfΣ view _ _ _ (pos_zeta Σ Γ na s b ty ty' T) _ typed).
   + exact(ih _ _ (positivity_step_typing wfΣ hInj hHeads _ _ _ (pos_zeta Σ Γ na s b ty ty' T) _ typed).1).
 - pose proof(ih (nested_template_recursive declarations (trans ty) :: rec) _ (inversion_Prod_codom typed)) as accepted.
   unfold graph,worker. cbn[nested_typed_exhaustive_body]. unfold nested_exhaustive_argument_body_with.
   destruct(nested_template_absent kn #|Γ| (trans(tProd na sa sb ty ty'))); [constructor|].
   cbn[trans]. rw (nested_absent_trans _ _ _ free).
   apply orec_returns_graph. eapply returns_call; [exact accepted|constructor].
 - eapply nested_typed_exhaustive_ordinary_reduction_complete; [exact closed|exact reduction|exact typed|].
   exact(ih _ _ (positivity_reduction_typing wfΣ hInj hHeads _ _ _ reduction _ typed)).
Qed.
Theorem nested_typed_exhaustive_ordinary_constructor_complete heads bound (closed:nested_opened kn heads=false) reduce i Γ t
 (positive:positive_cstr Σ kn md i Γ t) :
 forall rec T, typing Σ Γ t T ->
 graph worker (nt_constructor heads bound rec #|Γ| (mkInd kn i) (abstract_ind_instance md) reduce (trans t)) true.
Proof.
 induction positive as [Γ args free|Γ na s b ty ty' T positive ih|Γ na sa sb ty ty' argument positive ih];
 intros rec result_type typed.
 - pose proof(nested_free_arguments kn _ _ free) as absent.
   unfold graph,worker. cbn[nested_typed_exhaustive_body]. unfold nested_template_constructor_body.
   cbn[trans]. destruct args; cbn[map Ast.mkApps AstUtils.decompose_app] in absent |- *;
     rw !eqb_refl absent; constructor.
 - pose proof(ih rec _ (positivity_step_typing wfΣ hInj hHeads _ _ _
     (pos_zeta Σ Γ na s b ty ty' T) _ typed).1) as accepted.
   unfold graph,worker. cbn[nested_typed_exhaustive_body nested_template_constructor_body trans].
   rw -(trans_subst ty' [b] 0).
   apply orec_returns_graph. eapply returns_call; [exact accepted|constructor].
 - pose proof(nested_typed_exhaustive_ordinary_argument_complete heads bound closed _ _ argument rec _
     (unlift_TypUniv(annotated_prod_decl typed))) as domain.
   pose proof(ih (nested_template_recursive declarations (trans ty) :: rec) _ (inversion_Prod_codom typed)) as codomain.
   unfold graph,worker. cbn[nested_typed_exhaustive_body nested_template_constructor_body trans].
   apply orec_returns_graph. eapply returns_call; [exact domain|].
   eapply returns_call; [exact codomain|constructor].
Qed.

Corollary template_nested_typed_exhaustive_ordinary_argument_complete Γ t T
 (typed:typing Σ Γ t T) (positive:positive_cstr_arg Σ kn md Γ t) :
 template_nested_typed_exhaustive declarations constraints kn (abstract_ind_instance md)
   (map ind_realargs md.(ind_bodies)) (nt_argument [] None (nested_rec_flags Σ Γ) #|Γ| (trans t)) ↦ true.
Proof.
 apply (proj1 (computational_pfix_graph_iff _ _ _)).
 exact(nested_typed_exhaustive_ordinary_argument_complete [] None eq_refl _ _ positive _ _ typed).
Qed.

Corollary template_nested_typed_exhaustive_ordinary_constructor_complete i t T
 (typed:typing Σ [] t T) (positive:positive_cstr Σ kn md i [] t) :
 template_nested_typed_exhaustive_constructor declarations constraints kn (abstract_ind_instance md)
   (map ind_realargs md.(ind_bodies)) i (trans t) ↦ true.
Proof.
 apply (proj1 (computational_pfix_graph_iff _ _ _)).
 exact(nested_typed_exhaustive_ordinary_constructor_complete [] None eq_refl false _ _ _ positive _ _ typed).
Qed.
(** Compatibility with the constructor evidence produced by SafeChecker.
    No normalization premise is needed for these successful executions. *)
Theorem template_nested_typed_exhaustive_ordinary_checked_constructors_complete rawmd i cds datas
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (inputs:All2 (direct_positive_constructor_input Σ kn #|rawmd.(Ast.Env.ind_bodies)|
   #|md.(ind_params)| (abstract_ind_instance md)) cds datas)
 (positive:All(fun cd=>positive_cstr Σ kn md i [] cd.(cstr_type)) cds) :
 nested_typed_exhaustive_check_constructors declarations constraints kn rawmd (map ind_realargs md.(ind_bodies))
   i (map direct_constructor_checked datas) ↦ true.
Proof.
 induction inputs as [|cd data cds datas [[s typed] encoded] inputs ih]; [apply hasdef_ret|].
 destruct(All_uncons positive) as [head tail].
 cbn[map nested_typed_exhaustive_check_constructors]. rw instance -encoded.
 destruct(translated_constructor_naming kn #|rawmd.(Ast.Env.ind_bodies)| #|md.(ind_params)|
   (abstract_ind_instance md) cd) as [args [indices erased]]. rw erased.
 eapply hasdef_bind.
 - exact(template_nested_typed_exhaustive_ordinary_constructor_complete i _ _ typed head).
 - exact(ih tail).
Qed.
End Completeness.
