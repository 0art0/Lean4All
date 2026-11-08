From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
(* Distributed under the terms of the MIT license. *)
(** On typed constructor inputs, completed runs reject exactly the nonpositive
    blocks. Functional
    induction on execution uses exhaustive candidate/prefix coverage and carries
    computational metadata through symbolic fields. The final block iff assumes
    only an actual result, not source/inspection accessibility. It does not prove
    that a result exists for every well-typed input. *)
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPositivityReduction PCUICGuardSpecification PCUICNestedPositivity.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateDirectPositivity TemplateConversion TemplateConversionFoundations TemplateConversionEnvironmentModel
 TemplateNestedPositivity TemplateNestedPositivityReduction TemplateNestedPositivityRawSoundness
 TemplateNestedPositivityTotal TemplateNestedPositivityAbstractionNormal TemplateNestedPositivityOrdinaryCompleteness
 TemplateNestedPositivityOpeningSimulation TemplateNestedPositivityOpeningReflection TemplateNestedPositivityOpeningCompleteness
 TemplateDirectPositivityCompleteness TemplateNestedPositivityStructuralSimulation TemplateNestedPositivityReductionCompleteness
 TemplateNestedPositivityInstantiation TemplateNestedPositivityFresh PCUICNestedPositivitySourceTyping
 TemplateNestedPositivityAbstractionReflection PCUICPositivityReduce PartialFixpointGraph
 TemplateNestedPositivityCorrectness TemplateBlockReadback TemplateIndCheck
 PCUICNestedPositivityReductionMetadata TemplateNestedPositivityGuardConditions.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityExhaustive TemplateNestedPositivityExhaustiveOpening.
From MetaRocq.SafeChecker Require Import PartialFixpoint TemplateNestedPositivityExecutionPost TemplateNestedPositivityAbstraction TemplateNestedPositivityExecutionOpening TemplateNestedPositivityExhaustiveCorrectness.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityTypedExhaustive
 TemplateNestedPositivityTypedCorrectness TemplateNestedPositivityTypedExecutionOpening
 PCUICNestedPositivityComparisonInvariants TemplateDirectKernelEnvironment.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityFixfree.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool Program.Equality.
Import TemplateConversionTranslation TemplateConversionEnvironment TemplateConversionBlock.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Section Completeness.
Context {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ){hretroW:RetroknowledgeWellformed Σ}
 (kernel:direct_kernel_assumptions)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations)
 (kn:kername)(md:mutual_inductive_body).
Let worker:=nested_typed_exhaustive_body declarations (nested_positivity_environment_of Σ.1) kn(abstract_ind_instance md)(map ind_realargs md.(ind_bodies)).
Definition nested_typed_exhaustive_acceptance_post q : nested_template_response q->Prop :=
 match q as q return nested_template_response q->Prop with
 | nt_argument heads bound depth raw=>fun result=>forall Γ t,#|Γ|=depth->trans t=raw->
   All(fun h=>lookup_env Σ h.1.(inductive_mind)=None)heads->
   nested_reduction_metadata Σ.1 t->forall p:comparison_positive_argument (cumulSpec0 typing) Σ kn md heads Γ t,nested_cargument_fixfree (cumulSpec0 typing) Σ kn md declarations bound p->result=true
 | nt_constructor heads bound depth head u true raw=>fun result=>forall Γ t,#|Γ|=depth->trans t=raw->
   All(fun h=>lookup_env Σ h.1.(inductive_mind)=None)heads->
   nested_reduction_metadata Σ.1 t->forall p:comparison_positive_container (cumulSpec0 typing) Σ kn md heads Γ head u t,nested_ccontainer_fixfree (cumulSpec0 typing) Σ kn md declarations bound p->result=true
 | nt_fresh candidate heads args sources=>fun selected=>nested_template_freshb declarations kn selected heads args sources=true
 | _=>fun _=>True end.
Let post:=nested_typed_exhaustive_acceptance_post.
Lemma nested_typed_executed_argument_call heads bound Γ t
 (missing:All(fun h=>lookup_env Σ h.1.(inductive_mind)=None)heads)
 (valid:nested_reduction_metadata Σ.1 t)(positive:comparison_positive_argument (cumulSpec0 typing) Σ kn md heads Γ t)(free:nested_cargument_fixfree (cumulSpec0 typing) Σ kn md declarations bound positive):
 nested_orec_post post(nested_template_call(nt_argument heads bound #|Γ|(trans t))o_ret)(fun result=>result=true).
Proof.
 cbn[nested_template_call nested_orec_post]. split;[exact I|]. intros value checked.
 exact(checked Γ t eq_refl eq_refl missing valid positive free).
Qed.
Lemma nested_typed_executed_container_call heads bound Γ head u t
 (missing:All(fun h=>lookup_env Σ h.1.(inductive_mind)=None)heads)
 (valid:nested_reduction_metadata Σ.1 t)(positive:comparison_positive_container (cumulSpec0 typing) Σ kn md heads Γ head u t)(free:nested_ccontainer_fixfree (cumulSpec0 typing) Σ kn md declarations bound positive):
 nested_orec_post post(nested_template_call(nt_constructor heads bound #|Γ| head u true(trans t))o_ret)(fun result=>result=true).
Proof.
 cbn[nested_template_call nested_orec_post]. split;[exact I|]. intros value checked.
 exact(checked Γ t eq_refl eq_refl missing valid positive free).
Qed.
Lemma nested_typed_executed_declared_head_inactive (heads:list nesting_head) ind (u:Instance.t) container body
 (missing:All(fun h=>lookup_env Σ h.1.(inductive_mind)=None) heads)
 (declared:declared_inductive Σ ind container body) :
 existsb(fun h=>eqb h(ind,u)) heads=false.
Proof.
 destruct(existsb(fun h=>eqb h(ind,u)) heads) eqn:active; [|reflexivity].
 apply existsb_exists in active as [head [member same]]. apply eqb_eq in same. subst head.
 destruct(All_In _ _ _ member missing) as [absent].
 pose proof(declared_inductive_to_gen (P:=lift_typing typing)(wfΣ:=wfΣ) declared) as [found selected].
 unfold declared_minductive_gen in found. cbn in absent. congruence.
Qed.
Theorem nested_typed_exhaustive_execution_complete:funind worker(fun _=>True)post.
Proof.
 intros request ready. apply nested_orec_post_ind.
 destruct request as [heads bound depth raw|heads bound depth head u reduce raw|owner marker u nrec parameters raw|args parameters|candidate heads args sources].
 - assert(interpret:forall(incoming_heads:list nesting_head)Γ t,
     incoming_heads=heads->#|Γ|=depth->trans t=raw->
     All(fun h=>lookup_env Σ h.1.(inductive_mind)=None)incoming_heads->
     nested_reduction_metadata Σ.1 t->forall positive:comparison_positive_argument (cumulSpec0 typing) Σ kn md incoming_heads Γ t,nested_cargument_fixfree (cumulSpec0 typing) Σ kn md declarations bound positive->
     nested_orec_post post(worker(nt_argument heads bound depth raw))(fun result=>result=true)).
   { fix complete 9. intros incoming_heads Γ t heads_equal scoped erased missing valid_term positive fixfree.
     rw -erased. destruct(nested_template_absent kn depth(trans t))eqn:present.
     { unfold worker;cbn[nested_typed_exhaustive_body];unfold nested_exhaustive_argument_body_with. rw present. reflexivity. }
     destruct positive as
      [heads0 Γ0 t0 free
      |heads0 Γ0 args ind body count free current
      |heads0 Γ0 na sA sB A B free positive
      |heads0 Γ0 na sort b A B T positive
      |heads0 Γ0 t0 reduct reduction positive
      |heads0 Γ0 ind u args member free
      |heads0 Γ0 ind u args container body nrec declared single indices index foreign parameters bounded arity absent closed positive
      |heads0 Γ0 s s' A positive].
     all:subst heads0. all:cbn[nested_cargument_fixfree]in fixfree.
     + rw -scoped(nested_absent_trans kn Γ0 t0 free)in present;discriminate.
     + cbn[trans]. apply nested_typed_exhaustive_argument_occurrence_post.
       * exact(proj1 current).
       * eapply direct_positive_occurrence_complete;eassumption.
       * rw -scoped. now apply nested_free_arguments.
     + cbn[nested_reduction_metadata]in valid_term. apply andb_and in valid_term as[valid_A valid_B].
       unfold worker;cbn[nested_typed_exhaustive_body];unfold nested_exhaustive_argument_body_with.
       rw present. cbn[trans]. rw -scoped(nested_absent_trans kn Γ0 A free).
       eapply(nested_typed_executed_argument_call heads bound(vass na sA A::Γ0)B);eassumption.
     + unfold worker;cbn[nested_typed_exhaustive_body];unfold nested_exhaustive_argument_body_with.
       rw present. cbn[trans]. rw -(trans_subst B[b]0) -scoped.
       eapply nested_typed_executed_argument_call;try eassumption.
       eapply nested_reduction_metadata_let;exact valid_term.
     + destruct fixfree as[gates bodyfree]. try clear present.
       pose proof(fun e v=>complete heads Γ0 reduct eq_refl scoped e missing v positive bodyfree) as base. clear complete.
       revert erased valid_term gates. revert t0 reduct reduction positive bodyfree base.
       fix walk 3. intros t0 reduct reduction positive bodyfree base erased valid_term gates.
       destruct reduction as[t0|t0 next reduct step tail].
       * rw erased. exact(base erased valid_term).
       * cbn[nested_reduction_fixfree] in gates. destruct gates as[gate gates].
         destruct(nested_metadata_step_trans wfΣ translated _ _ _ step valid_term) as[same|reduced].
         -- rw -same. exact(walk next _ tail positive bodyfree base ltac:(now rw same) (nested_reduction_metadata_step wfΣ _ _ _ step valid_term) gates).
         -- eapply nested_typed_exhaustive_argument_step_post.
            ++ erewrite nested_inspection_reduct_ungated by exact gate. exact reduced.
            ++ rw -scoped. refine(nested_typed_executed_argument_call _ _ _ _ missing _(ltac:(eapply cpa_reduction;[exact tail|exact positive]))(conj gates bodyfree)).
               exact(nested_reduction_metadata_step wfΣ _ _ _ step valid_term).
     + assert(found:existsb(fun h=>eqb h(ind,u))heads=true).
       { apply existsb_exists. exists(ind,u). split;[exact member|apply eqb_refl]. }
       pose proof(nested_free_arguments kn Γ0 args free)as absent. rw scoped in absent.
       unfold worker;cbn[nested_typed_exhaustive_body];unfold nested_exhaustive_argument_body_with. rw present.
       cbn[trans]. destruct args;cbn[map Ast.mkApps AstUtils.decompose_app]in absent|-*;rw found absent;reflexivity.
     + destruct ind as[name idx]. cbn in index. subst idx.
       pose proof(nested_typed_executed_declared_head_inactive heads(mkInd name 0)u container body missing declared)as inactive.
       pose proof(nested_declared_body_sources_typed(wfΣ:=wfΣ)name container body declared)as source_types.
       rw -scoped in present|-*.
       eapply(nested_typed_declarative_exhaustive_open_post wfΣ kernel translated kn md post) with (Pc:=nested_cfixfree_container (cumulSpec0 typing) Σ kn md declarations (Some (nested_boundary declarations (mkInd name 0) u (map trans args))))(admits:=proj1 fixfree);
         try eassumption.
       all: try(intros marker h1 h2 h3 h4 h5 h6;exact(nested_cfixfree_opening_pack (cumulSpec0 typing) Σ kn md declarations _ _ _ _ _ _ _ _(positive marker h1 h2 h3 h4 h5 h6)(proj2 fixfree marker h1 h2 h3 h4 h5 h6))).
       * intros;assumption.
       * intros selected fresh cd member abstracted abstraction field_positive.
         destruct(nested_selected_fresh_readback translated kn selected heads args _ fresh)
           as[[[selected_missing apart]distinct]actual_free].
         refine(nested_typed_executed_container_call _ _ _ _ _ _ _ _(projT1 field_positive)(projT2 field_positive)).
         -- constructor;assumption.
         -- apply nested_constructor_instance_reduction_metadata.
            ++ eapply (nested_comparison_abstraction_reduction_metadata (cumulSpec0 typing) (Σ:=(Σ.1,container.(ind_universes))));[exact wfΣ|exact abstraction|].
               destruct(All_In _ _ _ member source_types)as[[source_sort source_typed]].
               exact(nested_typed_reduction_metadata(Σ:=(Σ.1,container.(ind_universes)))wfΣ source_typed).
            ++ apply All_forallb,All_firstn. now apply forallb_All.
     + rw erased. exact(complete heads Γ0 A eq_refl scoped erased missing valid_term positive fixfree).
   }
   change(nested_orec_post post(worker(nt_argument heads bound depth raw))
     (fun result=>forall Γ t,#|Γ|=depth->trans t=raw->
     All(fun h=>lookup_env Σ h.1.(inductive_mind)=None)heads->
     nested_reduction_metadata Σ.1 t->forall p:comparison_positive_argument (cumulSpec0 typing) Σ kn md heads Γ t,nested_cargument_fixfree (cumulSpec0 typing) Σ kn md declarations bound p->result=true)).
   apply nested_orec_post_forall;intro Γ. apply nested_orec_post_forall;intro t.
   apply nested_orec_post_forall;intro scoped. apply nested_orec_post_forall;intro erased.
   apply nested_orec_post_forall;intro missing. apply nested_orec_post_forall;intro valid.
   apply nested_orec_post_forall;intro positive. apply nested_orec_post_forall;intro free.
   exact(interpret heads Γ t eq_refl scoped erased missing valid positive free).
 - destruct reduce;[|apply nested_orec_post_true].
   assert(interpret:forall(incoming_heads:list nesting_head)incoming_head incoming_u Γ t,
     incoming_heads=heads->incoming_head=head->incoming_u=u->#|Γ|=depth->trans t=raw->
     All(fun h=>lookup_env Σ h.1.(inductive_mind)=None)incoming_heads->
     nested_reduction_metadata Σ.1 t->forall positive:comparison_positive_container (cumulSpec0 typing) Σ kn md incoming_heads Γ incoming_head incoming_u t,nested_ccontainer_fixfree (cumulSpec0 typing) Σ kn md declarations bound positive->
     nested_orec_post post(worker(nt_constructor heads bound depth head u true raw))(fun result=>result=true)).
   { fix complete 13. intros incoming_heads incoming_head incoming_u Γ t
       heads_equal head_equal instance_equal scoped erased missing valid_term positive fixfree. rw -erased.
     destruct positive as
      [heads0 Γ0 marker u0 args free
      |heads0 Γ0 marker u0 na sA sB A B positiveA positiveB
      |heads0 Γ0 marker u0 na sort b A B T positive
      |heads0 Γ0 marker u0 t0 reduct reduction positive].
     all:subst heads0 marker u0. all:cbn[nested_ccontainer_fixfree]in fixfree.
     + pose proof(nested_free_arguments kn Γ0 args free)as absent. rw scoped in absent.
       unfold worker;cbn[nested_typed_exhaustive_body];unfold nested_template_constructor_body.
       cbn[trans]. destruct args;cbn[map Ast.mkApps AstUtils.decompose_app]in absent|-*;rw !eqb_refl absent;reflexivity.
     + destruct fixfree as[freeA freeB]. cbn[nested_reduction_metadata]in valid_term. apply andb_and in valid_term as[valid_A valid_B].
       unfold worker;cbn[nested_typed_exhaustive_body nested_template_constructor_body trans]. rw -scoped.
       change(nested_orec_post post(orec_bind(nested_template_call(nt_argument heads bound #|Γ0|(trans A))o_ret)
        (fun accepted=>if accepted then nested_template_call(nt_constructor heads bound(S #|Γ0|)head u true(trans B))o_ret else o_ret false))(fun result=>result=true)).
       eapply nested_orec_post_bind.
       * eapply nested_typed_executed_argument_call;eassumption.
       * intros accepted ->. eapply(nested_typed_executed_container_call heads bound(vass na sA A::Γ0)head u B);eassumption.
     + unfold worker;cbn[nested_typed_exhaustive_body nested_template_constructor_body trans].
       rw -(trans_subst B[b]0) -scoped. eapply nested_typed_executed_container_call;try eassumption.
       eapply nested_reduction_metadata_let;exact valid_term.
     + destruct fixfree as[gates bodyfree]. try clear present.
       pose proof(fun e v=>complete heads head u Γ0 reduct eq_refl eq_refl eq_refl scoped e missing v positive bodyfree) as base. clear complete.
       revert erased valid_term gates. revert t0 reduct reduction positive bodyfree base.
       fix walk 3. intros t0 reduct reduction positive bodyfree base erased valid_term gates.
       destruct reduction as[t0|t0 next reduct step tail].
       * rw erased. exact(base erased valid_term).
       * cbn[nested_reduction_fixfree] in gates. destruct gates as[gate gates].
         destruct(nested_metadata_step_trans wfΣ translated _ _ _ step valid_term) as[same|reduced].
         -- rw -same. exact(walk next _ tail positive bodyfree base ltac:(now rw same) (nested_reduction_metadata_step wfΣ _ _ _ step valid_term) gates).
         -- eapply nested_typed_exhaustive_container_step_post.
            ++ erewrite nested_inspection_reduct_ungated by exact gate. exact reduced.
            ++ rw -scoped. refine(nested_typed_executed_container_call _ _ _ _ _ _ missing _(ltac:(eapply cpc_reduction;[exact tail|exact positive]))(conj gates bodyfree)).
               exact(nested_reduction_metadata_step wfΣ _ _ _ step valid_term).
   }
   change(nested_orec_post post(worker(nt_constructor heads bound depth head u true raw))
     (fun result=>forall Γ t,#|Γ|=depth->trans t=raw->
     All(fun h=>lookup_env Σ h.1.(inductive_mind)=None)heads->
     nested_reduction_metadata Σ.1 t->forall p:comparison_positive_container (cumulSpec0 typing) Σ kn md heads Γ head u t,nested_ccontainer_fixfree (cumulSpec0 typing) Σ kn md declarations bound p->result=true)).
   apply nested_orec_post_forall;intro Γ. apply nested_orec_post_forall;intro t.
   apply nested_orec_post_forall;intro scoped. apply nested_orec_post_forall;intro erased.
   apply nested_orec_post_forall;intro missing. apply nested_orec_post_forall;intro valid.
   apply nested_orec_post_forall;intro positive. apply nested_orec_post_forall;intro free.
   exact(interpret heads head u Γ t eq_refl eq_refl eq_refl scoped erased missing valid positive free).
 - apply nested_orec_post_true.
 - apply nested_orec_post_true.
 - unfold worker. cbn[nested_typed_exhaustive_body]. unfold nested_template_fresh_body.
   destruct(nested_template_freshb declarations kn candidate heads args sources)eqn:fresh;
     cbn[nested_orec_post post].
   + exact fresh.
   + split;[exact I|]. intros selected checked. exact checked.
Qed.
Theorem nested_typed_executed_argument_complete heads bound Γ t result
 (missing:All(fun h=>lookup_env Σ h.1.(inductive_mind)=None)heads)
 (valid:nested_reduction_metadata Σ.1 t)
 (positive:comparison_positive_argument (cumulSpec0 typing) Σ kn md heads Γ t)(free:nested_cargument_fixfree (cumulSpec0 typing) Σ kn md declarations bound positive)
 (execution:graph worker(nt_argument heads bound #|Γ|(trans t))result):result=true.
Proof.
 exact(funind_graph worker(fun _=>True)post _ result nested_typed_exhaustive_execution_complete I execution
   Γ t eq_refl eq_refl missing valid positive free).
Qed.
Theorem nested_typed_executed_container_complete heads bound Γ head u t result
 (missing:All(fun h=>lookup_env Σ h.1.(inductive_mind)=None)heads)
 (valid:nested_reduction_metadata Σ.1 t)
 (positive:comparison_positive_container (cumulSpec0 typing) Σ kn md heads Γ head u t)(free:nested_ccontainer_fixfree (cumulSpec0 typing) Σ kn md declarations bound positive)
 (execution:graph worker(nt_constructor heads bound #|Γ| head u true(trans t))result):result=true.
Proof.
 exact(funind_graph worker(fun _=>True)post _ result nested_typed_exhaustive_execution_complete I execution
   Γ t eq_refl eq_refl missing valid positive free).
Qed.

Theorem nested_typed_executed_constructor_complete i Γ t
 (positive:comparison_positive_constructor (cumulSpec0 typing) Σ kn md i Γ t):nested_couter_fixfree (cumulSpec0 typing) Σ kn md declarations positive->forall result,
 nested_reduction_metadata Σ.1 t->
 graph worker(nt_constructor [] None #|Γ|(mkInd kn i)(abstract_ind_instance md)false(trans t))result->result=true.
Proof.
 induction positive as[Γ args free|Γ na sA sB A B domain codomain ih|Γ na s b A B T positive ih];
 intros freeO result valid execution;apply orec_graph_returns in execution;cbn[nested_couter_fixfree]in freeO.
 - pose proof(nested_free_arguments kn Γ args free)as absent.
   cbn[worker nested_typed_exhaustive_body trans]in execution. unfold nested_template_constructor_body in execution.
   destruct args;cbn[map Ast.mkApps AstUtils.decompose_app]in absent,execution;
   rw !eqb_refl absent in execution;
   apply orec_returns_ret_inv in execution;now symmetry.
 - cbn[nested_reduction_metadata]in valid. apply andb_and in valid as[valid_A valid_B].
   cbn[worker nested_typed_exhaustive_body nested_template_constructor_body trans nested_template_call]in execution.
   apply orec_returns_call_inv in execution as[accepted[first rest]].
   destruct freeO as[freeA freeB]. pose proof(nested_typed_executed_argument_complete [] None Γ A accepted All_nil valid_A domain freeA first)as same.
   subst accepted. apply orec_returns_call_inv in rest as[body[checked returned]].
   apply orec_returns_ret_inv in returned. subst body. now apply(ih freeB).
 - cbn[worker nested_typed_exhaustive_body nested_template_constructor_body trans nested_template_call]in execution.
   apply orec_returns_call_inv in execution as[accepted[checked returned]].
   apply orec_returns_ret_inv in returned. subst accepted.
   rw -(trans_subst B[b]0)in checked. apply(ih freeO);[|exact checked].
   eapply nested_reduction_metadata_let;exact valid.
Qed.

Context(wfAr:wf(arities_env Σ kn md))(fresh:lookup_env Σ kn=None).
Theorem nested_typed_executed_constructors_complete rawmd i rawconstructors constructors
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (inputs:All2(nested_typed_constructor_input(Σ:=Σ)kn md i)rawconstructors constructors):
 forall result,All(fun cd=>nested_cfixfree_constructor (cumulSpec0 typing) Σ kn md declarations i [] cd.(cstr_type))constructors->
 nested_typed_exhaustive_check_constructors declarations (nested_positivity_environment_of Σ.1) kn rawmd(map ind_realargs md.(ind_bodies))i rawconstructors ↦ result->result=true.
Proof.
 induction inputs as[|raw cd raws cds[[typed encoded]shape]inputs ih];intros result positive execution.
 - destruct execution as[domain returned]. now symmetry;apply(returned domain).
 - destruct(nested_all_uncons positive)as[first_positive rest_positive].
   apply nested_partial_bind_inv in execution as[first[first_execution rest_execution]].
   assert(first=true).
   { cbn in first_execution. rw instance bodycount -encoded in first_execution.
     destruct(translated_constructor_naming kn #|md.(ind_bodies)| #|md.(ind_params)|
       (abstract_ind_instance md)cd)as[args[indices erased]]. rw erased in first_execution.
     unfold template_nested_typed_exhaustive_constructor,template_nested_typed_exhaustive in first_execution.
     pose proof(proj2(computational_pfix_graph_iff worker
       (nt_constructor [] None 0(mkInd kn i)(abstract_ind_instance md)false(trans cd.(cstr_type)))first)
       first_execution)as first_graph.
     eapply nested_typed_executed_constructor_complete;[exact(projT2 first_positive)| |exact first_graph].
     destruct typed as[source_sort source_typed].
     exact(nested_typed_arities_reduction_metadata kn md _ _ _ wfAr fresh source_typed). }
   subst first. exact(ih _ rest_positive rest_execution).
Qed.
Theorem nested_typed_executed_bodies_complete rawmd start rawbodies bodies
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (inputs:All2i(fun i raw body=>All2(nested_typed_constructor_input(Σ:=Σ)kn md i)
   raw.(Ast.Env.ind_ctors)body.(ind_ctors))start rawbodies bodies):
 forall result,Alli(fun i body=>All(fun cd=>nested_cfixfree_constructor (cumulSpec0 typing) Σ kn md declarations i [] cd.(cstr_type))
   body.(ind_ctors))start bodies->
 nested_typed_exhaustive_check_bodies declarations (nested_positivity_environment_of Σ.1) kn rawmd(map ind_realargs md.(ind_bodies))start rawbodies ↦ result->result=true.
Proof.
 induction inputs as[|start raw body raws bodies head inputs ih];intros result positive execution.
 - destruct execution as[domain returned]. now symmetry;apply(returned domain).
 - dependent destruction positive.
   apply nested_partial_bind_inv in execution as[first[first_execution rest_execution]].
   assert(first=true)by(eapply nested_typed_executed_constructors_complete;eassumption).
   subst first. eapply ih;eassumption.
Qed.
Theorem nested_typed_executed_block_complete rawmd
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (arities:map(fun body=>(rawmd.(Ast.Env.ind_npars)+template_assumptions body.(Ast.Env.ind_indices))%nat)
   rawmd.(Ast.Env.ind_bodies)=map ind_realargs md.(ind_bodies))
 (inputs:All2i(fun i raw body=>All2(nested_typed_constructor_input(Σ:=Σ)kn md i)
   raw.(Ast.Env.ind_ctors)body.(ind_ctors))0 rawmd.(Ast.Env.ind_bodies)md.(ind_bodies))
 result(positive:Alli(fun i body=>All(fun cd=>nested_cfixfree_constructor (cumulSpec0 typing) Σ kn md declarations i [] cd.(cstr_type))
   body.(ind_ctors))0 md.(ind_bodies))
 (execution:template_nested_typed_positive_block declarations (nested_positivity_environment_of Σ.1) kn rawmd ↦ result):result=true.
Proof.
 unfold template_nested_typed_positive_block in execution. rw arities in execution.
 eapply nested_typed_executed_bodies_complete;eassumption.
Qed.
Theorem nested_typed_executed_block_iff rawmd
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (arities:map(fun body=>(rawmd.(Ast.Env.ind_npars)+template_assumptions body.(Ast.Env.ind_indices))%nat)
   rawmd.(Ast.Env.ind_bodies)=map ind_realargs md.(ind_bodies))
 (inputs:All2i(fun i raw body=>All2(nested_typed_constructor_input(Σ:=Σ)kn md i)
   raw.(Ast.Env.ind_ctors)body.(ind_ctors))0 rawmd.(Ast.Env.ind_bodies)md.(ind_bodies))
 result(execution:template_nested_typed_positive_block declarations (nested_positivity_environment_of Σ.1) kn rawmd ↦ result):
 (result=true -> ∥Alli(fun i body=>All(fun cd=>comparison_positive_constructor (cumulSpec0 typing) Σ kn md i [] cd.(cstr_type))
   body.(ind_ctors))0 md.(ind_bodies)∥) /\
 (∥Alli(fun i body=>All(fun cd=>nested_cfixfree_constructor (cumulSpec0 typing) Σ kn md declarations i [] cd.(cstr_type))
   body.(ind_ctors))0 md.(ind_bodies)∥ -> result=true).
Proof.
 split.
 - intro accepted. subst result.
   exact(template_nested_typed_block_sound wfΣ kernel kn md wfAr fresh declarations translated rawmd
     instance bodycount arities inputs execution).
 - intros[positive]. eapply nested_typed_executed_block_complete;eassumption.
Qed.
End Completeness.
