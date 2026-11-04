(* Distributed under the terms of the MIT license. *)
(** Exhaustive nested positivity is complete for declarative witnesses under
    source and inspection accessibility. Sources may contain reducible children.
    Totality supplies an execution; ExecutionCompleteness proves its result is
    true. This reuses completed-execution correctness instead of repeating its
    recursive proof. Neither normal-source nor guard-passage premises occur. *)
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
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
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityExhaustiveTotal TemplateNestedPositivityExecutionCompleteness.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityFixfree.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Import TemplateConversionTranslation TemplateConversionEnvironment TemplateConversionBlock.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Section RawStep.
Context (declarations:Ast.Env.global_declarations) (kn:kername) (instance:Instance.t) (arities:list nat).
Let worker := nested_exhaustive_body declarations kn instance arities.
Lemma nested_exhaustive_argument_step_complete heads bound rec depth t next
 (reduced:nested_inspection_reduct declarations kn heads t=Some next)
 (accepted:graph worker (nt_argument heads bound rec depth next) true) :
 graph worker (nt_argument heads bound rec depth t) true.
Proof.
 pose proof(nested_template_reduct_selected _ _ _ (nested_inspection_reduct_selected _ _ _ _ _ reduced)) as selected.
 unfold graph. apply orec_returns_graph.
 change(orec_returns worker (nested_exhaustive_argument_body declarations (nested_declared_set declarations) kn instance arities heads bound rec depth t) true).
 unfold nested_exhaustive_argument_body, nested_exhaustive_argument_body_with.
 destruct(nested_template_absent kn depth t); [constructor|].
 assert(fallback:orec_returns worker
   (let '(head,args):=AstUtils.decompose_app t in
    match head with
    | Ast.tInd ind u=>
      if existsb(fun h=>eqb h (ind,u)) heads then o_ret(forallb(nested_template_absent kn depth) args)
      else if eqb ind.(inductive_mind) kn then
        o_ret(direct_positive_occurrence kn instance arities t && forallb(nested_template_absent kn depth) args)
      else nested_exhaustive_open declarations kn instance arities heads bound rec depth ind u args
    | _=>match nested_inspection_reduct declarations kn heads t with
      | Some next=>nested_template_call(nt_argument heads bound rec depth next) o_ret
      | None=>o_ret false end end) true).
 { destruct(AstUtils.decompose_app t) as [head args] eqn:shape.
   destruct head; try (rw reduced; eapply returns_call; [exact accepted|constructor]).
   rw (nested_inductive_reduct_none _ _ _ _ _ shape) in selected. discriminate. }
 destruct t; try exact fallback.
 - cbn[direct_positivity_reduct] in selected. discriminate.
Qed.
Lemma nested_exhaustive_argument_occurrence_complete heads bound rec depth ind u args
 (current:ind.(inductive_mind)=kn)
 (occurs:direct_positive_occurrence kn instance arities (Ast.mkApps(Ast.tInd ind u) args)=true)
 (absent:forallb(nested_template_absent kn depth) args=true) :
 graph worker (nt_argument heads bound rec depth (Ast.mkApps(Ast.tInd ind u) args)) true.
Proof.
 unfold graph. apply orec_returns_graph.
 change(orec_returns worker (nested_exhaustive_argument_body declarations (nested_declared_set declarations) kn instance arities heads bound rec depth
   (Ast.mkApps(Ast.tInd ind u) args)) true).
 unfold nested_exhaustive_argument_body, nested_exhaustive_argument_body_with.
 destruct(nested_template_absent kn depth (Ast.mkApps(Ast.tInd ind u) args)); [constructor|].
 destruct args as [|a args]; cbn[Ast.mkApps AstUtils.decompose_app] in occurs |- *.
 all: destruct(existsb(fun h=>eqb h (ind,u)) heads); [rw absent; constructor|].
 all: rw current eqb_refl occurs absent; constructor.
Qed.
End RawStep.
Section Raw.
Context (declarations:Ast.Env.global_declarations)(kn:kername)(instance:Instance.t)(arities:list nat).
Let worker:=nested_exhaustive_body declarations kn instance arities.
Lemma nested_exhaustive_container_step_complete heads bound rec depth head u t next
 (reduced:nested_inspection_reduct declarations kn heads t=Some next)
 (accepted:graph worker(nt_constructor heads bound rec depth head u true next) true) :
 graph worker(nt_constructor heads bound rec depth head u true t) true.
Proof.
 pose proof(nested_template_reduct_selected _ _ _ (nested_inspection_reduct_selected _ _ _ _ _ reduced)) as selected.
 unfold graph. apply orec_returns_graph.
 change(orec_returns worker(nested_template_constructor_body declarations (nested_declared_set declarations) kn heads bound rec depth head u true t) true).
 unfold nested_template_constructor_body.
 assert(fallback:orec_returns worker
  (let '(h,args):=AstUtils.decompose_app t in
   if match h with Ast.tInd i v=>eqb i head && eqb v u && forallb(nested_template_absent kn depth) args
      | _=>false end then o_ret true else
   match nested_inspection_reduct declarations kn heads t with
   | Some next=>nested_template_call(nt_constructor heads bound rec depth head u true next) o_ret
   | None=>o_ret false end) true).
 { destruct(AstUtils.decompose_app t) as [h args] eqn:shape.
   destruct h; try(rw reduced;eapply returns_call;[exact accepted|constructor]).
   rw(nested_inductive_reduct_none _ _ _ _ _ shape) in selected. discriminate. }
 destruct t; try exact fallback.
 cbn[direct_positivity_reduct] in selected. discriminate.
Qed.
End Raw.
Lemma nested_exhaustive_argument_absent_complete declarations kn instance arities heads bound rec depth t
 (absent:nested_template_absent kn depth t=true) :
 graph(nested_exhaustive_body declarations kn instance arities)(nt_argument heads bound rec depth t) true.
Proof.
 unfold graph. apply orec_returns_graph.
 change(orec_returns(nested_exhaustive_body declarations kn instance arities)
  (nested_exhaustive_argument_body declarations (nested_declared_set declarations) kn instance arities heads bound rec depth t) true).
 unfold nested_exhaustive_argument_body, nested_exhaustive_argument_body_with. rw absent. constructor.
Qed.

Lemma nested_exhaustive_argument_active_complete declarations kn instance arities heads bound rec depth ind u args
 (active:In(ind,u) heads)
 (absent:forallb(nested_template_absent kn depth) args) :
 graph(nested_exhaustive_body declarations kn instance arities)
  (nt_argument heads bound rec depth(Ast.mkApps(Ast.tInd ind u) args)) true.
Proof.
 assert(found:existsb(fun h=>eqb h(ind,u)) heads=true).
 { apply existsb_exists. exists(ind,u). split; [exact active|apply eqb_refl]. }
 unfold graph. apply orec_returns_graph.
 change(orec_returns(nested_exhaustive_body declarations kn instance arities)
  (nested_exhaustive_argument_body declarations (nested_declared_set declarations) kn instance arities heads bound rec depth(Ast.mkApps(Ast.tInd ind u) args)) true).
 unfold nested_exhaustive_argument_body, nested_exhaustive_argument_body_with.
 destruct(nested_template_absent kn depth(Ast.mkApps(Ast.tInd ind u) args)); [constructor|].
 destruct args as [|a args]; cbn[Ast.mkApps AstUtils.decompose_app] in absent |- *;
 rw found absent; constructor.
Qed.

Section Completeness.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)
 (hInj:forall universes, ∥ Property1(Σ.1,universes) ∥)
 (hHeads:forall universes,∥DeclarativeNeutralInjectivity(Σ.1,universes)∥)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations)
 (kn:kername)(md:mutual_inductive_body).
Let worker:=nested_exhaustive_body declarations kn(abstract_ind_instance md)(map ind_realargs md.(ind_bodies)).
Context(sources_accessible:nested_sources_accessible declarations kn).

Definition nested_exhaustive_request_complete q : Prop :=
 match q with
 | nt_argument heads bound rec depth raw=>forall Γ t, #|Γ|=depth -> rec=nested_rec_flags Σ Γ -> trans t=raw ->
   All(fun h=>lookup_env Σ h.1.(inductive_mind)=None) heads ->
   nested_reduction_metadata Σ.1 t -> forall p:nested_positive_argument Σ kn md heads Γ t, nested_argument_fixfree Σ kn md declarations bound p -> graph worker(nt_argument heads bound rec depth raw) true
 | nt_constructor heads bound rec depth head u true raw=>forall Γ t, #|Γ|=depth -> rec=nested_rec_flags Σ Γ -> trans t=raw ->
   All(fun h=>lookup_env Σ h.1.(inductive_mind)=None) heads ->
   nested_reduction_metadata Σ.1 t -> forall p:nested_positive_container Σ kn md heads Γ head u t, nested_container_fixfree Σ kn md declarations bound p -> graph worker(nt_constructor heads bound rec depth head u true raw) true
 | _=>True end.

Lemma nested_exhaustive_declared_head_inactive (heads:list nesting_head) ind (u:Instance.t) container body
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
Theorem nested_exhaustive_inspection_complete request
 (accessible:Acc(nested_inspection_descent declarations kn) request) :
 nested_exhaustive_request_complete request.
Proof.
 destruct request as [heads bound rec depth raw|heads bound rec depth head u reduce raw| | | ];
   cbn[nested_exhaustive_request_complete];try exact I.
 - intros Γ t scoped flags erased missing valid positive free. subst depth raw rec.
   destruct(nested_exhaustive_inspection_total declarations kn (abstract_ind_instance md) (map ind_realargs md.(ind_bodies)) sources_accessible _ accessible I)
     as [result executed].
   assert(result=true).
   { eapply(nested_executed_argument_complete wfΣ hInj hHeads translated kn md);eassumption. }
   now subst result.
 - destruct reduce;cbn;[|exact I]. intros Γ t scoped flags erased missing valid positive free. subst depth raw rec.
   destruct(nested_exhaustive_inspection_total declarations kn (abstract_ind_instance md) (map ind_realargs md.(ind_bodies)) sources_accessible _ accessible I)
     as [result executed].
   assert(result=true).
   { eapply(nested_executed_container_complete wfΣ hInj hHeads translated kn md);eassumption. }
   now subst result.
Qed.

Theorem nested_exhaustive_argument_complete heads bound Γ t
 (positive:nested_positive_argument Σ kn md heads Γ t)(free:nested_argument_fixfree Σ kn md declarations bound positive)
 (missing:All(fun h=>lookup_env Σ h.1.(inductive_mind)=None) heads)
 (accessible:Acc(nested_inspection_descent declarations kn)(nt_argument heads bound (nested_rec_flags Σ Γ) #|Γ|(trans t)))
 (valid_term:nested_reduction_metadata Σ.1 t) :
 template_nested_exhaustive declarations kn(abstract_ind_instance md)(map ind_realargs md.(ind_bodies))
  (nt_argument heads bound (nested_rec_flags Σ Γ) #|Γ|(trans t)) ↦ true.
Proof.
 apply template_nested_exhaustive_graph_value.
 exact(nested_exhaustive_inspection_complete _ accessible Γ t eq_refl eq_refl eq_refl missing valid_term positive free).
Qed.

Theorem nested_exhaustive_constructor_graph_complete i Γ t
 (positive:nested_positive_constructor Σ kn md i Γ t)(free:nested_outer_fixfree Σ kn md declarations positive) :
 Acc(nested_inspection_descent declarations kn)
  (nt_constructor [] None (nested_rec_flags Σ Γ) #|Γ| (mkInd kn i) (abstract_ind_instance md) false(trans t)) ->
 nested_reduction_metadata Σ.1 t ->
 graph worker(nt_constructor [] None (nested_rec_flags Σ Γ) #|Γ| (mkInd kn i) (abstract_ind_instance md) false(trans t)) true.
Proof.
 intros accessible valid.
 destruct(nested_exhaustive_inspection_total declarations kn (abstract_ind_instance md) (map ind_realargs md.(ind_bodies)) sources_accessible _ accessible I)
   as [result executed].
 assert(result=true).
 { eapply(nested_executed_constructor_complete wfΣ hInj hHeads translated kn md);eassumption. }
 now subst result.
Qed.

Theorem template_nested_exhaustive_constructor_complete i t
 (positive:nested_positive_constructor Σ kn md i [] t)(free:nested_outer_fixfree Σ kn md declarations positive)
 (accessible:Acc(nested_inspection_descent declarations kn)
  (nt_constructor [] None [] 0 (mkInd kn i)(abstract_ind_instance md) false(trans t)))
 (valid_term:nested_reduction_metadata Σ.1 t) :
 template_nested_exhaustive_constructor declarations kn(abstract_ind_instance md)(map ind_realargs md.(ind_bodies))
  i(trans t) ↦ true.
Proof.
 apply template_nested_exhaustive_graph_value.
 exact(nested_exhaustive_constructor_graph_complete i [] t positive free accessible valid_term).
Qed.

Context(wfAr:wf(arities_env Σ kn md))(fresh:lookup_env Σ kn=None).

Theorem template_nested_exhaustive_constructors_complete rawmd i rawconstructors constructors
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (inputs:All2(nested_constructor_input (Σ:=Σ) kn md i) rawconstructors constructors)
 (positive:All(fun cd=>nested_fixfree_constructor Σ kn md declarations i [] cd.(cstr_type)) constructors)
 (accessible:All(fun cd=>Acc(nested_inspection_descent declarations kn)
  (nt_constructor [] None [] 0(mkInd kn i)(nested_template_instance rawmd) false
   (name_inductive_block kn #|rawmd.(Ast.Env.ind_bodies)| 0
     (nested_template_instance rawmd) cd.(Ast.Env.cstr_type)))) rawconstructors)
  :
 nested_exhaustive_check_constructors declarations kn rawmd(map ind_realargs md.(ind_bodies))
  i rawconstructors ↦ true.
Proof.
 induction inputs as [|raw cd raws cds [[typed encoded] shape] inputs ih].
 - apply hasdef_ret.
 - destruct(nested_all_uncons positive) as [first rest].
   destruct(nested_all_uncons accessible) as [head_access tail_access].
   cbn[nested_exhaustive_check_constructors].
   eapply hasdef_bind with (w:=true); [|exact(ih rest tail_access)].
   cbn. rw instance bodycount -encoded in head_access |- *.
   destruct(translated_constructor_naming kn #|md.(ind_bodies)| #|md.(ind_params)|
    (abstract_ind_instance md) cd) as [args [indices erased]].
   rw erased in head_access |- *.
   apply(template_nested_exhaustive_constructor_complete i _ (projT1 first) (projT2 first) head_access).
   destruct typed as [source_sort source_typed].
   exact(nested_typed_arities_reduction_metadata kn md _ _ _ wfAr fresh source_typed).
Qed.

Theorem template_nested_exhaustive_bodies_complete rawmd start rawbodies bodies
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (inputs:All2i(fun i raw body=>All2(nested_constructor_input (Σ:=Σ) kn md i)
   raw.(Ast.Env.ind_ctors) body.(ind_ctors)) start rawbodies bodies)
 (positive:Alli(fun i body=>All(fun cd=>nested_fixfree_constructor Σ kn md declarations i [] cd.(cstr_type))
   body.(ind_ctors)) start bodies)
 (accessible:Alli(fun i body=>All(fun cd=>Acc(nested_inspection_descent declarations kn)
  (nt_constructor [] None [] 0(mkInd kn i)(nested_template_instance rawmd) false
   (name_inductive_block kn #|rawmd.(Ast.Env.ind_bodies)| 0
    (nested_template_instance rawmd) cd.(Ast.Env.cstr_type)))) body.(Ast.Env.ind_ctors)) start rawbodies)
  :
 nested_exhaustive_check_bodies declarations kn rawmd(map ind_realargs md.(ind_bodies)) start rawbodies ↦ true.
Proof.
 induction inputs as [|start raw body raws bodies head inputs ih].
 - apply hasdef_ret.
 - dependent destruction positive. dependent destruction accessible.
   eapply hasdef_bind with (w:=true).
   + eapply template_nested_exhaustive_constructors_complete; eassumption.
   + eapply ih; eassumption.
Qed.

Theorem template_nested_exhaustive_block_complete rawmd
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (arities:map(fun body=>(rawmd.(Ast.Env.ind_npars)+template_assumptions body.(Ast.Env.ind_indices))%nat)
   rawmd.(Ast.Env.ind_bodies)=map ind_realargs md.(ind_bodies))
 (inputs:All2i(fun i raw body=>All2(nested_constructor_input (Σ:=Σ) kn md i)
   raw.(Ast.Env.ind_ctors) body.(ind_ctors)) 0 rawmd.(Ast.Env.ind_bodies) md.(ind_bodies))
 (positive:Alli(fun i body=>All(fun cd=>nested_fixfree_constructor Σ kn md declarations i [] cd.(cstr_type))
   body.(ind_ctors)) 0 md.(ind_bodies))
 (accessible:nested_block_accessible declarations kn rawmd)
  :
 template_nested_exhaustive_block declarations kn rawmd ↦ true.
Proof.
 unfold template_nested_exhaustive_block. rw arities.
 eapply template_nested_exhaustive_bodies_complete; eassumption.
Qed.

End Completeness.
