(* Distributed under the terms of the MIT license. *)
(** Exhaustive nested positivity is complete for declarative witnesses under
    source and inspection accessibility. Sources may contain reducible children.
    Computational metadata derived from typing ensures every symbolic reduction
    passes its guard; recursive field executions are derived by accessibility
    induction. Neither normal-source nor guard-passage hypotheses are required. *)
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
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Import TemplateConversionTranslation TemplateConversionEnvironment TemplateConversionBlock.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Section RawStep.
Context (declarations:Ast.Env.global_declarations) (kn:kername) (instance:Instance.t) (arities:list nat).
Let worker := nested_exhaustive_body declarations kn instance arities.
Lemma nested_exhaustive_argument_step_complete heads depth t next
 (reduced:nested_template_reduct declarations t=Some next)
 (accepted:graph worker (nt_argument heads depth next) true) :
 graph worker (nt_argument heads depth t) true.
Proof.
 pose proof(nested_template_reduct_selected _ _ _ reduced) as selected.
 unfold graph. apply orec_returns_graph.
 change(orec_returns worker (nested_exhaustive_argument_body declarations kn instance arities heads depth t) true).
 unfold nested_exhaustive_argument_body.
 destruct(nested_template_absent kn depth t); [constructor|].
 assert(fallback:orec_returns worker
   (let '(head,args):=AstUtils.decompose_app t in
    match head with
    | Ast.tInd ind u=>
      if existsb(fun h=>eqb h (ind,u)) heads then o_ret(forallb(nested_template_absent kn depth) args)
      else if eqb ind.(inductive_mind) kn then
        o_ret(direct_positive_occurrence kn instance arities t && forallb(nested_template_absent kn depth) args)
      else nested_exhaustive_open declarations kn instance arities heads depth ind u args
    | _=>match nested_template_reduct declarations t with
      | Some next=>nested_template_call(nt_argument heads depth next) o_ret
      | None=>o_ret false end end) true).
 { destruct(AstUtils.decompose_app t) as [head args] eqn:shape.
   destruct head; try (rw reduced; eapply returns_call; [exact accepted|constructor]).
   rw (nested_inductive_reduct_none _ _ _ _ _ shape) in selected. discriminate. }
 destruct t; try exact fallback.
 - cbn[direct_positivity_reduct] in selected. discriminate.
Qed.
Lemma nested_exhaustive_argument_occurrence_complete heads depth ind u args
 (current:ind.(inductive_mind)=kn)
 (occurs:direct_positive_occurrence kn instance arities (Ast.mkApps(Ast.tInd ind u) args)=true)
 (absent:forallb(nested_template_absent kn depth) args=true) :
 graph worker (nt_argument heads depth (Ast.mkApps(Ast.tInd ind u) args)) true.
Proof.
 unfold graph. apply orec_returns_graph.
 change(orec_returns worker (nested_exhaustive_argument_body declarations kn instance arities heads depth
   (Ast.mkApps(Ast.tInd ind u) args)) true).
 unfold nested_exhaustive_argument_body.
 destruct(nested_template_absent kn depth (Ast.mkApps(Ast.tInd ind u) args)); [constructor|].
 destruct args as [|a args]; cbn[Ast.mkApps AstUtils.decompose_app] in occurs |- *.
 all: destruct(existsb(fun h=>eqb h (ind,u)) heads); [rw absent; constructor|].
 all: rw current eqb_refl occurs absent; constructor.
Qed.
End RawStep.
Section Raw.
Context (declarations:Ast.Env.global_declarations)(kn:kername)(instance:Instance.t)(arities:list nat).
Let worker:=nested_exhaustive_body declarations kn instance arities.
Lemma nested_exhaustive_container_step_complete heads depth head u t next
 (reduced:nested_template_reduct declarations t=Some next)
 (accepted:graph worker(nt_constructor heads depth head u true next) true) :
 graph worker(nt_constructor heads depth head u true t) true.
Proof.
 pose proof(nested_template_reduct_selected _ _ _ reduced) as selected.
 unfold graph. apply orec_returns_graph.
 change(orec_returns worker(nested_template_constructor_body declarations kn heads depth head u true t) true).
 unfold nested_template_constructor_body.
 assert(fallback:orec_returns worker
  (let '(h,args):=AstUtils.decompose_app t in
   if match h with Ast.tInd i v=>eqb i head && eqb v u && forallb(nested_template_absent kn depth) args
      | _=>false end then o_ret true else
   match nested_template_reduct declarations t with
   | Some next=>nested_template_call(nt_constructor heads depth head u true next) o_ret
   | None=>o_ret false end) true).
 { destruct(AstUtils.decompose_app t) as [h args] eqn:shape.
   destruct h; try(rw reduced;eapply returns_call;[exact accepted|constructor]).
   rw(nested_inductive_reduct_none _ _ _ _ _ shape) in selected. discriminate. }
 destruct t; try exact fallback.
 cbn[direct_positivity_reduct] in selected. discriminate.
Qed.
End Raw.
Lemma nested_exhaustive_argument_absent_complete declarations kn instance arities heads depth t
 (absent:nested_template_absent kn depth t=true) :
 graph(nested_exhaustive_body declarations kn instance arities)(nt_argument heads depth t) true.
Proof.
 unfold graph. apply orec_returns_graph.
 change(orec_returns(nested_exhaustive_body declarations kn instance arities)
  (nested_exhaustive_argument_body declarations kn instance arities heads depth t) true).
 unfold nested_exhaustive_argument_body. rw absent. constructor.
Qed.

Lemma nested_exhaustive_argument_active_complete declarations kn instance arities heads depth ind u args
 (active:In(ind,u) heads)
 (absent:forallb(nested_template_absent kn depth) args) :
 graph(nested_exhaustive_body declarations kn instance arities)
  (nt_argument heads depth(Ast.mkApps(Ast.tInd ind u) args)) true.
Proof.
 assert(found:existsb(fun h=>eqb h(ind,u)) heads=true).
 { apply existsb_exists. exists(ind,u). split; [exact active|apply eqb_refl]. }
 unfold graph. apply orec_returns_graph.
 change(orec_returns(nested_exhaustive_body declarations kn instance arities)
  (nested_exhaustive_argument_body declarations kn instance arities heads depth(Ast.mkApps(Ast.tInd ind u) args)) true).
 unfold nested_exhaustive_argument_body.
 destruct(nested_template_absent kn depth(Ast.mkApps(Ast.tInd ind u) args)); [constructor|].
 destruct args as [|a args]; cbn[Ast.mkApps AstUtils.decompose_app] in absent |- *;
 rw found absent; constructor.
Qed.

Section Completeness.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)
 (hInj:forall universes, ∥ Property1(Σ.1,universes) ∥)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations)
 (kn:kername)(md:mutual_inductive_body).
Let worker:=nested_exhaustive_body declarations kn(abstract_ind_instance md)(map ind_realargs md.(ind_bodies)).
Context(sources_accessible:nested_sources_accessible declarations kn).

Definition nested_exhaustive_request_complete q : Prop :=
 match q with
 | nt_argument heads depth raw=>forall Γ t, #|Γ|=depth -> trans t=raw ->
   All(fun h=>lookup_env Σ h.1.(inductive_mind)=None) heads ->
   nested_reduction_metadata Σ.1 t -> nested_positive_argument Σ kn md heads Γ t -> graph worker(nt_argument heads depth raw) true
 | nt_constructor heads depth head u true raw=>forall Γ t, #|Γ|=depth -> trans t=raw ->
   All(fun h=>lookup_env Σ h.1.(inductive_mind)=None) heads ->
   nested_reduction_metadata Σ.1 t -> nested_positive_container Σ kn md heads Γ head u t -> graph worker(nt_constructor heads depth head u true raw) true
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
 induction accessible as [request smaller ih].
 destruct request as [heads depth raw|heads depth head u reduce raw| | | ]; cbn[nested_exhaustive_request_complete]; try exact I.
 - assert(interpret:forall (incoming_heads:list nesting_head) Γ t,
     incoming_heads=heads -> #|Γ|=depth -> trans t=raw ->
     All(fun h=>lookup_env Σ h.1.(inductive_mind)=None) incoming_heads ->
     nested_reduction_metadata Σ.1 t -> nested_positive_argument Σ kn md incoming_heads Γ t -> graph worker(nt_argument heads depth raw) true).
   { fix complete 9. intros incoming_heads Γ t heads_equal scoped erased missing valid_term positive.
   rw -erased.
   destruct(nested_template_absent kn depth(trans t)) eqn:present.
   { now apply nested_exhaustive_argument_absent_complete. }
   destruct positive as
    [heads0 Γ0 t0 free
    |heads0 Γ0 args ind body count free current
    |heads0 Γ0 na sA sB A B free positive
    |heads0 Γ0 na sort b A B T positive
    |heads0 Γ0 t0 reduct reduction positive
    |heads0 Γ0 ind u args member free
    |heads0 Γ0 ind u args container body nrec declared single indices index foreign parameters bounded arity absent closed positive].
   all: subst heads0.
   + rw -scoped (nested_absent_trans kn Γ0 t0 free) in present; discriminate.
   + cbn[trans]. apply nested_exhaustive_argument_occurrence_complete.
     * exact(proj1 current).
     * eapply direct_positive_occurrence_complete; eassumption.
     * rw -scoped. now apply nested_free_arguments.
   + cbn[nested_reduction_metadata] in valid_term. apply andb_and in valid_term as [valid_A valid_B].
     assert(edge:nested_inspection_descent declarations kn
       (nt_argument heads (S depth)(trans B))(nt_argument heads depth raw)).
     { rw -erased. cbn[trans]. apply nid_argument_product; [exact present|].
       rw -scoped. now apply nested_absent_trans. }
     pose proof(ih _ edge
       (vass na sA A::Γ0) B (f_equal S scoped) eq_refl missing valid_B positive) as accepted.
     unfold graph,worker. cbn[nested_exhaustive_body]. unfold nested_exhaustive_argument_body.
     rw present. cbn[trans]. rw -scoped (nested_absent_trans kn Γ0 A free).
     rw -scoped in accepted.
     apply orec_returns_graph. eapply returns_call; [exact accepted|constructor].
   + assert(valid_next:nested_reduction_metadata Σ.1 (subst0 [b] B)).
     { eapply nested_reduction_metadata_let; exact valid_term. }
     assert(edge:nested_inspection_descent declarations kn
       (nt_argument heads depth(trans(subst0 [b] B)))(nt_argument heads depth raw)).
     { rw -erased trans_subst. now apply nid_argument_let. }
     pose proof(ih _ edge
       Γ0 (subst0 [b] B) scoped eq_refl missing valid_next positive) as accepted.
     unfold graph,worker. cbn[nested_exhaustive_body]. unfold nested_exhaustive_argument_body.
     rw present. cbn[trans]. rw -(trans_subst B [b] 0).
     apply orec_returns_graph. eapply returns_call; [exact accepted|constructor].
   + destruct reduction as [t0|t0 next reduct step tail].
     * rw erased. exact(complete heads Γ0 t0 eq_refl scoped erased missing valid_term positive).
     * pose proof(nested_metadata_step_trans wfΣ translated _ _ _ step valid_term) as raw_step.
       pose proof(nested_reduction_metadata_step wfΣ _ _ _ step valid_term) as valid_next.
       assert(edge:nested_inspection_descent declarations kn
         (nt_argument heads depth(trans next))(nt_argument heads depth raw)).
       { rw -erased. now apply nid_argument_reduction. }
       pose proof(ih _ edge
         Γ0 next scoped eq_refl missing valid_next (npa_reduction _ _ _ _ _ _ _ tail positive)) as accepted.
       eapply nested_exhaustive_argument_step_complete; eassumption.
   + cbn[trans]. apply nested_exhaustive_argument_active_complete; [exact member|].
     rw -scoped. now apply nested_free_arguments.
   + destruct ind as [name idx]. cbn in index. subst idx.
     pose proof(nested_exhaustive_declared_head_inactive heads (mkInd name 0) u container body missing declared) as inactive.
     destruct(nested_opening_metadata_trans wfΣ translated kn Γ0 (mkInd name 0) u args container body nrec
       declared single indices eq_refl foreign parameters bounded arity absent closed)
       as [rawmd [rawbody [[[[[block metadata] lookup] valid] candidate] sources]]].
     rw single in metadata.
     pose proof(nested_declared_body_sources_typed (wfΣ:=wfΣ) name container body declared) as source_types.
     rw -scoped in present |- *.
     eapply(nested_declarative_exhaustive_open_complete wfΣ hInj translated kn md heads Γ0 name u args
       container body nrec); try eassumption.
     * rw scoped erased. constructor. exact smaller.
     * intros selected fresh cd member abstracted abstraction field_positive.
       assert(raw_fresh:nested_template_freshb declarations kn selected heads (map trans args)
         (map(nested_template_source(mkInd name 0) rawmd) rawbody.(Ast.Env.ind_ctors))).
       { now rw sources. }
       destruct(All_In _ _ _ member source_types) as [typed_source].
       destruct(nested_original_abstraction_trans wfΣ hInj translated name container body rawmd rawbody
         (mkInd selected 0) nrec cd abstracted block parameters metadata typed_source abstraction) as [raw_abstraction].
       destruct(nested_translated_block_data _ _ _ block) as [params [instance npars]].
       assert(edge:nested_inspection_descent declarations kn
         (nt_constructor ((mkInd selected 0,u)::heads) depth (mkInd selected 0) u true
           (trans(nested_constructor_instance u(firstn container.(ind_npars) args) abstracted)))
         (nt_argument heads depth raw)).
       { rw -erased -scoped nested_constructor_instance_trans -firstn_map -npars.
         eapply nid_nested with (md:=rawmd)(body:=rawbody)(nrec:=nrec)
           (source:=nested_template_source(mkInd name 0) rawmd
             (trans_constructor_body name 1 #|container.(ind_params)| (abstract_ind_instance container) cd)).
         - exact present.
         - apply AstUtils.decompose_app_mkApps. reflexivity.
         - exact inactive.
         - exact lookup.
         - exact valid.
         - exact raw_fresh.
         - exact candidate.
         - rw(template_translated_inductive_constructors _ _ _ _ _ _ metadata) map_map.
           apply in_map_iff. exists cd. split; [reflexivity|exact member].
         - exact raw_abstraction. }
       destruct(nested_selected_fresh_readback translated kn selected heads args _ raw_fresh)
         as [[[selected_missing apart] distinct] actual_free].
       assert(missing_extended:All(fun h=>lookup_env Σ h.1.(inductive_mind)=None)((mkInd selected 0,u)::heads)).
       { constructor; assumption. }
       assert(valid_field:nested_reduction_metadata Σ.1
         (nested_constructor_instance u(firstn container.(ind_npars) args) abstracted)).
       { apply nested_constructor_instance_reduction_metadata.
         - eapply nested_abstraction_reduction_metadata; [exact wfΣ|exact abstraction|].
           destruct typed_source as [source_sort source_typed].
           exact(nested_typed_reduction_metadata (Σ:=(Σ.1,container.(ind_universes))) wfΣ source_typed).
         - apply All_forallb, All_firstn. now apply forallb_All. }
       rw scoped. exact(ih _ edge
         Γ0 _ scoped eq_refl missing_extended valid_field field_positive).
   } intros Γ t scoped erased missing valid_term positive.
   exact(interpret heads Γ t eq_refl scoped erased missing valid_term positive).
 - destruct reduce; [|exact I].
   assert(interpret:forall (incoming_heads:list nesting_head) incoming_head incoming_u Γ t,
     incoming_heads=heads -> incoming_head=head -> incoming_u=u -> #|Γ|=depth -> trans t=raw ->
     All(fun h=>lookup_env Σ h.1.(inductive_mind)=None) incoming_heads ->
     nested_reduction_metadata Σ.1 t -> nested_positive_container Σ kn md incoming_heads Γ incoming_head incoming_u t ->
     graph worker(nt_constructor heads depth head u true raw) true).
   { fix complete 13. intros incoming_heads incoming_head incoming_u Γ t
       heads_equal head_equal instance_equal scoped erased missing valid_term positive. rw -erased.
   destruct positive as
    [heads0 Γ0 marker u0 args free
    |heads0 Γ0 marker u0 na sA sB A B positiveA positiveB
    |heads0 Γ0 marker u0 na sort b A B T positive
    |heads0 Γ0 marker u0 t0 reduct reduction positive].
   all: subst heads0 marker u0.
   + pose proof(nested_free_arguments kn Γ0 args free) as absent. rw scoped in absent.
     unfold graph,worker. cbn[nested_exhaustive_body]. unfold nested_template_constructor_body.
     cbn[trans]. destruct args; cbn[map Ast.mkApps AstUtils.decompose_app] in absent |- *;
       rw !eqb_refl absent; constructor.
   + cbn[nested_reduction_metadata] in valid_term. apply andb_and in valid_term as [valid_A valid_B].
     assert(domain_edge:nested_inspection_descent declarations kn
       (nt_argument heads depth(trans A))(nt_constructor heads depth head u true raw)).
     { rw -erased. apply nid_constructor_domain. }
     assert(body_edge:nested_inspection_descent declarations kn
       (nt_constructor heads (S depth) head u true(trans B))
       (nt_constructor heads depth head u true raw)).
     { rw -erased. apply nid_constructor_body. }
     pose proof(ih _ domain_edge
       Γ0 A scoped eq_refl missing valid_A positiveA) as domain.
     pose proof(ih _ body_edge
       (vass na sA A::Γ0) B (f_equal S scoped) eq_refl missing valid_B positiveB) as body.
     unfold graph,worker. cbn[nested_exhaustive_body nested_template_constructor_body trans].
     apply orec_returns_graph. eapply returns_call; [exact domain|].
     eapply returns_call; [exact body|constructor].
   + assert(valid_next:nested_reduction_metadata Σ.1 (subst0 [b] B)).
     { eapply nested_reduction_metadata_let; exact valid_term. }
     assert(edge:nested_inspection_descent declarations kn
       (nt_constructor heads depth head u true(trans(subst0 [b] B)))
       (nt_constructor heads depth head u true raw)).
     { rw -erased trans_subst. apply nid_constructor_let. }
     pose proof(ih _ edge
       Γ0 (subst0 [b] B) scoped eq_refl missing valid_next positive) as accepted.
     unfold graph,worker. cbn[nested_exhaustive_body nested_template_constructor_body trans].
     rw -(trans_subst B [b] 0). apply orec_returns_graph. eapply returns_call; [exact accepted|constructor].
   + destruct reduction as [t0|t0 next reduct step tail].
     * rw erased. exact(complete heads head u Γ0 t0 eq_refl eq_refl eq_refl scoped erased missing valid_term positive).
     * pose proof(nested_metadata_step_trans wfΣ translated _ _ _ step valid_term) as raw_step.
       pose proof(nested_reduction_metadata_step wfΣ _ _ _ step valid_term) as valid_next.
       assert(edge:nested_inspection_descent declarations kn
         (nt_constructor heads depth head u true(trans next))
         (nt_constructor heads depth head u true raw)).
       { rw -erased. now apply nid_constructor_reduction. }
       pose proof(ih _ edge
         Γ0 next scoped eq_refl missing valid_next (npc_reduction _ _ _ _ _ _ _ _ _ tail positive)) as accepted.
       eapply nested_exhaustive_container_step_complete; eassumption.
   } intros Γ t scoped erased missing valid_term positive.
   exact(interpret heads head u Γ t eq_refl eq_refl eq_refl scoped erased missing valid_term positive).
Qed.

Theorem nested_exhaustive_argument_complete heads Γ t
 (positive:nested_positive_argument Σ kn md heads Γ t)
 (missing:All(fun h=>lookup_env Σ h.1.(inductive_mind)=None) heads)
 (accessible:Acc(nested_inspection_descent declarations kn)(nt_argument heads #|Γ|(trans t)))
 (valid_term:nested_reduction_metadata Σ.1 t) :
 template_nested_exhaustive declarations kn(abstract_ind_instance md)(map ind_realargs md.(ind_bodies))
  (nt_argument heads #|Γ|(trans t)) ↦ true.
Proof.
 apply template_nested_exhaustive_graph_value.
 exact(nested_exhaustive_inspection_complete _ accessible Γ t eq_refl eq_refl missing valid_term positive).
Qed.

Theorem nested_exhaustive_constructor_graph_complete i Γ t
 (positive:nested_positive_constructor Σ kn md i Γ t) :
 Acc(nested_inspection_descent declarations kn)
  (nt_constructor [] #|Γ| (mkInd kn i) (abstract_ind_instance md) false(trans t)) ->
 nested_reduction_metadata Σ.1 t ->
 graph worker(nt_constructor [] #|Γ| (mkInd kn i) (abstract_ind_instance md) false(trans t)) true.
Proof.
 induction positive as [Γ args free|Γ na sA sB A B positiveA positiveB ih|Γ na sort b A B T positive ih];
 intros accessible valid_term.
 - pose proof(nested_free_arguments kn Γ args free) as absent.
   unfold graph,worker. cbn[nested_exhaustive_body]. unfold nested_template_constructor_body.
   cbn[trans]. destruct args; cbn[map Ast.mkApps AstUtils.decompose_app] in absent |- *;
     rw !eqb_refl absent; constructor.
 - cbn[nested_reduction_metadata] in valid_term. apply andb_and in valid_term as [valid_A valid_B].
   assert(domain_edge:nested_inspection_descent declarations kn
     (nt_argument [] #|Γ|(trans A))
     (nt_constructor [] #|Γ| (mkInd kn i)(abstract_ind_instance md) false(trans(tProd na sA sB A B)))).
   { apply nid_constructor_domain. }
   assert(body_edge:nested_inspection_descent declarations kn
     (nt_constructor [] (S #|Γ|)(mkInd kn i)(abstract_ind_instance md) false(trans B))
     (nt_constructor [] #|Γ| (mkInd kn i)(abstract_ind_instance md) false(trans(tProd na sA sB A B)))).
   { apply nid_constructor_body. }
   pose proof(nested_exhaustive_inspection_complete _ (Acc_inv accessible domain_edge)
     Γ A eq_refl eq_refl All_nil valid_A positiveA) as domain.
   pose proof(ih (Acc_inv accessible body_edge)
     valid_B) as body.
   unfold graph,worker. cbn[nested_exhaustive_body nested_template_constructor_body trans].
   apply orec_returns_graph. eapply returns_call; [exact domain|].
   eapply returns_call; [exact body|constructor].
 - assert(valid_next:nested_reduction_metadata Σ.1(subst0 [b] B)).
   { eapply nested_reduction_metadata_let; exact valid_term. }
   assert(edge:nested_inspection_descent declarations kn
     (nt_constructor [] #|Γ| (mkInd kn i)(abstract_ind_instance md) false(trans(subst0 [b] B)))
     (nt_constructor [] #|Γ| (mkInd kn i)(abstract_ind_instance md) false(trans(tLetIn na sort b A B T)))).
   { rw trans_subst. apply nid_constructor_let. }
   pose proof(ih (Acc_inv accessible edge) valid_next) as accepted.
   unfold graph,worker. cbn[nested_exhaustive_body nested_template_constructor_body trans].
   rw -(trans_subst B [b] 0). apply orec_returns_graph. eapply returns_call; [exact accepted|constructor].
Qed.

Theorem template_nested_exhaustive_constructor_complete i t
 (positive:nested_positive_constructor Σ kn md i [] t)
 (accessible:Acc(nested_inspection_descent declarations kn)
  (nt_constructor [] 0 (mkInd kn i)(abstract_ind_instance md) false(trans t)))
 (valid_term:nested_reduction_metadata Σ.1 t) :
 template_nested_exhaustive_constructor declarations kn(abstract_ind_instance md)(map ind_realargs md.(ind_bodies))
  i(trans t) ↦ true.
Proof.
 apply template_nested_exhaustive_graph_value.
 exact(nested_exhaustive_constructor_graph_complete i [] t positive accessible valid_term).
Qed.

Context(wfAr:wf(arities_env Σ kn md))(fresh:lookup_env Σ kn=None).

Theorem template_nested_exhaustive_constructors_complete rawmd i rawconstructors constructors
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (inputs:All2(nested_constructor_input (Σ:=Σ) kn md i) rawconstructors constructors)
 (positive:All(fun cd=>nested_positive_constructor Σ kn md i [] cd.(cstr_type)) constructors)
 (accessible:All(fun cd=>Acc(nested_inspection_descent declarations kn)
  (nt_constructor [] 0(mkInd kn i)(nested_template_instance rawmd) false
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
   apply(template_nested_exhaustive_constructor_complete i _ first head_access).
   destruct typed as [source_sort source_typed].
   exact(nested_typed_arities_reduction_metadata kn md _ _ _ wfAr fresh source_typed).
Qed.

Theorem template_nested_exhaustive_bodies_complete rawmd start rawbodies bodies
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (inputs:All2i(fun i raw body=>All2(nested_constructor_input (Σ:=Σ) kn md i)
   raw.(Ast.Env.ind_ctors) body.(ind_ctors)) start rawbodies bodies)
 (positive:Alli(fun i body=>All(fun cd=>nested_positive_constructor Σ kn md i [] cd.(cstr_type))
   body.(ind_ctors)) start bodies)
 (accessible:Alli(fun i body=>All(fun cd=>Acc(nested_inspection_descent declarations kn)
  (nt_constructor [] 0(mkInd kn i)(nested_template_instance rawmd) false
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
 (positive:Alli(fun i body=>All(fun cd=>nested_positive_constructor Σ kn md i [] cd.(cstr_type))
   body.(ind_ctors)) 0 md.(ind_bodies))
 (accessible:nested_block_accessible declarations kn rawmd)
  :
 template_nested_exhaustive_block declarations kn rawmd ↦ true.
Proof.
 unfold template_nested_exhaustive_block. rw arities.
 eapply template_nested_exhaustive_bodies_complete; eassumption.
Qed.

End Completeness.
