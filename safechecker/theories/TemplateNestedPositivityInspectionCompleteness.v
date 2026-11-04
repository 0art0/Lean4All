(* Distributed under the terms of the MIT license. *)
(** Recursive completeness for normal constructor sources. Inspection accessibility
    supplies the recursion order. Computational metadata established by typing is
    preserved through source abstraction and instantiated field inspection, so
    every selected symbolic step passes its reduction guard. The block iff theorem
    needs no separate guard-passage hypothesis. Normal-source and termination
    obligations remain explicit; the public kernel assumptions are unchanged. *)
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPositivityReduction PCUICGuardSpecification PCUICNestedPositivity.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations TemplateConversionEnvironmentModel
 TemplateNestedPositivity TemplateNestedPositivityReduction TemplateNestedPositivityRawSoundness
 TemplateNestedPositivityTotal TemplateNestedPositivityAbstractionNormal TemplateNestedPositivityOrdinaryCompleteness
 TemplateNestedPositivityOpeningSimulation TemplateNestedPositivityOpeningReflection TemplateNestedPositivityOpeningCompleteness
 TemplateDirectPositivityCompleteness TemplateNestedPositivityStructuralSimulation TemplateNestedPositivityReductionCompleteness
 TemplateNestedPositivityInstantiation TemplateNestedPositivityFresh PCUICNestedPositivitySourceTyping
 TemplateNestedPositivityAbstractionReflection PCUICPositivityReduce PartialFixpointGraph
 TemplateNestedPositivityCorrectness TemplateNestedPositivityAPI TemplateBlockReadback TemplateIndCheck
 PCUICNestedPositivityReductionMetadata TemplateNestedPositivityGuardConditions.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityCaptureBridge.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityFixfree.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Import TemplateConversionTranslation TemplateConversionEnvironment TemplateConversionBlock.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Lemma nested_argument_absent_complete declarations kn instance arities heads bound rec depth t
 (absent:nested_template_absent kn depth t=true) :
 graph(nested_template_body declarations kn instance arities)(nt_argument heads bound rec depth t) true.
Proof.
 unfold graph. apply orec_returns_graph.
 change(orec_returns(nested_template_body declarations kn instance arities)
  (nested_template_argument_body declarations (nested_declared_set declarations) kn instance arities heads bound rec depth t) true).
 unfold nested_template_argument_body. rw absent. constructor.
Qed.

Lemma nested_argument_active_complete declarations kn instance arities heads bound rec depth ind u args
 (active:In(ind,u) heads)
 (absent:forallb(nested_template_absent kn depth) args) :
 graph(nested_template_body declarations kn instance arities)
  (nt_argument heads bound rec depth(Ast.mkApps(Ast.tInd ind u) args)) true.
Proof.
 assert(found:existsb(fun h=>eqb h(ind,u)) heads=true).
 { apply existsb_exists. exists(ind,u). split; [exact active|apply eqb_refl]. }
 unfold graph. apply orec_returns_graph.
 change(orec_returns(nested_template_body declarations kn instance arities)
  (nested_template_argument_body declarations (nested_declared_set declarations) kn instance arities heads bound rec depth(Ast.mkApps(Ast.tInd ind u) args)) true).
 unfold nested_template_argument_body.
 destruct(nested_template_absent kn depth(Ast.mkApps(Ast.tInd ind u) args)); [constructor|].
 destruct args as [|a args]; cbn[Ast.mkApps AstUtils.decompose_app] in absent |- *;
 rw found absent; constructor.
Qed.

Section Completeness.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)
 (hInj:forall universes, ∥ Property1(Σ.1,universes) ∥)
 (hHeads:forall universes, ∥ DeclarativeNeutralInjectivity(Σ.1,universes) ∥)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations)
 (kn:kername)(md:mutual_inductive_body).
Let worker:=nested_template_body declarations kn(abstract_ind_instance md)(map ind_realargs md.(ind_bodies)).
Context(normal:forall depth ind u args rawmd rawbody,
 template_inductive declarations ind=Some(rawmd,rawbody) ->
 nested_raw_open_valid kn depth ind u args rawmd rawbody ->
 All(nested_abstraction_normal declarations)
  (map(nested_template_source ind rawmd) rawbody.(Ast.Env.ind_ctors))).

Lemma nested_normal_sources_accessible : nested_sources_accessible declarations kn.
Proof.
 intros depth ind u args rawmd rawbody found valid.
 eapply All_impl; [exact(normal depth ind u args rawmd rawbody found valid)|].
 intros source source_normal. now apply nested_abstraction_normal_accessible.
Qed.

Definition nested_request_complete q : Prop :=
 match q with
 | nt_argument heads bound rec depth raw=>forall Γ t, #|Γ|=depth -> rec=nested_rec_flags Σ Γ -> trans t=raw ->
   All(fun h=>lookup_env Σ h.1.(inductive_mind)=None) heads ->
   nested_reduction_metadata Σ.1 t -> forall p:nested_positive_argument Σ kn md heads Γ t, nested_argument_fixfree Σ kn md declarations bound p -> graph worker(nt_argument heads bound rec depth raw) true
 | nt_constructor heads bound rec depth head u true raw=>forall Γ t, #|Γ|=depth -> rec=nested_rec_flags Σ Γ -> trans t=raw ->
   All(fun h=>lookup_env Σ h.1.(inductive_mind)=None) heads ->
   nested_reduction_metadata Σ.1 t -> forall p:nested_positive_container Σ kn md heads Γ head u t, nested_container_fixfree Σ kn md declarations bound p -> graph worker(nt_constructor heads bound rec depth head u true raw) true
 | _=>True end.

Lemma nested_declared_head_inactive (heads:list nesting_head) ind (u:Instance.t) container body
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
Theorem nested_normal_inspection_complete request
 (accessible:Acc(nested_inspection_descent declarations kn) request) :
 nested_request_complete request.
Proof.
 induction accessible as [request smaller ih].
 destruct request as [heads bound rec depth raw|heads bound rec depth head u reduce raw| | | ]; cbn[nested_request_complete]; try exact I.
 - assert(interpret:forall (incoming_heads:list nesting_head) Γ t,
     incoming_heads=heads -> #|Γ|=depth -> rec=nested_rec_flags Σ Γ -> trans t=raw ->
     All(fun h=>lookup_env Σ h.1.(inductive_mind)=None) incoming_heads ->
     nested_reduction_metadata Σ.1 t -> forall positive:nested_positive_argument Σ kn md incoming_heads Γ t, nested_argument_fixfree Σ kn md declarations bound positive -> graph worker(nt_argument heads bound rec depth raw) true).
   { fix complete 10. intros incoming_heads Γ t heads_equal scoped flags erased missing valid_term positive fixfree.
   rw -erased.
   destruct(nested_template_absent kn depth(trans t)) eqn:present.
   { now apply nested_argument_absent_complete. }
   destruct positive as
    [heads0 Γ0 t0 free
    |heads0 Γ0 args ind body count free current
    |heads0 Γ0 na sA sB A B free positive
    |heads0 Γ0 na sort b A B T positive
    |heads0 Γ0 t0 reduct reduction positive
    |heads0 Γ0 ind u args member free
    |heads0 Γ0 ind u args container body nrec declared single indices index foreign parameters bounded arity absent closed captures positive].
   all: subst heads0. all: cbn[nested_argument_fixfree] in fixfree.
   + rw -scoped (nested_absent_trans kn Γ0 t0 free) in present; discriminate.
   + cbn[trans]. apply nested_argument_occurrence_complete.
     * exact(proj1 current).
     * eapply direct_positive_occurrence_complete; eassumption.
     * rw -scoped. now apply nested_free_arguments.
   + cbn[nested_reduction_metadata] in valid_term. apply andb_and in valid_term as [valid_A valid_B].
     assert(edge:nested_inspection_descent declarations kn
       (nt_argument heads bound (nested_template_recursive declarations (trans A) :: rec) (S depth)(trans B))(nt_argument heads bound rec depth raw)).
     { rw -erased. cbn[trans]. apply nid_argument_product; [exact present|].
       rw -scoped. now apply nested_absent_trans. }
     pose proof(ih _ edge
       (vass na sA A::Γ0) B (f_equal S scoped) (eq_trans (f_equal (cons (nested_template_recursive declarations (trans A))) flags) (nested_rec_flags_translated_extend Σ declarations translated Γ0 na sA A)) eq_refl missing valid_B positive fixfree) as accepted.
     unfold graph,worker. cbn[nested_template_body]. unfold nested_template_argument_body.
     rw present. cbn[trans]. rw -scoped (nested_absent_trans kn Γ0 A free).
     rw -scoped in accepted.
     apply orec_returns_graph. eapply returns_call; [exact accepted|constructor].
   + assert(valid_next:nested_reduction_metadata Σ.1 (subst0 [b] B)).
     { eapply nested_reduction_metadata_let; exact valid_term. }
     assert(edge:nested_inspection_descent declarations kn
       (nt_argument heads bound rec depth(trans(subst0 [b] B)))(nt_argument heads bound rec depth raw)).
     { rw -erased trans_subst. now apply nid_argument_let. }
     pose proof(ih _ edge
       Γ0 (subst0 [b] B) scoped flags eq_refl missing valid_next positive fixfree) as accepted.
     unfold graph,worker. cbn[nested_template_body]. unfold nested_template_argument_body.
     rw present. cbn[trans]. rw -(trans_subst B [b] 0).
     apply orec_returns_graph. eapply returns_call; [exact accepted|constructor].
   + destruct reduction as [t0|t0 next reduct step tail].
     * rw erased. exact(complete heads Γ0 t0 eq_refl scoped flags erased missing valid_term positive (proj2 fixfree)).
     * pose proof(nested_metadata_step_trans wfΣ translated _ _ _ step valid_term) as raw_step.
       pose proof(eq_trans(nested_inspection_reduct_ungated _ _ _ _ (proj1 (proj1 fixfree))) raw_step) as gated_step.
       pose proof(nested_reduction_metadata_step wfΣ _ _ _ step valid_term) as valid_next.
       assert(edge:nested_inspection_descent declarations kn
         (nt_argument heads bound rec depth(trans next))(nt_argument heads bound rec depth raw)).
       { rw -erased. now apply nid_argument_reduction. }
       pose proof(ih _ edge
         Γ0 next scoped flags eq_refl missing valid_next (npa_reduction _ _ _ _ _ _ _ tail positive) (conj (proj2 (proj1 fixfree)) (proj2 fixfree))) as accepted.
       eapply nested_argument_step_complete; eassumption.
   + cbn[trans]. apply nested_argument_active_complete; [exact member|].
     rw -scoped. now apply nested_free_arguments.
   + destruct ind as [name idx]. cbn in index. subst idx.
     pose proof(nested_declared_head_inactive heads (mkInd name 0) u container body missing declared) as inactive.
     destruct(nested_opening_metadata_trans wfΣ translated kn Γ0 (mkInd name 0) u args container body nrec
       declared single indices eq_refl foreign parameters bounded (proj1(proj1 fixfree)) arity absent closed)
       as [rawmd [rawbody [[[[[block metadata] lookup] valid] candidate] sources]]].
     pose proof(normal #|Γ0| (mkInd name 0) u (map trans args) rawmd rawbody lookup valid) as source_normal.
     rw sources in source_normal. rw single in metadata.
     pose proof(nested_declared_body_sources_typed (wfΣ:=wfΣ) name container body declared) as source_types.
     rw -scoped in present |- *.
     rw flags. eapply(nested_declarative_normal_open_complete wfΣ hInj hHeads translated kn md (nested_fixfree_container Σ kn md declarations (Some (nested_boundary declarations (mkInd name 0) u (map trans args)))) heads bound Γ0 name u args
       container body nrec) with (admits:=proj2(proj1 fixfree))(recorded:=proj1(proj1 fixfree)); try eassumption.
     all: try (intros marker h1 h2 h3 h4 h5 h6; exact(nested_fixfree_opening_pack Σ kn md declarations _ _ _ _ _ _ _ _ (positive marker h1 h2 h3 h4 h5 h6) (proj2 fixfree marker h1 h2 h3 h4 h5 h6))).
     * rw scoped erased flags in smaller |- *. constructor. exact smaller.
     * exact nested_normal_sources_accessible.
     * intros selected fresh cd member abstracted abstraction field_positive.
       assert(raw_fresh:nested_template_freshb declarations kn selected heads (map trans args)
         (map(nested_template_source(mkInd name 0) rawmd) rawbody.(Ast.Env.ind_ctors))).
       { now rw sources. }
       destruct(All_In _ _ _ member source_types) as [typed_source].
       destruct(nested_original_abstraction_trans wfΣ hInj hHeads translated name container body rawmd rawbody
         (mkInd selected 0) nrec cd abstracted block parameters metadata typed_source abstraction) as [raw_abstraction].
       destruct(nested_translated_block_data _ _ _ block) as [params [instance npars]].
       assert(edge:nested_inspection_descent declarations kn
         (nt_constructor ((mkInd selected 0,u)::heads) (Some (nested_boundary declarations (mkInd name 0) u (map trans args))) rec depth (mkInd selected 0) u true
           (trans(nested_constructor_instance u(firstn container.(ind_npars) args) abstracted)))
         (nt_argument heads bound rec depth raw)).
       { rw -erased -scoped nested_constructor_instance_trans -firstn_map -npars.
         eapply nid_nested with (md:=rawmd)(body:=rawbody)(nrec:=nrec)
           (source:=nested_template_source(mkInd name 0) rawmd
             (trans_constructor_body name 1 #|container.(ind_params)| (abstract_ind_instance container) cd)).
         - exact present.
         - apply AstUtils.decompose_app_mkApps. reflexivity.
         - exact inactive.
         - exact lookup.
         - exact valid.
         - exact (proj2 (proj1 fixfree)).
         - rw flags. exact (eq_trans (nested_template_capture_free_spec _ 0 (tInd (mkInd name 0) u args)) captures).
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
       rw scoped -flags. exact(ih _ edge
         Γ0 _ scoped flags eq_refl missing_extended valid_field (projT1 field_positive) (projT2 field_positive)).
   } intros Γ t scoped flags erased missing valid_term positive fixfree.
   exact(interpret heads Γ t eq_refl scoped flags erased missing valid_term positive fixfree).
 - destruct reduce; [|exact I].
   assert(interpret:forall (incoming_heads:list nesting_head) incoming_head incoming_u Γ t,
     incoming_heads=heads -> incoming_head=head -> incoming_u=u -> #|Γ|=depth -> rec=nested_rec_flags Σ Γ -> trans t=raw ->
     All(fun h=>lookup_env Σ h.1.(inductive_mind)=None) incoming_heads ->
     nested_reduction_metadata Σ.1 t -> forall positive:nested_positive_container Σ kn md incoming_heads Γ incoming_head incoming_u t, nested_container_fixfree Σ kn md declarations bound positive ->
     graph worker(nt_constructor heads bound rec depth head u true raw) true).
   { fix complete 14. intros incoming_heads incoming_head incoming_u Γ t
       heads_equal head_equal instance_equal scoped flags erased missing valid_term positive fixfree. rw -erased.
   destruct positive as
    [heads0 Γ0 marker u0 args free
    |heads0 Γ0 marker u0 na sA sB A B positiveA positiveB
    |heads0 Γ0 marker u0 na sort b A B T positive
    |heads0 Γ0 marker u0 t0 reduct reduction positive].
   all: subst heads0 marker u0. all: cbn[nested_container_fixfree] in fixfree.
   + pose proof(nested_free_arguments kn Γ0 args free) as absent. rw scoped in absent.
     unfold graph,worker. cbn[nested_template_body]. unfold nested_template_constructor_body.
     cbn[trans]. destruct args; cbn[map Ast.mkApps AstUtils.decompose_app] in absent |- *;
       rw !eqb_refl absent; constructor.
   + cbn[nested_reduction_metadata] in valid_term. apply andb_and in valid_term as [valid_A valid_B].
     assert(domain_edge:nested_inspection_descent declarations kn
       (nt_argument heads bound rec depth(trans A))(nt_constructor heads bound rec depth head u true raw)).
     { rw -erased. apply nid_constructor_domain. }
     assert(body_edge:nested_inspection_descent declarations kn
       (nt_constructor heads bound (nested_template_recursive declarations (trans A) :: rec) (S depth) head u true(trans B))
       (nt_constructor heads bound rec depth head u true raw)).
     { rw -erased. apply nid_constructor_body. }
     pose proof(ih _ domain_edge
       Γ0 A scoped flags eq_refl missing valid_A positiveA (proj1 fixfree)) as domain.
     pose proof(ih _ body_edge
       (vass na sA A::Γ0) B (f_equal S scoped) (eq_trans (f_equal (cons (nested_template_recursive declarations (trans A))) flags) (nested_rec_flags_translated_extend Σ declarations translated Γ0 na sA A)) eq_refl missing valid_B positiveB (proj2 fixfree)) as body.
     unfold graph,worker. cbn[nested_template_body nested_template_constructor_body trans].
     apply orec_returns_graph. eapply returns_call; [exact domain|].
     eapply returns_call; [exact body|constructor].
   + assert(valid_next:nested_reduction_metadata Σ.1 (subst0 [b] B)).
     { eapply nested_reduction_metadata_let; exact valid_term. }
     assert(edge:nested_inspection_descent declarations kn
       (nt_constructor heads bound rec depth head u true(trans(subst0 [b] B)))
       (nt_constructor heads bound rec depth head u true raw)).
     { rw -erased trans_subst. apply nid_constructor_let. }
     pose proof(ih _ edge
       Γ0 (subst0 [b] B) scoped flags eq_refl missing valid_next positive fixfree) as accepted.
     unfold graph,worker. cbn[nested_template_body nested_template_constructor_body trans].
     rw -(trans_subst B [b] 0). apply orec_returns_graph. eapply returns_call; [exact accepted|constructor].
   + destruct reduction as [t0|t0 next reduct step tail].
     * rw erased. exact(complete heads head u Γ0 t0 eq_refl eq_refl eq_refl scoped flags erased missing valid_term positive (proj2 fixfree)).
     * pose proof(nested_metadata_step_trans wfΣ translated _ _ _ step valid_term) as raw_step.
       pose proof(eq_trans(nested_inspection_reduct_ungated _ _ _ _ (proj1 (proj1 fixfree))) raw_step) as gated_step.
       pose proof(nested_reduction_metadata_step wfΣ _ _ _ step valid_term) as valid_next.
       assert(edge:nested_inspection_descent declarations kn
         (nt_constructor heads bound rec depth head u true(trans next))
         (nt_constructor heads bound rec depth head u true raw)).
       { rw -erased. now apply nid_constructor_reduction. }
       pose proof(ih _ edge
         Γ0 next scoped flags eq_refl missing valid_next (npc_reduction _ _ _ _ _ _ _ _ _ tail positive) (conj (proj2 (proj1 fixfree)) (proj2 fixfree))) as accepted.
       eapply nested_container_step_complete; eassumption.
   } intros Γ t scoped flags erased missing valid_term positive fixfree.
   exact(interpret heads head u Γ t eq_refl eq_refl eq_refl scoped flags erased missing valid_term positive fixfree).
Qed.

Theorem nested_normal_argument_complete heads bound Γ t
 (positive:nested_positive_argument Σ kn md heads Γ t)(free:nested_argument_fixfree Σ kn md declarations bound positive)
 (missing:All(fun h=>lookup_env Σ h.1.(inductive_mind)=None) heads)
 (accessible:Acc(nested_inspection_descent declarations kn)(nt_argument heads bound (nested_rec_flags Σ Γ) #|Γ|(trans t)))
 (valid_term:nested_reduction_metadata Σ.1 t) :
 template_nested_positivity declarations kn(abstract_ind_instance md)(map ind_realargs md.(ind_bodies))
  (nt_argument heads bound (nested_rec_flags Σ Γ) #|Γ|(trans t)) ↦ true.
Proof.
 apply template_nested_positivity_graph_value.
 exact(nested_normal_inspection_complete _ accessible Γ t eq_refl eq_refl eq_refl missing valid_term positive free).
Qed.

Theorem nested_normal_constructor_graph_complete i Γ t
 (positive:nested_positive_constructor Σ kn md i Γ t)(nofix:nested_outer_fixfree Σ kn md declarations positive) :
 Acc(nested_inspection_descent declarations kn)
  (nt_constructor [] None (nested_rec_flags Σ Γ) #|Γ| (mkInd kn i) (abstract_ind_instance md) false(trans t)) ->
 nested_reduction_metadata Σ.1 t ->
 graph worker(nt_constructor [] None (nested_rec_flags Σ Γ) #|Γ| (mkInd kn i) (abstract_ind_instance md) false(trans t)) true.
Proof.
 revert nofix.
 induction positive as [Γ args free|Γ na sA sB A B positiveA positiveB ih|Γ na sort b A B T positive ih];
 intros nofix accessible valid_term; cbn in nofix.
 - pose proof(nested_free_arguments kn Γ args free) as absent.
   unfold graph,worker. cbn[nested_template_body]. unfold nested_template_constructor_body.
   cbn[trans]. destruct args; cbn[map Ast.mkApps AstUtils.decompose_app] in absent |- *;
     rw !eqb_refl absent; constructor.
 - cbn[nested_reduction_metadata] in valid_term. apply andb_and in valid_term as [valid_A valid_B].
   assert(domain_edge:nested_inspection_descent declarations kn
     (nt_argument [] None (nested_rec_flags Σ Γ) #|Γ|(trans A))
     (nt_constructor [] None (nested_rec_flags Σ Γ) #|Γ| (mkInd kn i)(abstract_ind_instance md) false(trans(tProd na sA sB A B)))).
   { apply nid_constructor_domain. }
   assert(body_edge:nested_inspection_descent declarations kn
     (nt_constructor [] None (nested_template_recursive declarations (trans A) :: nested_rec_flags Σ Γ) (S #|Γ|)(mkInd kn i)(abstract_ind_instance md) false(trans B))
     (nt_constructor [] None (nested_rec_flags Σ Γ) #|Γ| (mkInd kn i)(abstract_ind_instance md) false(trans(tProd na sA sB A B)))).
   { apply nid_constructor_body. }
   pose proof(nested_normal_inspection_complete _ (Acc_inv accessible domain_edge)
     Γ A eq_refl eq_refl eq_refl All_nil valid_A positiveA (proj1 nofix)) as domain.
   rw (nested_rec_flags_translated_extend Σ declarations translated Γ na sA A) in body_edge.
   pose proof(ih (proj2 nofix) (Acc_inv accessible body_edge)
     valid_B) as body.
   rw -(nested_rec_flags_translated_extend Σ declarations translated Γ na sA A) in body.
   unfold graph,worker. cbn[nested_template_body nested_template_constructor_body trans].
   apply orec_returns_graph. eapply returns_call; [exact domain|].
   eapply returns_call; [exact body|constructor].
 - assert(valid_next:nested_reduction_metadata Σ.1(subst0 [b] B)).
   { eapply nested_reduction_metadata_let; exact valid_term. }
   assert(edge:nested_inspection_descent declarations kn
     (nt_constructor [] None (nested_rec_flags Σ Γ) #|Γ| (mkInd kn i)(abstract_ind_instance md) false(trans(subst0 [b] B)))
     (nt_constructor [] None (nested_rec_flags Σ Γ) #|Γ| (mkInd kn i)(abstract_ind_instance md) false(trans(tLetIn na sort b A B T)))).
   { rw trans_subst. apply nid_constructor_let. }
   pose proof(ih nofix (Acc_inv accessible edge) valid_next) as accepted.
   unfold graph,worker. cbn[nested_template_body nested_template_constructor_body trans].
   rw -(trans_subst B [b] 0). apply orec_returns_graph. eapply returns_call; [exact accepted|constructor].
Qed.

Theorem template_nested_normal_constructor_complete i t
 (positive:nested_positive_constructor Σ kn md i [] t)(free:nested_outer_fixfree Σ kn md declarations positive)
 (accessible:Acc(nested_inspection_descent declarations kn)
  (nt_constructor [] None [] 0 (mkInd kn i)(abstract_ind_instance md) false(trans t)))
 (valid_term:nested_reduction_metadata Σ.1 t) :
 template_nested_positive_constructor declarations kn(abstract_ind_instance md)(map ind_realargs md.(ind_bodies))
  i(trans t) ↦ true.
Proof.
 apply template_nested_positivity_graph_value.
 exact(nested_normal_constructor_graph_complete i [] t positive free accessible valid_term).
Qed.

Context(wfAr:wf(arities_env Σ kn md))(fresh:lookup_env Σ kn=None).

Theorem template_nested_normal_constructors_complete rawmd i rawconstructors constructors
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (inputs:All2(nested_constructor_input (Σ:=Σ) kn md i) rawconstructors constructors)
 (positive:All(fun cd=>nested_fixfree_constructor Σ kn md declarations i [] cd.(cstr_type)) constructors)
 (accessible:All(fun cd=>Acc(nested_inspection_descent declarations kn)
  (nt_constructor [] None [] 0(mkInd kn i)(nested_template_instance rawmd) false
   (name_inductive_block kn #|rawmd.(Ast.Env.ind_bodies)| 0
     (nested_template_instance rawmd) cd.(Ast.Env.cstr_type)))) rawconstructors)
  :
 nested_template_check_constructors declarations kn rawmd(map ind_realargs md.(ind_bodies))
  i rawconstructors ↦ true.
Proof.
 induction inputs as [|raw cd raws cds [[typed encoded] shape] inputs ih].
 - apply hasdef_ret.
 - destruct(nested_all_uncons positive) as [first rest].
   destruct(nested_all_uncons accessible) as [head_access tail_access].
   cbn[nested_template_check_constructors].
   eapply hasdef_bind with (w:=true); [|exact(ih rest tail_access)].
   cbn. rw instance bodycount -encoded in head_access |- *.
   destruct(translated_constructor_naming kn #|md.(ind_bodies)| #|md.(ind_params)|
    (abstract_ind_instance md) cd) as [args [indices erased]].
   rw erased in head_access |- *.
   apply(template_nested_normal_constructor_complete i _ (projT1 first) (projT2 first) head_access).
   destruct typed as [source_sort source_typed].
   exact(nested_typed_arities_reduction_metadata kn md _ _ _ wfAr fresh source_typed).
Qed.

Theorem template_nested_normal_bodies_complete rawmd start rawbodies bodies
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
 nested_template_check_bodies declarations kn rawmd(map ind_realargs md.(ind_bodies)) start rawbodies ↦ true.
Proof.
 induction inputs as [|start raw body raws bodies head inputs ih].
 - apply hasdef_ret.
 - dependent destruction positive. dependent destruction accessible.
   eapply hasdef_bind with (w:=true).
   + eapply template_nested_normal_constructors_complete; eassumption.
   + eapply ih; eassumption.
Qed.

Theorem template_nested_normal_block_complete rawmd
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
 template_nested_positive_block declarations kn rawmd ↦ true.
Proof.
 unfold template_nested_positive_block. rw arities.
 eapply template_nested_normal_bodies_complete; eassumption.
Qed.

Theorem check_template_nested_normal_block_correct rawmd certificate
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (arities:map(fun body=>(rawmd.(Ast.Env.ind_npars)+template_assumptions body.(Ast.Env.ind_indices))%nat)
   rawmd.(Ast.Env.ind_bodies)=map ind_realargs md.(ind_bodies))
 (inputs:All2i(fun i raw body=>All2(nested_constructor_input (Σ:=Σ) kn md i)
   raw.(Ast.Env.ind_ctors) body.(ind_ctors)) 0 rawmd.(Ast.Env.ind_bodies) md.(ind_bodies))
  :
 (check_template_nested_positive_block declarations kn rawmd certificate=true ->
  ∥ Alli(fun i body=>All(fun cd=>nested_positive_constructor Σ kn md i [] cd.(cstr_type))
    body.(ind_ctors)) 0 md.(ind_bodies) ∥) /\
 (∥ Alli(fun i body=>All(fun cd=>nested_fixfree_constructor Σ kn md declarations i [] cd.(cstr_type))
    body.(ind_ctors)) 0 md.(ind_bodies) ∥ ->
  check_template_nested_positive_block declarations kn rawmd certificate=true).
Proof.
 split.
 - exact(check_template_nested_positive_block_sound wfΣ hInj hHeads kn md wfAr fresh declarations translated
    rawmd certificate instance bodycount arities inputs).
 - intros [positive]. destruct certificate as [[sources] [accessible]].
   apply(proj1(hasdef_equiv _ _ (nested_block_domain declarations kn rawmd
      (certify_nested_block declarations kn rawmd (sq sources)(sq accessible))))).
   exact(template_nested_normal_block_complete rawmd instance bodycount arities inputs positive accessible).
Qed.
End Completeness.
