(* Distributed under the terms of the MIT license. *)
(** Declarative nested openings execute with exhaustive abstraction search.
    Original sources need accessibility, not syntactic normality. Termination
    of preceding alternatives follows from the same inspection descent. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICNestedPositivity.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations TemplateConversionEnvironmentModel TemplateDirectPositivity
 TemplateNestedPositivity TemplateNestedPositivityReduction TemplateNestedPositivityRawSoundness
 TemplateNestedPositivityAbstraction TemplateNestedPositivityAbstractionTotal TemplateNestedPositivityFresh
 TemplateNestedPositivityTotal TemplateNestedPositivityCandidateSearch TemplateNestedPositivityAbstractionCandidates
 TemplateNestedPositivityExhaustive TemplateNestedPositivityExhaustiveTotal PartialFixpoint PartialFixpointGraph.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityOpeningSimulation TemplateNestedPositivityOpeningReflection.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityCaptureBridge.
Import TemplateConversionTranslation TemplateConversionEnvironment TemplateConversionBlock.
Local Open Scope type_scope.
Section Opening.
Context(declarations:Ast.Env.global_declarations)(kn:kername)(instance:Instance.t)(arities:list nat).
Let worker:=nested_exhaustive_body declarations kn instance arities.
Context(sources_accessible:nested_sources_accessible declarations kn).
Lemma nested_exhaustive_constructors_complete heads bound rec depth ind marker u md nrec actual sources
 (normal:All(Acc(nested_abstraction_descent declarations))sources)
 (fields:All(fun source=>∑ abstracted,
   nested_raw_abstraction declarations ind marker(nested_template_instance md)nrec
     (firstn nrec(map Ast.tRel(List.rev(seq 0 md.(Ast.Env.ind_npars)))))source abstracted *
   graph worker(nt_constructor((marker,u)::heads) bound rec depth marker u true
     (Ast.subst0(List.rev actual)(subst_instance u abstracted)))true)sources)
 (terminates:forall source,In source sources -> forall abstracted,
   nested_raw_abstraction declarations ind marker(nested_template_instance md)nrec
     (firstn nrec(map Ast.tRel(List.rev(seq 0 md.(Ast.Env.ind_npars)))))source abstracted ->
   exists accepted,graph worker(nt_constructor((marker,u)::heads) bound rec depth marker u true
     (Ast.subst0(List.rev actual)(subst_instance u abstracted)))accepted):
 orec_returns worker(nested_exhaustive_constructors declarations kn instance arities heads bound rec depth ind marker u md nrec actual sources)true.
Proof.
 revert normal terminates. induction fields as [|source sources [output [abstracted positive]] fields ih];intros normal terminates.
 - constructor.
 - inversion normal as[|? ? accessible normals];subst.
   destruct(nested_candidate_preferred_correct worker declarations kn instance arities ind marker
     (nested_template_instance md)nrec(firstn nrec(map Ast.tRel(List.rev(seq 0 md.(Ast.Env.ind_npars)))))source
     (fun abstracted=>nested_template_call(nt_constructor((marker,u)::heads) bound rec depth marker u true
       (Ast.subst0(List.rev actual)(subst_instance u abstracted)))o_ret)accessible)
     as [accepted [checked specification]].
   + intros candidate candidate_ok. destruct(terminates source(or_introl eq_refl)candidate candidate_ok)as[result inspected].
     exists result. eapply returns_call;[exact inspected|constructor].
   + assert(same:accepted=true).
     { apply(proj2 specification),sq. exists output. split;[exact abstracted|].
       eapply returns_call;[exact positive|constructor]. }
     subst accepted. cbn[nested_exhaustive_constructors].
     eapply orec_returns_bind;[exact checked|]. apply ih;[exact normals|].
     intros child member candidate candidate_ok. apply(terminates child(or_intror member)candidate candidate_ok).
Qed.
Lemma nested_exhaustive_prefixes_complete heads bound rec depth ind marker u md actual sources candidates
 (terminates:forall nrec,In nrec candidates -> exists accepted,orec_returns worker
   (nested_exhaustive_constructors declarations kn instance arities heads bound rec depth ind marker u md nrec actual sources)accepted)
 (success:exists nrec,In nrec candidates /\ orec_returns worker
   (nested_exhaustive_constructors declarations kn instance arities heads bound rec depth ind marker u md nrec actual sources)true):
 orec_returns worker(nested_exhaustive_prefixes declarations kn instance arities heads bound rec depth ind marker u md actual sources candidates)true.
Proof.
 induction candidates as[|n candidates ih].
 - destruct success as[chosen[member _]]. contradiction.
 - destruct success as[chosen[[same|member]checked]].
   + subst chosen. cbn[nested_exhaustive_prefixes]. eapply orec_returns_bind;[exact checked|constructor].
   + destruct(terminates n(or_introl eq_refl))as[accepted tested].
     cbn[nested_exhaustive_prefixes]. eapply orec_returns_bind;[exact tested|].
     destruct accepted;[constructor|]. apply ih.
     * intros k present. apply terminates. now right.
     * exists chosen. now split.
Qed.
Lemma nested_exhaustive_open_complete heads bound rec depth t ind u args md body
 (present:nested_template_absent kn depth t=false)
 (shape:AstUtils.decompose_app t=(Ast.tInd ind u,args))
 (inactive:existsb(fun h=>eqb h (ind,u)) heads=false)
 (declared:template_inductive declarations ind=Some(md,body))
 (valid:nested_raw_open_valid kn depth ind u args md body)
 (accessible:Acc(nested_inspection_descent declarations kn)(nt_argument heads bound rec depth t))
 (positive:forall marker,
   nested_template_freshb declarations kn marker heads args
     (map(nested_template_source ind md) body.(Ast.Env.ind_ctors)) ->
   ∥ ∑ nrec,
   In nrec (seq(nested_template_prefix kn(firstn md.(Ast.Env.ind_npars) args))
     (S (nested_template_uniform_bound md)-nested_template_prefix kn(firstn md.(Ast.Env.ind_npars) args))) *
   orec_returns worker(nested_exhaustive_constructors declarations kn instance arities heads (Some (nested_boundary declarations ind u args)) rec depth ind (mkInd marker 0) u md nrec
     (firstn md.(Ast.Env.ind_npars) args)(map(nested_template_source ind md) body.(Ast.Env.ind_ctors))) true ∥)
 (admits:nested_bound_admits bound (nested_boundary declarations ind u args)=true)
  (captures:nested_template_capture_free rec 0 (Ast.mkApps (Ast.tInd ind u) args)=true) :
 orec_returns worker(nested_exhaustive_open declarations kn instance arities heads bound rec depth ind u args) true.
Proof.
 unfold nested_exhaustive_open, nested_exhaustive_open_with. rw declared.
 change(orec_returns worker (if nested_raw_open_valid kn depth ind u args md body then if nested_bound_admits bound (nested_boundary declarations ind u args) then if nested_template_capture_free rec 0 (Ast.mkApps (Ast.tInd ind u) args) then 
   nested_template_call (nt_fresh (kn.1,(kn.2++"_nested")%bs) heads args
     (map(nested_template_source ind md) body.(Ast.Env.ind_ctors)))
    (fun marker=>nested_exhaustive_prefixes declarations kn instance arities heads (Some (nested_boundary declarations ind u args)) rec depth ind (mkInd marker 0) u md
     (firstn md.(Ast.Env.ind_npars) args)(map(nested_template_source ind md) body.(Ast.Env.ind_ctors))
     (seq(nested_template_prefix kn(firstn md.(Ast.Env.ind_npars) args))
      (S (nested_template_uniform_bound md)-nested_template_prefix kn(firstn md.(Ast.Env.ind_npars) args))))
   else o_ret false else o_ret false else o_ret false) true).
 rw valid admits captures.
 destruct(nested_template_fresh_total declarations kn instance arities heads args
   (map(nested_template_source ind md) body.(Ast.Env.ind_ctors))(kn.1,(kn.2++"_nested")%bs))
   as [marker fresh].
 pose proof(nested_template_fresh_sound declarations kn instance arities _ _ _ _ _ fresh) as fresh_ok.
 eapply returns_call; [now apply nested_exhaustive_fresh_graph|].
 apply nested_exhaustive_prefixes_complete.
 - intros nrec candidate. apply nested_exhaustive_constructors_total.
   + exact(sources_accessible depth ind u args md body declared valid).
   + intros source member abstracted abstraction.
     eapply nested_exhaustive_inspection_total; [exact sources_accessible| |exact I].
     eapply Acc_inv; [exact accessible|]. eapply nid_nested; eassumption.
 - destruct(positive marker fresh_ok) as [[nrec [candidate executed]]].
   exists nrec. split; assumption.
Qed.

Lemma nested_exhaustive_argument_open_complete heads bound rec depth ind u args
 (present:nested_template_absent kn depth(Ast.mkApps(Ast.tInd ind u) args)=false)
 (inactive:existsb(fun h=>eqb h(ind,u)) heads=false)
 (foreign:ind.(inductive_mind)<>kn)
 (opened:orec_returns worker(nested_exhaustive_open declarations kn instance arities heads bound rec depth ind u args) true) :
 graph worker(nt_argument heads bound rec depth(Ast.mkApps(Ast.tInd ind u) args)) true.
Proof.
 unfold graph. apply orec_returns_graph.
 change(orec_returns worker (nested_exhaustive_argument_body declarations (nested_declared_set declarations) kn instance arities heads bound rec depth
   (Ast.mkApps(Ast.tInd ind u) args)) true).
 unfold nested_exhaustive_argument_body, nested_exhaustive_argument_body_with. rw present.
 destruct args as [|arg args]; cbn[Ast.mkApps AstUtils.decompose_app]; rw inactive;
 destruct(eqb_spec ind.(inductive_mind) kn); [contradiction|exact opened|contradiction|exact opened].
Qed.
End Opening.

Section Execution.
Context {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)
 (hInj:forall universes, ∥ Property1(Σ.1,universes) ∥)
 (hHeads:forall universes, ∥ DeclarativeNeutralInjectivity(Σ.1,universes) ∥)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations)
 (kn:kername)(md:mutual_inductive_body).
Let worker:=nested_exhaustive_body declarations kn (abstract_ind_instance md)(map ind_realargs md.(ind_bodies)).

Lemma nested_declarative_exhaustive_open_complete heads bound Γ name u args container body nrec
 (declared:declared_inductive Σ (mkInd name 0) container body)
 (single:container.(ind_bodies)=[body])
 (indices:nested_indices_nonrecursive kn u container.(ind_params)(firstn container.(ind_npars) args) body)
 (foreign:name<>kn)
 (parameters:container.(ind_npars)=context_assumptions container.(ind_params))
 (bounded:nrec<=container.(ind_npars))
 (recorded:nrec<=container.(ind_npars_rec))
 (arity:#|args|=ind_realargs body)
 (absent:All(fun occurrence_term => Box(no_block_occ kn Γ occurrence_term))(skipn nrec args))
 (closed:closedn #|Γ| (tInd (mkInd name 0) u args))
 (present:nested_template_absent kn #|Γ| (trans(tInd (mkInd name 0) u args))=false)
 (inactive:existsb(fun h=>eqb h (mkInd name 0,u)) heads=false)
 (accessible:Acc(nested_inspection_descent declarations kn)
   (nt_argument heads bound (nested_rec_flags Σ Γ) #|Γ|(trans(tInd (mkInd name 0) u args))))
 (source_accessible:nested_sources_accessible declarations kn)
 (positive:forall marker,
   lookup_env Σ marker.(inductive_mind)=None -> marker.(inductive_mind)<>kn -> marker.(inductive_ind)=0 ->
   All(fun head=>Box(marker.(inductive_mind)<>head.1.(inductive_mind))) heads ->
   All(fun t=>Box(no_ind_occ marker.(inductive_mind) t)) args ->
   All(fun cd=>Box(no_ind_occ marker.(inductive_mind)(nested_constructor_source name container body cd))) body.(ind_ctors) ->
   All(fun cd=>∑ abstracted,
    abstract_nested_constructor Σ (mkInd name 0) marker (abstract_ind_instance container) nrec
     (firstn nrec(to_extended_list(smash_context [] container.(ind_params))))
     (smash_context [] container.(ind_params)) (nested_constructor_source name container body cd) abstracted *
    nested_positive_container Σ kn md ((marker,u)::heads) Γ marker u
     (nested_constructor_instance u(firstn container.(ind_npars) args) abstracted)) body.(ind_ctors))
 (complete:forall selected,
   nested_template_freshb declarations kn selected heads(map trans args)
    (map(fun cd=>trans(nested_constructor_source name container body cd)) body.(ind_ctors)) ->
   forall cd, In cd body.(ind_ctors) -> forall abstracted,
    abstract_nested_constructor Σ (mkInd name 0) (mkInd selected 0) (abstract_ind_instance container) nrec
     (firstn nrec(to_extended_list(smash_context [] container.(ind_params))))
     (smash_context [] container.(ind_params)) (nested_constructor_source name container body cd) abstracted ->
    nested_positive_container Σ kn md ((mkInd selected 0,u)::heads) Γ (mkInd selected 0) u
     (nested_constructor_instance u(firstn container.(ind_npars) args) abstracted) ->
    graph worker(nt_constructor ((mkInd selected 0,u)::heads) (Some (nested_boundary declarations (mkInd name 0) u (map trans args))) (nested_rec_flags Σ Γ) #|Γ| (mkInd selected 0) u true
     (trans(nested_constructor_instance u(firstn container.(ind_npars) args) abstracted))) true)
 (admits:nested_bound_admits bound (nested_boundary declarations (mkInd name 0) u (map trans args))=true)
 (captures:nested_capture_free Σ Γ (tInd (mkInd name 0) u args)) :
 graph worker(nt_argument heads bound (nested_rec_flags Σ Γ) #|Γ|(trans(tInd(mkInd name 0) u args))) true.
Proof.
 eapply nested_exhaustive_argument_open_complete; [exact present|exact inactive|exact foreign|].
 destruct(nested_opening_metadata_trans wfΣ translated kn Γ (mkInd name 0) u args container body nrec
   declared single indices eq_refl foreign parameters bounded recorded arity absent closed)
   as [rawmd [rawbody [[[[[block metadata] lookup] valid] candidate] sources]]].
 assert(metadata_one:trans_one_ind_body name 1 #|container.(ind_params)|
   (abstract_ind_instance container) body=Some rawbody) by now rw single in metadata.
 eapply(nested_exhaustive_open_complete declarations kn (abstract_ind_instance md)(map ind_realargs md.(ind_bodies))
   source_accessible heads bound (nested_rec_flags Σ Γ) #|Γ| (trans(tInd(mkInd name 0) u args)) (mkInd name 0) u(map trans args) rawmd rawbody).
 all: try solve [exact (eq_trans (nested_template_capture_free_spec (nested_rec_flags Σ Γ) 0 (tInd (mkInd name 0) u args)) captures)].
 - exact present.
 - apply AstUtils.decompose_app_mkApps. reflexivity.
 - exact inactive.
 - exact lookup.
 - exact valid.
 - exact accessible.
 - intros selected fresh.
   pose proof fresh as selected_fresh. rw sources in selected_fresh.
   destruct(nested_selected_fresh_readback translated kn selected heads args _ fresh)
     as [[[missing different] distinct] actuals].
   pose proof(nested_selected_constructor_sources_fresh kn selected heads args name container body rawmd rawbody
     sources fresh) as original_sources.
   pose proof(positive (mkInd selected 0) missing different eq_refl (All_impl distinct (fun _ h=>box h))
     (All_impl actuals (fun _ h=>box h)) (All_impl original_sources (fun _ h=>box h))) as fields.
   apply sq. exists nrec. split; [exact candidate|].
   destruct(nested_opening_payload_trans wfΣ hInj hHeads translated name u args container body rawmd rawbody
       (mkInd selected 0) nrec
       (fun abstracted=>nested_positive_container Σ kn md ((mkInd selected 0,u)::heads) Γ (mkInd selected 0) u
          (nested_constructor_instance u(firstn container.(ind_npars) args) abstracted))
       (fun output=>graph worker(nt_constructor ((mkInd selected 0,u)::heads) (Some (nested_boundary declarations (mkInd name 0) u (map trans args))) (nested_rec_flags Σ Γ) #|Γ| (mkInd selected 0) u true output) true)
       declared parameters block metadata_one fields) as [executions].
   + intros cd member output abstraction accepted.
       exact(sq(complete selected selected_fresh cd member output abstraction accepted)).
   + eapply nested_exhaustive_constructors_complete.
     * exact(source_accessible #|Γ| (mkInd name 0) u(map trans args)rawmd rawbody lookup valid).
     * exact executions.
     * intros source member abstracted abstracted_ok.
       eapply nested_exhaustive_inspection_total;[exact source_accessible| |exact I].
       eapply Acc_inv;[exact accessible|].
       eapply nid_nested;try eassumption.
       apply AstUtils.decompose_app_mkApps. reflexivity.
       exact (eq_trans (nested_template_capture_free_spec (nested_rec_flags Σ Γ) 0 (tInd (mkInd name 0) u args)) captures).
 - exact admits.
Qed.
End Execution.
