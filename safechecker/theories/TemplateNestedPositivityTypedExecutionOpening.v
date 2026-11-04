From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
(* Distributed under the terms of the MIT license. *)
(** Positive declarative openings imply acceptance whenever their calls return.
    All admissible source abstractions are covered, including earlier failed
    prefixes and the marker chosen by the worker. No accessibility premise is
    needed to establish this postcondition of a completed execution. *)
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
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityExecutionPost TemplateNestedPositivityAbstraction.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityTypedExhaustive
 TemplateNestedPositivityTypedRawSoundness TemplateNestedPositivityTypedExecutionPost
 TemplateNestedPositivityTypedOpeningSimulation TemplateDirectKernelCore.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityCaptureBridge.
Import TemplateConversionTranslation TemplateConversionEnvironment TemplateConversionBlock.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Section RawStep.
Context (constraints:nested_positivity_environment)(declarations:Ast.Env.global_declarations) (kn:kername) (instance:Instance.t) (arities:list nat).
Context(post:forall q,nested_template_response q->Prop).
Let search:=nested_typed_constructor_search declarations constraints.
Let worker := nested_typed_exhaustive_body declarations constraints kn instance arities.
Lemma nested_typed_exhaustive_argument_step_post heads bound rec depth t next
 (reduced:nested_inspection_reduct declarations kn heads t=Some next)
 (accepted:nested_orec_post post (nested_template_call (nt_argument heads bound rec depth next) o_ret)(fun result=>result=true)) :
 nested_orec_post post (worker (nt_argument heads bound rec depth t))(fun result=>result=true).
Proof.
 pose proof(nested_template_reduct_selected _ _ _ (nested_inspection_reduct_selected _ _ _ _ _ reduced)) as selected.
 change(nested_orec_post post (nested_exhaustive_argument_body_with declarations (nested_declared_set declarations) kn instance arities search heads bound rec depth t)(fun result=>result=true)).
 unfold nested_exhaustive_argument_body_with.
 destruct(nested_template_absent kn depth t); [constructor|].
 assert(fallback:nested_orec_post post
   (let '(head,args):=AstUtils.decompose_app t in
    match head with
    | Ast.tInd ind u=>
      if existsb(fun h=>eqb h (ind,u)) heads then o_ret(forallb(nested_template_absent kn depth) args)
      else if eqb ind.(inductive_mind) kn then
        o_ret(direct_positive_occurrence kn instance arities t && forallb(nested_template_absent kn depth) args)
      else nested_exhaustive_open_with declarations kn search heads bound rec depth ind u args
    | _=>match nested_inspection_reduct declarations kn heads t with
      | Some next=>nested_template_call(nt_argument heads bound rec depth next) o_ret
      | None=>o_ret false end end)(fun result=>result=true)).
 { destruct(AstUtils.decompose_app t) as [head args] eqn:shape.
   destruct head; try (rw reduced; exact accepted).
   rw (nested_inductive_reduct_none _ _ _ _ _ shape) in selected. discriminate. }
 destruct t; try exact fallback.
 - cbn[direct_positivity_reduct] in selected. discriminate.
Qed.
Lemma nested_typed_exhaustive_argument_occurrence_post heads bound rec depth ind u args
 (current:ind.(inductive_mind)=kn)
 (occurs:direct_positive_occurrence kn instance arities (Ast.mkApps(Ast.tInd ind u) args)=true)
 (absent:forallb(nested_template_absent kn depth) args=true) :
 nested_orec_post post (worker (nt_argument heads bound rec depth (Ast.mkApps(Ast.tInd ind u) args)))(fun result=>result=true).
Proof.
 change(nested_orec_post post (nested_exhaustive_argument_body_with declarations (nested_declared_set declarations) kn instance arities search heads bound rec depth
   (Ast.mkApps(Ast.tInd ind u) args))(fun result=>result=true)).
 unfold nested_exhaustive_argument_body_with.
 destruct(nested_template_absent kn depth (Ast.mkApps(Ast.tInd ind u) args)); [constructor|].
 destruct args as [|a args]; cbn[Ast.mkApps AstUtils.decompose_app] in occurs |- *.
 all: destruct(existsb(fun h=>eqb h (ind,u)) heads); [rw absent; constructor|].
 all: rw current eqb_refl occurs absent; constructor.
Qed.
End RawStep.
Section Raw.
Context (constraints:nested_positivity_environment)(declarations:Ast.Env.global_declarations)(kn:kername)(instance:Instance.t)(arities:list nat).
Context(post:forall q,nested_template_response q->Prop).
Let worker:=nested_typed_exhaustive_body declarations constraints kn instance arities.
Lemma nested_typed_exhaustive_container_step_post heads bound rec depth head u t next
 (reduced:nested_inspection_reduct declarations kn heads t=Some next)
 (accepted:nested_orec_post post (nested_template_call (nt_constructor heads bound rec depth head u true next) o_ret)(fun result=>result=true)) :
 nested_orec_post post (worker (nt_constructor heads bound rec depth head u true t))(fun result=>result=true).
Proof.
 pose proof(nested_template_reduct_selected _ _ _ (nested_inspection_reduct_selected _ _ _ _ _ reduced)) as selected.
 change(nested_orec_post post(nested_template_constructor_body declarations (nested_declared_set declarations) kn heads bound rec depth head u true t)(fun result=>result=true)).
 unfold nested_template_constructor_body.
 assert(fallback:nested_orec_post post
  (let '(h,args):=AstUtils.decompose_app t in
   if match h with Ast.tInd i v=>eqb i head && eqb v u && forallb(nested_template_absent kn depth) args
      | _=>false end then o_ret true else
   match nested_inspection_reduct declarations kn heads t with
   | Some next=>nested_template_call(nt_constructor heads bound rec depth head u true next) o_ret
   | None=>o_ret false end)(fun result=>result=true)).
 { destruct(AstUtils.decompose_app t) as [h args] eqn:shape.
   destruct h; try(rw reduced;exact accepted).
   rw(nested_inductive_reduct_none _ _ _ _ _ shape) in selected. discriminate. }
 destruct t; try exact fallback.
 cbn[direct_positivity_reduct] in selected. discriminate.
Qed.
End Raw.
Section OpeningPost.
Context(constraints:nested_positivity_environment)(declarations:Ast.Env.global_declarations)(kn:kername)(instance:Instance.t)(arities:list nat)
 (post:forall q,nested_template_response q->Prop).
Let search:=nested_typed_constructor_search declarations constraints.
Lemma nested_typed_exhaustive_constructors_post heads bound rec depth ind marker u md nrec actual sources
 (fields:All(fun source=>∑ abstracted,
 nested_typed_constructor_abstraction declarations constraints ind marker md nrec source abstracted *
 nested_orec_post post(nested_template_call(nt_constructor((marker,u)::heads) bound rec depth marker u true
   (Ast.subst0(List.rev actual)(subst_instance u abstracted)))o_ret)(fun accepted=>accepted=true))sources):
 nested_orec_post post(nested_exhaustive_constructors_with search
   heads bound rec depth ind marker u md nrec actual sources)(fun accepted=>accepted=true).
Proof.
 induction fields as[|source sources [abstracted[abstraction checked]]fields ih];[reflexivity|].
 cbn[nested_exhaustive_constructors_with]. eapply nested_orec_post_bind.
 - eapply nested_typed_candidate_preferred_post;[exact abstraction|exact checked].
 - intros accepted ->. exact ih.
Qed.
Lemma nested_typed_exhaustive_prefixes_post heads bound rec depth ind marker u md actual sources candidates nrec
 (member:In nrec candidates)
 (accepted:nested_orec_post post(nested_exhaustive_constructors_with search
   heads bound rec depth ind marker u md nrec actual sources)(fun result=>result=true)):
 nested_orec_post post(nested_exhaustive_prefixes_with search
   heads bound rec depth ind marker u md actual sources candidates)(fun result=>result=true).
Proof.
 induction candidates as[|prefix candidates ih];[contradiction|].
 cbn[nested_exhaustive_prefixes_with]. destruct member as[<-|member].
 - eapply nested_orec_post_bind;[exact accepted|]. intros result ->. reflexivity.
 - eapply nested_orec_post_bind;[apply nested_orec_post_true|].
   intros[|]unused;[reflexivity|]. now apply ih.
Qed.
Lemma nested_typed_exhaustive_open_post heads bound rec depth ind u args md body
 (lookup:template_inductive declarations ind=Some(md,body))
 (valid:nested_raw_open_valid kn depth ind u args md body)
 (admits:nested_bound_admits bound (nested_boundary declarations ind u args)=true)
  (captures:nested_template_capture_free rec 0 (Ast.mkApps (Ast.tInd ind u) args)=true)
 (freshness:forall selected,post(nt_fresh(kn.1,(kn.2 ++ "_nested")%bs)heads args
  (map(nested_template_source ind md)body.(Ast.Env.ind_ctors)))selected ->
  nested_template_freshb declarations kn selected heads args
   (map(nested_template_source ind md)body.(Ast.Env.ind_ctors))=true)
 (positive:forall selected,nested_template_freshb declarations kn selected heads args
   (map(nested_template_source ind md)body.(Ast.Env.ind_ctors))=true ->
   ∥∑ nrec,In nrec(seq(nested_template_prefix kn(firstn md.(Ast.Env.ind_npars)args))
     (S (nested_template_uniform_bound md)-nested_template_prefix kn(firstn md.(Ast.Env.ind_npars)args))) *
   nested_orec_post post(nested_exhaustive_constructors_with search heads (Some (nested_boundary declarations ind u args)) rec depth ind
     (mkInd selected 0)u md nrec(firstn md.(Ast.Env.ind_npars)args)
     (map(nested_template_source ind md)body.(Ast.Env.ind_ctors)))(fun result=>result=true)∥):
 nested_orec_post post(nested_exhaustive_open_with declarations kn search heads bound rec depth ind u args)
   (fun result=>result=true).
Proof.
 unfold nested_exhaustive_open_with. rw lookup.
 fold(nested_raw_open_valid kn depth ind u args md body).
 rw valid admits captures. cbn[nested_template_call nested_orec_post]. split;[exact I|].
 intros selected fresh. destruct(positive selected(freshness selected fresh))as[[nrec[member accepted]]].
 eapply nested_typed_exhaustive_prefixes_post;eassumption.
Qed.
Lemma nested_typed_exhaustive_argument_open_post heads bound rec depth ind u args
 (present:nested_template_absent kn depth(Ast.mkApps(Ast.tInd ind u)args)=false)
 (inactive:existsb(fun h=>eqb h(ind,u))heads=false)
 (foreign:ind.(inductive_mind)<>kn)
 (opened:nested_orec_post post(nested_exhaustive_open_with declarations kn search heads bound rec depth ind u args)
   (fun result=>result=true)):
 nested_orec_post post(nested_exhaustive_argument_body_with declarations (nested_declared_set declarations) kn instance arities search heads bound rec depth
   (Ast.mkApps(Ast.tInd ind u)args))(fun result=>result=true).
Proof.
 unfold nested_exhaustive_argument_body_with. rw present.
 destruct args as[|a args];cbn[Ast.mkApps AstUtils.decompose_app];rw inactive.
 all:destruct(eqb_spec ind.(inductive_mind)kn);[contradiction|exact opened].
Qed.
End OpeningPost.
Section Execution.
Context {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ){hretroW:RetroknowledgeWellformed Σ}
 (kernel:direct_kernel_assumptions)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations)
 (kn:kername)(md:mutual_inductive_body).
Context(post:forall q,nested_template_response q->Prop)
 (freshness:forall candidate heads args sources selected,post(nt_fresh candidate heads args sources)selected ->
   nested_template_freshb declarations kn selected heads args sources=true).
Let worker:=nested_typed_exhaustive_body declarations (nested_positivity_environment_of Σ.1) kn (abstract_ind_instance md)(map ind_realargs md.(ind_bodies)).

Lemma nested_typed_declarative_exhaustive_open_post
 (Pc:list nesting_head->context->inductive->Instance.t->term->Type) heads bound Γ name u args container body nrec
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
 (positive:forall marker,
   lookup_env Σ marker.(inductive_mind)=None -> marker.(inductive_mind)<>kn -> marker.(inductive_ind)=0 ->
   All(fun head=>Box(marker.(inductive_mind)<>head.1.(inductive_mind))) heads ->
   All(fun t=>Box(no_ind_occ marker.(inductive_mind) t)) args ->
   All(fun cd=>Box(no_ind_occ marker.(inductive_mind)(nested_constructor_source name container body cd))) body.(ind_ctors) ->
   All(fun cd=>∑ abstracted,
    comparison_abstract_nested_constructor (cumulSpec0 typing) (Σ.1,container.(ind_universes)) (mkInd name 0) marker (abstract_ind_instance container) nrec
     (firstn nrec(to_extended_list(smash_context [] container.(ind_params))))
     (smash_context [] container.(ind_params)) (nested_constructor_source name container body cd) abstracted *
    Pc ((marker,u)::heads) Γ marker u
     (nested_constructor_instance u(firstn container.(ind_npars) args) abstracted)) body.(ind_ctors))
 (admits:nested_bound_admits bound (nested_boundary declarations (mkInd name 0) u (map trans args))=true)
 (captures:nested_capture_free Σ Γ (tInd (mkInd name 0) u args))
 (complete:forall selected,
   nested_template_freshb declarations kn selected heads(map trans args)
    (map(fun cd=>trans(nested_constructor_source name container body cd)) body.(ind_ctors)) ->
   forall cd, In cd body.(ind_ctors) -> forall abstracted,
    comparison_abstract_nested_constructor (cumulSpec0 typing) (Σ.1,container.(ind_universes)) (mkInd name 0) (mkInd selected 0) (abstract_ind_instance container) nrec
     (firstn nrec(to_extended_list(smash_context [] container.(ind_params))))
     (smash_context [] container.(ind_params)) (nested_constructor_source name container body cd) abstracted ->
    Pc ((mkInd selected 0,u)::heads) Γ (mkInd selected 0) u
     (nested_constructor_instance u(firstn container.(ind_npars) args) abstracted) ->
    nested_orec_post post(nested_template_call(nt_constructor((mkInd selected 0,u)::heads) (Some (nested_boundary declarations (mkInd name 0) u (map trans args))) (nested_rec_flags Σ Γ)#|Γ|
      (mkInd selected 0)u true(trans(nested_constructor_instance u(firstn container.(ind_npars)args)abstracted)))o_ret)
     (fun result=>result=true)):
 nested_orec_post post(worker(nt_argument heads bound (nested_rec_flags Σ Γ) #|Γ|(trans(tInd(mkInd name 0)u args))))(fun result=>result=true).
Proof.
 eapply nested_typed_exhaustive_argument_open_post;[exact present|exact inactive|exact foreign|].
 destruct(nested_opening_metadata_trans wfΣ translated kn Γ(mkInd name 0)u args container body nrec
   declared single indices eq_refl foreign parameters bounded recorded arity absent closed)
   as[rawmd[rawbody[[[[[block metadata]lookup]valid]candidate]sources]]].
 assert(metadata_one:trans_one_ind_body name 1 #|container.(ind_params)|
   (abstract_ind_instance container)body=Some rawbody)by now rw single in metadata.
 eapply nested_typed_exhaustive_open_post;[exact lookup|exact valid|exact admits|exact (eq_trans (nested_template_capture_free_spec (nested_rec_flags Σ Γ) 0 (tInd (mkInd name 0) u args)) captures)|intros;now eapply freshness|].
 intros selected fresh. pose proof fresh as selected_fresh. rw sources in selected_fresh.
 destruct(nested_selected_fresh_readback translated kn selected heads args _ fresh)
   as[[[missing different]distinct]actuals].
 pose proof(nested_selected_constructor_sources_fresh kn selected heads args name container body rawmd rawbody
   sources fresh)as original_sources.
 pose proof(positive(mkInd selected 0)missing different eq_refl (All_impl distinct (fun _ h=>box h))
     (All_impl actuals (fun _ h=>box h)) (All_impl original_sources (fun _ h=>box h)))as fields.
 apply sq. exists nrec. split;[exact candidate|].
 destruct(nested_typed_opening_payload_trans wfΣ kernel translated name u args container body rawmd rawbody
   (mkInd selected 0)nrec
   (fun abstracted=>Pc((mkInd selected 0,u)::heads)Γ(mkInd selected 0)u
     (nested_constructor_instance u(firstn container.(ind_npars)args)abstracted))
   (fun output=>nested_orec_post post(nested_template_call(nt_constructor((mkInd selected 0,u)::heads) (Some (nested_boundary declarations (mkInd name 0) u (map trans args))) (nested_rec_flags Σ Γ)#|Γ|
      (mkInd selected 0)u true output)o_ret)(fun result=>result=true))
   declared parameters block metadata_one fields)as[executions].
 - intros cd member output abstraction accepted.
   exact(sq(complete selected selected_fresh cd member output abstraction accepted)).
 - now apply nested_typed_exhaustive_constructors_post.
Qed.
End Execution.
