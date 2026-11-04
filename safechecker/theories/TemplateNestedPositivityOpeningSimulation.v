(* Distributed under the terms of the MIT license. *)
(** Forward translation of declarative container openings, including parameter
    lets, instantiated index domains and definitions, source order, and the
    worker-selected fresh marker. The normal-source execution theorem retains
    inspection accessibility and recursive-field completeness as hypotheses. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICClosed PCUICGuardSpecification PCUICNestedPositivity.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations TemplateConversionEnvironmentModel
 TemplateNestedPositivity TemplateNestedPositivityAbstraction TemplateNestedPositivityAbstractionNormal TemplateNestedPositivityTotal TemplateNestedPositivityRawSoundness TemplateNestedPositivityProperties
 TemplateNestedPositivityOrdinaryCompleteness TemplateNestedPositivityInstantiation
 TemplateNestedPositivityOpeningReflection TemplateNestedPositivityAbstractionSimulation
 TemplateNestedPositivityDeclared TemplateNestedPositivityOpeningCompleteness PartialFixpointGraph PCUICNestedPositivitySourceTyping TemplateNestedPositivityAbstractionReflection.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityCaptureBridge.
Import TemplateConversionTranslation TemplateConversionEnvironment TemplateConversionBlock.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Lemma nested_prefix_app_absent kn xs ys
 (absent:forallb(template_no_ind_occ kn) ys) :
 nested_template_prefix kn(xs++ys)=nested_template_prefix kn xs.
Proof.
 assert(zero:nested_template_prefix kn ys=0).
 { pose proof(nested_template_prefix_minimal kn ys 0 absent). lia. }
 induction xs as [|x xs ih]; [exact zero|].
 change ((match nested_template_prefix kn(xs++ys) with 0=>if template_no_ind_occ kn x then 0 else 1 | S n=>S(S n) end) = (match nested_template_prefix kn xs with 0=>if template_no_ind_occ kn x then 0 else 1 | S n=>S(S n) end)). now rw ih.
Qed.

Lemma nested_prefix_suffix_complete kn depth args npars chosen
 (within:chosen<=npars)
 (closed:forallb(Ast.closedn depth) args)
 (absent:forallb(nested_template_absent kn depth)(skipn chosen args)) :
 forallb(nested_template_absent kn depth)
  (skipn(nested_template_prefix kn(firstn npars args)) args).
Proof.
 assert(tail:forallb(template_no_ind_occ kn)(skipn npars args)).
 { pose proof(nested_template_prefix_suffix_monotone kn depth args chosen npars within absent) as later.
   apply All_forallb. eapply All_impl; [exact(forallb_All _ _ later)|].
   intros arg free. unfold nested_template_absent in free. now apply andb_and in free as [_ free]. }
 assert(prefix:nested_template_prefix kn args=nested_template_prefix kn(firstn npars args)).
 { pose proof(nested_prefix_app_absent kn (firstn npars args) (skipn npars args) tail) as equal. now rw firstn_skipn in equal. }
 pose proof(nested_template_prefix_suffix kn args) as free. rw prefix in free.
 pose proof(forallb_skipn (Ast.closedn depth) (nested_template_prefix kn(firstn npars args)) args closed) as scoped.
 apply All_forallb. eapply All_impl; [exact(All_mix(forallb_All _ _ scoped)(forallb_All _ _ free))|].
 intros arg [scope absent_arg]. unfold nested_template_absent. now apply andb_and.
Qed.

Section Metadata.
Context {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations).

Lemma nested_opening_metadata_trans kn Γ ind u args container body nrec
 (declared:declared_inductive Σ ind container body)
 (single:container.(ind_bodies)=[body])
 (indices:nested_indices_nonrecursive kn u container.(ind_params)(firstn container.(ind_npars) args) body)
 (index:ind.(inductive_ind)=0)(foreign:ind.(inductive_mind)<>kn)
 (parameters:container.(ind_npars)=context_assumptions container.(ind_params))
 (bounded:nrec<=container.(ind_npars))
 (recorded:nrec<=container.(ind_npars_rec))
 (arity:#|args|=ind_realargs body)
 (absent:All(fun occurrence_term => Box(no_block_occ kn Γ occurrence_term))(skipn nrec args))
 (closed:closedn #|Γ| (tInd ind u args)) :
 ∑ rawmd rawbody,
 (trans_minductive_body ind.(inductive_mind) container=Some rawmd) *
 (trans_one_ind_body ind.(inductive_mind) #|container.(ind_bodies)| #|container.(ind_params)|
   (abstract_ind_instance container) body=Some rawbody) *
 (template_inductive declarations ind=Some(rawmd,rawbody)) *
 nested_raw_open_valid kn #|Γ| ind u (map trans args) rawmd rawbody *
 In nrec(seq(nested_template_prefix kn(firstn rawmd.(Ast.Env.ind_npars)(map trans args)))
   (S (nested_template_uniform_bound rawmd)-nested_template_prefix kn(firstn rawmd.(Ast.Env.ind_npars)(map trans args)))) *
 (map(nested_template_source ind rawmd) rawbody.(Ast.Env.ind_ctors)=
   map(fun cd=>trans(nested_constructor_source ind.(inductive_mind) container body cd)) body.(ind_ctors)).
Proof.
 destruct(template_declared_inductive wfΣ translated declared) as [rawmd [rawbody [[block metadata] lookup]]].
 destruct(nested_translated_block_data _ _ _ block) as [params [instance npars]].
 assert(raw_single:#|rawmd.(Ast.Env.ind_bodies)|=1).
 { rw (template_translated_block_length _ _ _ block) single. reflexivity. }
 assert(raw_closed:forallb(Ast.closedn #|Γ|)(map trans args)).
 { apply All_forallb, All_map. eapply All_impl; [exact(forallb_All _ _ closed)|].
   intros arg scoped. now apply nested_trans_closed. }
 assert(raw_absent:forallb(nested_template_absent kn #|Γ|)(skipn nrec(map trans args))).
 { rw skipn_map. now apply nested_free_arguments. }
 assert(raw_valid:nested_raw_open_valid kn #|Γ| ind u (map trans args) rawmd rawbody).
 { unfold nested_raw_open_valid. cbn zeta. rw npars params.
   rw (template_translated_indices _ _ _ _ _ _ metadata) !trans_context_assumptions.
   rw firstn_map -(nested_indices_nonrecursive_trans kn u container.(ind_params)(firstn container.(ind_npars) args) body).
   rw indices index length_map arity (nested_declared_inductive_arity (wfΣ:=wfΣ) _ _ _ _ declared) -parameters.
   assert(apart:negb(eqb ind.(inductive_mind) kn)=true) by now apply ReflectEq.neqb.
   rw apart Nat.eqb_refl Nat.add_comm Nat.eqb_refl.
   rw -firstn_map.
   rw (nested_prefix_suffix_complete kn #|Γ| (map trans args) container.(ind_npars) nrec bounded raw_closed raw_absent).
   pose proof(nested_trans_closed (tInd ind u args) #|Γ| closed) as root_closed. cbn[trans] in root_closed. rw root_closed.
   destruct rawmd.(Ast.Env.ind_bodies) as [|a [|b rest]]; cbn in raw_single |- *; try lia; now rw Nat.eqb_refl. }
 assert(candidate:In nrec(seq(nested_template_prefix kn(firstn rawmd.(Ast.Env.ind_npars)(map trans args)))
   (S (nested_template_uniform_bound rawmd)-nested_template_prefix kn(firstn rawmd.(Ast.Env.ind_npars)(map trans args))))).
 { assert(recorded_raw:rawmd.(Ast.Env.ind_npars_rec)=container.(ind_npars_rec)).
   { unfold trans_minductive_body in block.
     destruct(map_option_out _)eqn:bs;cbn in block;inversion block;reflexivity. }
   assert(larger:In nrec(seq(nested_template_prefix kn(firstn rawmd.(Ast.Env.ind_npars)(map trans args)))
     (S rawmd.(Ast.Env.ind_npars)-nested_template_prefix kn(firstn rawmd.(Ast.Env.ind_npars)(map trans args))))).
   { rw npars. apply nested_template_prefix_cover;[exact bounded|].
     apply All_forallb. eapply All_impl;[exact(forallb_All _ _ raw_absent)|].
     intros arg free. unfold nested_template_absent in free. now apply andb_and in free as[_ free]. }
   apply in_seq in larger. rw npars in larger. apply in_seq. unfold nested_template_uniform_bound. rw npars recorded_raw.
   destruct(Nat.le_ge_cases container.(ind_npars) container.(ind_npars_rec))as[le|le];
   [rw (Nat.min_l _ _ le)|rw (Nat.min_r _ _ le)];lia. }

 assert(sources:map(nested_template_source ind rawmd) rawbody.(Ast.Env.ind_ctors)=
   map(fun cd=>trans(nested_constructor_source ind.(inductive_mind) container body cd)) body.(ind_ctors)).
 { rw(template_translated_inductive_constructors _ _ _ _ _ _ metadata) map_map single.
   destruct ind as [name idx]. cbn in index. subst idx. apply map_ext. intro cd.
   exact(nested_constructor_source_trans _ _ body _ _ block). }
 exists rawmd,rawbody. repeat split; assumption.
Qed.
End Metadata.

Section Fields.
Context {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)
 (hInj:forall universes, ∥ Property1(Σ.1,universes) ∥)
 (hHeads:forall universes, ∥ DeclarativeNeutralInjectivity(Σ.1,universes) ∥)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations).

Lemma nested_original_abstraction_trans name container body rawmd rawbody marker nrec cd output
 (block:trans_minductive_body name container=Some rawmd)
 (parameters:container.(ind_npars)=context_assumptions container.(ind_params))
 (metadata:trans_one_ind_body name 1 #|container.(ind_params)| (abstract_ind_instance container) body=Some rawbody)
 (typed:∑ T, typing (Σ.1,container.(ind_universes)) (smash_context [] container.(ind_params))
   (nested_constructor_source name container body cd) T)
 (abstraction:abstract_nested_constructor Σ (mkInd name 0) marker (abstract_ind_instance container) nrec
   (firstn nrec(to_extended_list(smash_context [] container.(ind_params))))
   (smash_context [] container.(ind_params)) (nested_constructor_source name container body cd) output) :
 ∥ nested_raw_abstraction declarations (mkInd name 0) marker (nested_template_instance rawmd) nrec
  (firstn nrec(map Ast.tRel(List.rev(seq 0 rawmd.(Ast.Env.ind_npars)))))
  (nested_template_source (mkInd name 0) rawmd
    (trans_constructor_body name 1 #|container.(ind_params)| (abstract_ind_instance container) cd))
  (trans output) ∥.
Proof.
 destruct(hInj container.(ind_universes)) as [injectivity].
 destruct(hHeads container.(ind_universes)) as [heads].
 destruct(nested_translated_block_data _ _ _ block) as [params [instance npars]].
 destruct typed as [T typed].
 assert(at_source:abstract_nested_constructor (Σ.1,container.(ind_universes)) (mkInd name 0) marker
   (abstract_ind_instance container) nrec
   (firstn nrec(to_extended_list(smash_context [] container.(ind_params))))
   (smash_context [] container.(ind_params)) (nested_constructor_source name container body cd) output).
 { eapply abstract_nested_constructor_red_impl; [|exact abstraction].
   intros Δ a b reduces. destruct Σ as [global universes].
   exact(nested_positivity_reduction_universes global universes container.(ind_universes) Δ a b reduces). }
 pose proof(nested_template_environment_view_universes Σ container.(ind_universes) declarations
   (template_completed_environment_view wfΣ declarations translated)) as view.
 pose proof(nested_abstraction_trans (Σ:=(Σ.1,container.(ind_universes))) wfΣ injectivity heads view
   (mkInd name 0) marker (abstract_ind_instance container) nrec _ _ _ _ at_source _ typed) as raw.
 rw(nested_constructor_formal_parameters _ _ _ (eq_sym parameters)) map_map in raw.
 change(nested_raw_abstraction declarations (mkInd name 0) marker (abstract_ind_instance container) nrec
  (map Ast.tRel(firstn nrec(List.rev(seq 0 container.(ind_npars)))))
  (trans(nested_constructor_source name container body cd)) (trans output)) in raw.
 rw -firstn_map -instance -npars -(nested_constructor_source_trans name container body cd rawmd block) in raw.
 exact(sq raw).
Qed.

Lemma nested_opening_payload_trans name u args container body rawmd rawbody marker nrec
 (P:term->Type)(check:Ast.term->Type)
 (declared:declared_inductive Σ (mkInd name 0) container body)
 (parameters:container.(ind_npars)=context_assumptions container.(ind_params))
 (block:trans_minductive_body name container=Some rawmd)
 (metadata:trans_one_ind_body name 1 #|container.(ind_params)| (abstract_ind_instance container) body=Some rawbody)
 (fields:All(fun cd=>∑ abstracted,
   abstract_nested_constructor Σ (mkInd name 0) marker (abstract_ind_instance container) nrec
    (firstn nrec(to_extended_list(smash_context [] container.(ind_params))))
    (smash_context [] container.(ind_params)) (nested_constructor_source name container body cd) abstracted *
   P abstracted) body.(ind_ctors))
 (complete:forall cd, In cd body.(ind_ctors) -> forall abstracted,
   abstract_nested_constructor Σ (mkInd name 0) marker (abstract_ind_instance container) nrec
    (firstn nrec(to_extended_list(smash_context [] container.(ind_params))))
    (smash_context [] container.(ind_params)) (nested_constructor_source name container body cd) abstracted ->
   P abstracted ->
   ∥ check(trans(nested_constructor_instance u(firstn container.(ind_npars) args) abstracted)) ∥) :
 ∥ All(fun source=>∑ abstracted,
  nested_raw_abstraction declarations (mkInd name 0) marker (nested_template_instance rawmd) nrec
   (firstn nrec(map Ast.tRel(List.rev(seq 0 rawmd.(Ast.Env.ind_npars))))) source abstracted *
  check(Ast.subst0(List.rev(firstn rawmd.(Ast.Env.ind_npars)(map trans args)))(subst_instance u abstracted)))
  (map(nested_template_source (mkInd name 0) rawmd) rawbody.(Ast.Env.ind_ctors)) ∥.
Proof.
 destruct(nested_translated_block_data _ _ _ block) as [params [instance npars]].
 pose proof(nested_declared_body_sources_typed (wfΣ:=wfΣ) name container body declared) as typed_sources.
 assert(paired:∥ All(fun cd=>∑ abstracted,
  nested_raw_abstraction declarations (mkInd name 0) marker (nested_template_instance rawmd) nrec
   (firstn nrec(map Ast.tRel(List.rev(seq 0 rawmd.(Ast.Env.ind_npars)))))
   (nested_template_source (mkInd name 0) rawmd
    (trans_constructor_body name 1 #|container.(ind_params)| (abstract_ind_instance container) cd)) (trans abstracted) *
  check(Ast.subst0(List.rev(firstn rawmd.(Ast.Env.ind_npars)(map trans args)))(subst_instance u(trans abstracted)))) body.(ind_ctors) ∥).
 { revert typed_sources complete. induction fields as [|cd cds [abstracted [abstraction positive]] fields ih].
   - intros. apply sq. constructor.
   - intros typed_sources complete. destruct(nested_all_uncons typed_sources) as [typed remaining].
     destruct(nested_original_abstraction_trans name container body rawmd rawbody marker nrec cd abstracted
       block parameters metadata typed abstraction) as [raw].
     destruct(complete cd (or_introl eq_refl) abstracted abstraction positive) as [child].
     rw nested_constructor_instance_trans -firstn_map -npars in child.
     destruct(ih remaining (fun c member output abstracts accepted=>
       complete c (or_intror member) output abstracts accepted)) as [tail].
     apply sq. constructor.
     + exists abstracted. split; assumption.
     + exact tail. }
 destruct paired as [paired].
 rw(template_translated_inductive_constructors _ _ _ _ _ _ metadata) map_map.
 apply sq, All_map. eapply All_impl; [exact paired|].
 intros cd [abstracted [abstraction positive]]. exists(trans abstracted). split; assumption.
Qed.
End Fields.

Section Execution.
Context {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)
 (hInj:forall universes, ∥ Property1(Σ.1,universes) ∥)
 (hHeads:forall universes, ∥ DeclarativeNeutralInjectivity(Σ.1,universes) ∥)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations)
 (kn:kername)(md:mutual_inductive_body).
Let worker:=nested_template_body declarations kn (abstract_ind_instance md)(map ind_realargs md.(ind_bodies)).

Lemma nested_selected_constructor_sources_fresh selected heads args name container body rawmd rawbody
 (sources:map(nested_template_source (mkInd name 0) rawmd) rawbody.(Ast.Env.ind_ctors)=
   map(fun cd=>trans(nested_constructor_source name container body cd)) body.(ind_ctors))
 (fresh:nested_template_freshb declarations kn selected heads(map trans args)
   (map(nested_template_source (mkInd name 0) rawmd) rawbody.(Ast.Env.ind_ctors))) :
 All(fun cd=>no_ind_occ selected(nested_constructor_source name container body cd)) body.(ind_ctors).
Proof.
 unfold nested_template_freshb in fresh. apply andb_and in fresh as [_ fresh].
 rw sources forallb_map in fresh. apply forallb_All in fresh.
 eapply All_impl; [exact fresh|]. intros cd absent. now rw no_ind_occ_trans in absent.
Qed.

Lemma nested_declarative_normal_open_complete (Pc:list nesting_head->context->inductive->Instance.t->term->Type) heads bound Γ name u args container body nrec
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
 (normal:All(nested_abstraction_normal declarations)
   (map(fun cd=>trans(nested_constructor_source name container body cd)) body.(ind_ctors)))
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
    Pc ((marker,u)::heads) Γ marker u
     (nested_constructor_instance u(firstn container.(ind_npars) args) abstracted)) body.(ind_ctors))
 (complete:forall selected,
   nested_template_freshb declarations kn selected heads(map trans args)
    (map(fun cd=>trans(nested_constructor_source name container body cd)) body.(ind_ctors)) ->
   forall cd, In cd body.(ind_ctors) -> forall abstracted,
    abstract_nested_constructor Σ (mkInd name 0) (mkInd selected 0) (abstract_ind_instance container) nrec
     (firstn nrec(to_extended_list(smash_context [] container.(ind_params))))
     (smash_context [] container.(ind_params)) (nested_constructor_source name container body cd) abstracted ->
    Pc ((mkInd selected 0,u)::heads) Γ (mkInd selected 0) u
     (nested_constructor_instance u(firstn container.(ind_npars) args) abstracted) ->
    graph worker(nt_constructor ((mkInd selected 0,u)::heads) (Some (nested_boundary declarations (mkInd name 0) u (map trans args))) (nested_rec_flags Σ Γ) #|Γ| (mkInd selected 0) u true
     (trans(nested_constructor_instance u(firstn container.(ind_npars) args) abstracted))) true)
 (admits:nested_bound_admits bound (nested_boundary declarations (mkInd name 0) u (map trans args))=true)
 (captures:nested_capture_free Σ Γ (tInd (mkInd name 0) u args)) :
 graph worker(nt_argument heads bound (nested_rec_flags Σ Γ) #|Γ|(trans(tInd(mkInd name 0) u args))) true.
Proof.
 eapply nested_argument_open_complete; [exact present|exact inactive|exact foreign|].
 destruct(nested_opening_metadata_trans wfΣ translated kn Γ (mkInd name 0) u args container body nrec
   declared single indices eq_refl foreign parameters bounded recorded arity absent closed)
   as [rawmd [rawbody [[[[[block metadata] lookup] valid] candidate] sources]]].
 assert(metadata_one:trans_one_ind_body name 1 #|container.(ind_params)|
   (abstract_ind_instance container) body=Some rawbody) by now rw single in metadata.
 eapply(nested_open_complete declarations kn (abstract_ind_instance md)(map ind_realargs md.(ind_bodies))
   source_accessible heads bound (nested_rec_flags Σ Γ) #|Γ| (trans(tInd(mkInd name 0) u args)) (mkInd name 0) u(map trans args) rawmd rawbody) with (admits:=admits).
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
   pose proof(nested_selected_constructor_sources_fresh selected heads args name container body rawmd rawbody
     sources fresh) as original_sources.
   pose proof(positive (mkInd selected 0) missing different eq_refl (All_impl distinct (fun _ h=>box h))
     (All_impl actuals (fun _ h=>box h)) (All_impl original_sources (fun _ h=>box h))) as fields.
   apply sq. exists nrec. split; [exact candidate|].
   destruct(nested_opening_payload_trans wfΣ hInj hHeads translated name u args container body rawmd rawbody
       (mkInd selected 0) nrec
       (fun abstracted=>Pc ((mkInd selected 0,u)::heads) Γ (mkInd selected 0) u
          (nested_constructor_instance u(firstn container.(ind_npars) args) abstracted))
       (fun output=>graph worker(nt_constructor ((mkInd selected 0,u)::heads) (Some (nested_boundary declarations (mkInd name 0) u (map trans args))) (nested_rec_flags Σ Γ) #|Γ| (mkInd selected 0) u true output) true)
       declared parameters block metadata_one fields) as [executions].
   + intros cd member output abstraction accepted.
       exact(sq(complete selected selected_fresh cd member output abstraction accepted)).
   + eapply nested_normal_executable_constructors_complete.
     * rw sources. exact normal.
     * exact executions.
Qed.
End Execution.
