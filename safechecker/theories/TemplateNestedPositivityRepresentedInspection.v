From MetaRocq.PCUIC Require Import PCUICNormalComparisonInduction.
(* Distributed under the terms of the MIT license. *)
(** Every raw inspection edge preserves a typed computational representative in
    staged arities and a symbolic head signature over the completed prefix.
    Openings recover original declared sources and extend the signature with
    the actual fresh marker. Under existing Prop-mode resources, all reachable
    local computation is accessible. Full inspection accessibility is therefore
    equivalent to opening-frontier accessibility; no decreasing opening measure
    or universal termination theorem is asserted here. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.SafeChecker Require TemplateConversionSimulations.
From MetaRocq.SafeChecker Require TemplateNestedPositivityNormalization.
From MetaRocq.PCUIC Require PCUICInduction.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICNormalInjectivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityRepresentedComputation
 TemplateNestedPositivity TemplateDirectPositivity
 TemplateNestedPositivityRepresentativeInvariant TemplateNestedPositivityOpeningReflection
 TemplateNestedPositivityFieldReadback TemplateNestedPositivityAbstractionReflection
 TemplateNestedPositivityInstantiation TemplateNestedPositivityDeclared
 TemplateNestedPositivityRawSoundness TemplateNestedPositivityAbstraction
 TemplateNestedPositivitySymbolicComputation TemplateNestedPositivityOpeningTermination
 TemplateConversion TemplateConversionFoundations TemplateConversionEnvironmentModel
 PCUICNestedPositivitySymbolicSignature PCUICNestedPositivitySaturationAbstraction
 PCUICNestedPositivitySourceTyping PCUICNestedPositivitySaturation
 PCUICNestedPositivityTypeNormalization PCUICNestedPositivityConstructorNormalization PCUICNestedPositivityConstructorShape
 TemplateDirectKernelEnvironment TemplateNestedPositivityTotal
 PCUICNestedPositivityInitialSignature TemplateNestedPositivityFreshReflection.
From Stdlib Require Import ssreflect ssrbool Lia Relations Operators_Properties.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
Import TemplateConversionTranslation TemplateConversionEnvironment.
Local Open Scope type_scope.
Set Default Goal Selector "!".
(** Surface lifts are peeled by computational calls, so a represented source
    also represents its surface core. *)
Lemma nested_surface_core_represented {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 (Σ:global_env_ext)(wfΣ:wf Σ)(assumptions:direct_kernel_assumptions) Γ t :
 nested_represented_source Σ(Γ,t) -> nested_represented_source Σ(Γ,TemplateConversionSimulations.TemplateConversionReduction.source_surface_core t).
Proof.
 induction t using PCUICInduction.term_forall_list_ind;intros represented;cbn;try exact represented.
 match goal with IH:nested_represented_source _ _ -> _ |- _ => apply IH end.
 eapply nested_represented_source_transition;[exact wfΣ|exact assumptions| |exact represented].
 apply nrt_computation. apply TemplateNestedPositivityNormalization.nsd_up.
Qed.
Lemma nested_surface_core_saturated signature t :
 nested_head_saturated signature t -> nested_head_saturated signature(TemplateConversionSimulations.TemplateConversionReduction.source_surface_core t).
Proof.
 induction t using PCUICInduction.term_forall_list_ind;intros saturated;cbn in *;try exact saturated.
 match goal with IH:is_true(nested_head_saturated _ _) -> _ |- _ => apply IH end. exact saturated.
Qed.
Section Opening.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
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
Theorem nested_represented_opening_transition_normal signature heads bound depth raw ind u args rawmd rawbody marker nrec source output
 (valid:nested_symbolic_signature Σ kn md heads signature)
 (represented:nested_represented_request full signature(nt_argument heads bound depth raw))
 (shape:AstUtils.decompose_app raw=(Ast.tInd ind u,args))
 (lookup:template_inductive declarations ind=Some(rawmd,rawbody))
 (opened:nested_raw_open_valid kn depth ind u args rawmd rawbody)
 (fresh:nested_template_freshb declarations kn marker heads args
   (map(nested_template_source ind rawmd)rawbody.(Ast.Env.ind_ctors)))
 (member:In source(map(nested_template_source ind rawmd)rawbody.(Ast.Env.ind_ctors)))
 (abstraction:nested_raw_abstraction declarations ind(mkInd marker 0)(nested_template_instance rawmd)nrec
   (firstn nrec(map Ast.tRel(List.rev(seq 0 rawmd.(Ast.Env.ind_npars)))))source output)
 (missing_full:lookup_env full marker=None):
 ∥∑ signature', nested_symbolic_signature Σ kn md ((mkInd marker 0,u)::heads)signature' *
 nested_represented_request full signature'
  (nt_constructor ((mkInd marker 0,u)::heads) (Some (nested_boundary declarations ind u args)) depth(mkInd marker 0)u true
    (Ast.subst0(List.rev(firstn rawmd.(Ast.Env.ind_npars)args))(subst_instance u output)))∥ /\
 Acc(nested_computation_descent declarations kn)
  (nt_constructor ((mkInd marker 0,u)::heads) (Some (nested_boundary declarations ind u args)) depth(mkInd marker 0)u true
    (Ast.subst0(List.rev(firstn rawmd.(Ast.Env.ind_npars)args))(subst_instance u output))).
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
 pose proof(template_completed_environment_view wfΣ declarations translated)as view.
 pose proof(nested_template_environment_view_universes Σ container.(ind_universes)declarations view)as source_view.
 destruct(kernel_injectivity assumptions(Σ.1,container.(ind_universes))wfΣ)as[injectivity].
 destruct(kernel_comparison assumptions(Σ.1,container.(ind_universes))wfΣ)as[comparison].
 rw -equal abstract_instance in abstraction.
 destruct(kernel_normalization assumptions(Σ.1,container.(ind_universes))wfΣ)as[source_norm].
 destruct(nested_original_abstraction_raw_reflect(Σ:=(Σ.1,container.(ind_universes)))
  wfΣ injectivity (comparison_neutral_injectivity comparison) source_norm declarations source_view name container body cd rawmd(mkInd marker 0)nrec output T
  block(onNpars formed)typed abstraction)as[[result[abstracted result_erased]]].
 assert(here:abstract_nested_constructor Σ(mkInd name 0)(mkInd marker 0)(abstract_ind_instance container)nrec
  (firstn nrec(to_extended_list(smash_context [] container.(ind_params))))
  (smash_context [] container.(ind_params))(nested_constructor_source name container body cd)result).
 { eapply abstract_nested_constructor_red_impl;[|exact abstracted].
   intros Δ x y reduced. destruct Σ as[global universes].
   eapply nested_positivity_reduction_universes;exact reduced. }
 assert(source_saturated:nested_head_saturated signature(nested_constructor_source name container body cd)).
 { exact(env_prop_typing typing_head_saturation(Σ.1,container.(ind_universes))wfΣ _ _ _ typed signature(nested_symbolic_models valid)). }
 assert(actual_saturated:forallb(nested_head_saturated signature)actual).
 { cbn[nested_head_saturated]in saturated. now apply andb_and in saturated as[_ saturated]. }
 assert(field_saturated:nested_head_saturated(nested_signature_add signature(mkInd marker 0)(ind_realargs body-nrec))
  (nested_constructor_instance u(firstn container.(ind_npars)actual)result)).
 { eapply nested_abstraction_instance_saturated;
   [exact wfΣ|exact(nested_symbolic_models valid)| |exact absent_signature|exact here|exact source_saturated|].
   - eapply nested_declared_signature_count;[exact wfΣ|exact(nested_symbolic_models valid)|exact declared].
   - apply All_forallb,All_firstn. now apply forallb_All. }
 assert(ctor_full:declared_constructor full(mkInd name 0,c)container body cd).
 { eapply weakening_env_declared_constructor;eassumption. }
 assert(field_represented:nested_represented_source full
  (Γ,nested_constructor_instance u(firstn container.(ind_npars)actual)result)).
 { eapply nested_represented_source_transition;
   [exact wfFull|exact assumptions| |exact represented].
   eapply nrt_open with(marker:=mkInd marker 0)(nrec:=nrec);[exact ctor_full|exact missing_full|exact actual_fresh|].
   now apply nested_opening_abstraction_extension. }
 assert(field_normal:Acc(nested_type_descent full)
  (Γ,nested_constructor_instance u(firstn container.(ind_npars)actual)result)).
 { eapply nested_represented_opening_type_accessible with(marker:=mkInd marker 0)(nrec:=nrec);
   [exact wfFull|exact assumptions|exact ctor_full|exact missing_full|exact actual_fresh| |exact represented].
   now apply nested_opening_abstraction_extension. }
 assert(field_erased:trans(nested_constructor_instance u(firstn container.(ind_npars)actual)result)=
  Ast.subst0(List.rev(firstn rawmd.(Ast.Env.ind_npars)args))(subst_instance u output)).
 { rw nested_constructor_instance_trans result_erased -firstn_map arguments npars. reflexivity. }
 split.
 - apply sq. exists(nested_signature_add signature(mkInd marker 0)(ind_realargs body-nrec)).
   split;[exact extended|]. apply sq. exists Γ,(nested_constructor_instance u(firstn container.(ind_npars)actual)result).
   split;[exact depth_eq|]. split;[exact field_erased|now split].
 - eapply nested_symbolic_type_computation_accessible;
   [exact wfΣ|exact translated|exact(nested_symbolic_models extended)| |exact depth_eq|exact field_erased|exact field_saturated].
   eapply nested_type_accessibility_prefix;[exact wfFull|exact extension|exact field_normal].
Qed.
Theorem nested_represented_opening_transition signature heads bound depth raw ind u args rawmd rawbody marker nrec source output
 (valid:nested_symbolic_signature Σ kn md heads signature)
 (represented:nested_represented_request full signature(nt_argument heads bound depth raw))
 (shape:AstUtils.decompose_app raw=(Ast.tInd ind u,args))
 (lookup:template_inductive declarations ind=Some(rawmd,rawbody))
 (opened:nested_raw_open_valid kn depth ind u args rawmd rawbody)
 (fresh:nested_template_freshb declarations kn marker heads args
   (map(nested_template_source ind rawmd)rawbody.(Ast.Env.ind_ctors)))
 (member:In source(map(nested_template_source ind rawmd)rawbody.(Ast.Env.ind_ctors)))
 (abstraction:nested_raw_abstraction declarations ind(mkInd marker 0)(nested_template_instance rawmd)nrec
   (firstn nrec(map Ast.tRel(List.rev(seq 0 rawmd.(Ast.Env.ind_npars)))))source output)
 (missing_full:lookup_env full marker=None):
 ∥∑ signature', nested_symbolic_signature Σ kn md ((mkInd marker 0,u)::heads)signature' *
 nested_represented_request full signature'
  (nt_constructor ((mkInd marker 0,u)::heads) (Some (nested_boundary declarations ind u args)) depth(mkInd marker 0)u true
    (Ast.subst0(List.rev(firstn rawmd.(Ast.Env.ind_npars)args))(subst_instance u output)))∥.
Proof.
 exact(proj1(nested_represented_opening_transition_normal signature heads bound depth raw ind u args rawmd rawbody marker nrec source output
   valid represented shape lookup opened fresh member abstraction missing_full)).
Qed.
End Opening.
Definition nested_inspection_heads q :=
 match q with nt_argument heads bound _ _|nt_constructor heads bound _ _ _ _ _=>heads|_=>[]end.
Definition nested_represented_inspection {cf:checker_flags}{gc:GuardChecker}
 (Σ:global_env_ext)kn md q:Prop:=
 ∥∑ signature,nested_symbolic_signature Σ kn md(nested_inspection_heads q)signature *
 nested_represented_request(arities_env Σ kn md)signature q∥.
Section Staged.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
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
Theorem nested_represented_inspection_step child parent
 (edge:nested_inspection_descent declarations kn child parent):
 nested_represented_inspection Σ kn md parent -> nested_represented_inspection Σ kn md child.
Proof.
 intros[[signature[valid represented]]]. pose proof edge as original.
 destruct edge;
 try solve[apply sq;exists signature;split;[exact valid|];
  eapply nested_represented_computation_transition;
  [exact wfΣ|exact translated|exact(nested_symbolic_models valid)|exact wfAr|
   exact nested_represented_arities_extension|exact assumptions|
   split;[exact original|reflexivity]|exact represented]].
 eapply nested_represented_opening_transition;
 [exact wfΣ|exact translated|exact wfAr|exact nested_represented_arities_extension|
  exact assumptions|exact valid|exact represented|try eassumption..].
 eapply nested_selected_marker_arities_missing;eassumption.
Qed.
Theorem nested_represented_inspection_path child parent
 (path:clos_refl_trans _ (nested_inspection_descent declarations kn)child parent):
 nested_represented_inspection Σ kn md parent -> nested_represented_inspection Σ kn md child.
Proof.
 induction path;intro represented.
 - eapply nested_represented_inspection_step;eassumption.
 - exact represented.
 - apply IHpath1,IHpath2,represented.
Qed.
(** Every opening starts a locally terminating constructor inspection. This
    follows from the declared source's sort, independently of the sort mode. *)
Theorem nested_represented_opening_computation_accessible child parent
 (edge:nested_container_descent declarations kn child parent)
 (represented:nested_represented_inspection Σ kn md parent):
 Acc(nested_computation_descent declarations kn)child.
Proof.
 destruct represented as[[signature[valid represented]]].
 destruct edge as[edge opening]. destruct edge;
 cbn[nested_opens_container]in opening;try discriminate opening.
 eapply proj2. eapply nested_represented_opening_transition_normal;
 [exact wfΣ|exact translated|exact wfAr|exact nested_represented_arities_extension|
  exact assumptions|exact valid|exact represented|try eassumption..].
 eapply nested_selected_marker_arities_missing;eassumption.
Qed.
Theorem nested_represented_inspection_computation_step child parent
 (edge:nested_inspection_descent declarations kn child parent)
 (represented:nested_represented_inspection Σ kn md parent)
 (normal:Acc(nested_computation_descent declarations kn)parent):
 Acc(nested_computation_descent declarations kn)child.
Proof.
 destruct(nested_opens_container child parent)eqn:opens.
 - eapply nested_represented_opening_computation_accessible;[split;eassumption|exact represented].
 - eapply Acc_inv;[exact normal|split;eassumption].
Qed.
Theorem nested_represented_inspection_normal_path child parent
 (path:clos_refl_trans _ (nested_inspection_descent declarations kn)child parent):
 nested_represented_inspection Σ kn md parent ->
 Acc(nested_computation_descent declarations kn)parent ->
 Acc(nested_computation_descent declarations kn)child.
Proof.
 induction path;intros represented normal.
 - eapply nested_represented_inspection_computation_step;eassumption.
 - exact normal.
 - apply IHpath1.
   + eapply nested_represented_inspection_path;[exact path2|exact represented].
   + exact(IHpath2 represented normal).
Qed.
Theorem nested_represented_opening_normalization_from_root root
 (represented:nested_represented_inspection Σ kn md root)
 (normal:Acc(nested_computation_descent declarations kn)root):
 nested_opening_local_normalization declarations kn root.
Proof.
 intros node path. eapply nested_represented_inspection_normal_path;
 [|exact represented|exact normal].
 clear represented normal. induction path.
 - apply clos_t_clos_rt. eapply nested_frontier_inspection_path;exact H.
 - apply rt_refl.
 - eapply rt_trans;eassumption.
Qed.
Theorem nested_represented_inspection_opening_iff_from_root root
 (represented:nested_represented_inspection Σ kn md root)
 (normal:Acc(nested_computation_descent declarations kn)root):
 Acc(nested_inspection_descent declarations kn)root <->
 Acc(nested_opening_frontier declarations kn)root.
Proof.
 rw nested_inspection_accessibility_split. split;[tauto|].
 intro openings. split;[exact openings|].
 exact(nested_represented_opening_normalization_from_root root represented normal).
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
Theorem nested_represented_opening_local_normalization root
 (represented:nested_represented_inspection Σ kn md root):
 nested_opening_local_normalization declarations kn root.
Proof.
 intros node path. apply nested_represented_inspection_local.
 eapply nested_represented_inspection_path;[|exact represented].
 clear represented. induction path.
 - apply clos_t_clos_rt. eapply nested_frontier_inspection_path;exact H.
 - apply rt_refl.
 - eapply rt_trans;eassumption.
Qed.
Theorem nested_represented_inspection_opening_iff root
 (represented:nested_represented_inspection Σ kn md root):
 Acc(nested_inspection_descent declarations kn)root <->
 Acc(nested_opening_frontier declarations kn)root.
Proof.
 rw nested_inspection_accessibility_split. split;[tauto|].
 intro openings. split;[exact openings|now apply nested_represented_opening_local_normalization].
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
