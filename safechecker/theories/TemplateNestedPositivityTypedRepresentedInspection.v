From MetaRocq.PCUIC Require Import PCUICNormalComparisonInduction.
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityTypedExhaustive.
(* Distributed under the terms of the MIT license. *)
(** Local normalization and representation for production typed openings.
    Original sources retain their comparison evidence through environment
    extension. Repeated-opening accessibility remains a separate hypothesis. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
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
 PCUICNestedPositivityInitialSignature TemplateNestedPositivityFreshReflection TemplateNestedPositivityRepresentedInspection
 TemplateNestedPositivityOpeningRestoration TemplateNestedPositivityTypedFieldReadback
 TemplateNestedPositivityTypedRawSoundness TemplateNestedPositivityTypedInspectionTotal
 TemplateNestedPositivityTypedOpeningTermination PCUICNestedPositivityComparisonInvariants
 PCUICNestedPositivityTypedAbstraction PCUICNestedPositivityRestorationStack
 PCUICNestedPositivityTypeRestoration PCUICNestedPositivityRestorationAccessibility.
From Stdlib Require Import ssreflect ssrbool Lia Relations Operators_Properties Wellfounded.Inclusion.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.SafeChecker Require PCUICPositivitySkeleton.
Import TemplateConversionTranslation TemplateConversionEnvironment.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Lemma nested_typed_computation_old declarations constraints kn child parent:
 nested_typed_computation_descent declarations constraints kn child parent ->
 nested_computation_descent declarations kn child parent.
Proof. intros[edge same]. split;[|exact same]. destruct edge;
 cbn[nested_opens_container]in same;try discriminate;constructor;assumption. Qed.
Lemma nested_typed_computation_accessible declarations constraints kn root:
 Acc(nested_computation_descent declarations kn)root ->
 Acc(nested_typed_computation_descent declarations constraints kn)root.
Proof. eapply Acc_incl. intros child parent;apply nested_typed_computation_old. Qed.
Section Representative.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ){hretroW:RetroknowledgeWellformed Σ}(assumptions:direct_kernel_assumptions).
Theorem nested_represented_typed_opening Γ name c md body cd marker nrec u args output
 (declared:declared_constructor Σ(mkInd name 0,c)md body cd)
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (marker_free:All(no_ind_occ marker.(inductive_mind))args)
 (abstraction:typed_abstract_nested_constructor (Σ.1,md.(ind_universes))(mkInd name 0)marker(abstract_ind_instance md)nrec
   (firstn nrec(to_extended_list(smash_context [] md.(ind_params))))
   (smash_context [] md.(ind_params))(nested_constructor_source name md body cd)output)
 (represented:nested_represented_source Σ(Γ,tInd(mkInd name 0)u args)):
 nested_represented_source Σ(Γ,nested_constructor_instance u(firstn md.(ind_npars)args)output) /\
 Acc(nested_type_descent Σ)(Γ,nested_constructor_instance u(firstn md.(ind_npars)args)output).
Proof.
 destruct represented as[[entries[base[representative[T[older[typed[same depth]]]]]]]]. split.
 - destruct(nested_declared_typed_opening_sorted wfΣ assumptions entries name c md body cd marker nrec
     base u args representative T output older fresh marker_free declared typed same abstraction)
     as[[field[s[checked aligned]]]].
   apply sq. exists(entries++[{|restoration_marker_head:=marker;restoration_owner_head:=mkInd name 0;
     restoration_omitted_parameters:=firstn nrec(firstn md.(ind_npars)args)|}]),base,field,(tSort s).
   split;[apply All_app_inv;[exact older|constructor;[exact fresh|constructor]]|].
   split;[exact checked|]. split;[|exact depth]. rw nested_restore_markers_app. exact aligned.
 - pose proof(nested_declared_typed_opening_type_accessible wfΣ assumptions entries name c md body cd
     marker nrec base u args representative T output older fresh marker_free declared typed same abstraction)as normal.
   eapply nested_type_accessibility_erasure;[exact normal|apply PCUICPositivitySkeleton.lift_erasure_refl].
Qed.
End Representative.
Section Opening.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ){hretroW:RetroknowledgeWellformed Σ}
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations)
 (kn:kername)(md:mutual_inductive_body)
 (full:global_env_ext)(wfFull:wf full)(extension:extends Σ.1 full.1)
 (assumptions:direct_kernel_assumptions).
Theorem nested_represented_typed_opening_transition_normal signature heads bound depth raw ind u args rawmd rawbody marker nrec source output
 (valid:nested_symbolic_signature Σ kn md heads signature)
 (represented:nested_represented_request full signature(nt_argument heads bound depth raw))
 (shape:AstUtils.decompose_app raw=(Ast.tInd ind u,args))
 (lookup:template_inductive declarations ind=Some(rawmd,rawbody))
 (opened:nested_raw_open_valid kn depth ind u args rawmd rawbody)
 (fresh:nested_template_freshb declarations kn marker heads args
   (map(nested_template_source ind rawmd)rawbody.(Ast.Env.ind_ctors)))
 (member:In source(map(nested_template_source ind rawmd)rawbody.(Ast.Env.ind_ctors)))
 (abstraction:nested_typed_constructor_abstraction declarations(nested_positivity_environment_of Σ.1)ind(mkInd marker 0)rawmd nrec source output)
 (missing_full:lookup_env full marker=None):
 ∥∑ signature', nested_symbolic_signature Σ kn md ((mkInd marker 0,u)::heads)signature' *
 nested_represented_request full signature'
  (nt_constructor ((mkInd marker 0,u)::heads) (Some (nested_boundary declarations ind u args)) depth(mkInd marker 0)u true
    (Ast.subst0(List.rev(firstn rawmd.(Ast.Env.ind_npars)args))(subst_instance u output)))∥ /\
 Acc(nested_typed_computation_descent declarations(nested_positivity_environment_of Σ.1)kn)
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
 rw -equal in abstraction.
 destruct(nested_original_typed_abstraction_reflect wfΣ assumptions declarations translated name container body cd rawmd
   (mkInd marker 0)nrec output T block(onNpars formed)(proj1 ctor)eq_refl typed abstraction)
   as[[result[abstracted result_erased]]].
 assert(source_saturated:nested_head_saturated signature(nested_constructor_source name container body cd)).
 { exact(env_prop_typing typing_head_saturation(Σ.1,container.(ind_universes))wfΣ _ _ _ typed signature(nested_symbolic_models valid)). }
 assert(actual_saturated:forallb(nested_head_saturated signature)actual).
 { cbn[nested_head_saturated]in saturated. now apply andb_and in saturated as[_ saturated]. }
 assert(field_saturated:nested_head_saturated(nested_signature_add signature(mkInd marker 0)(ind_realargs body-nrec))
  (nested_constructor_instance u(firstn container.(ind_npars)actual)result)).
 { eapply(nested_comparison_instance_saturated(cumulSpec0 typing)
     (cf:=cf)(gc:=gc)(gcc:=gcc)(Σ:=(Σ.1,container.(ind_universes))));
   [exact wfΣ|exact(nested_symbolic_models valid)| |exact absent_signature|exact abstracted|exact source_saturated|].
   - eapply nested_declared_signature_count;[exact wfΣ|exact(nested_symbolic_models valid)|exact declared].
   - apply All_forallb,All_firstn. now apply forallb_All. }
 assert(ctor_full:declared_constructor full(mkInd name 0,c)container body cd).
 { eapply weakening_env_declared_constructor;eassumption. }
 assert(extended_abstraction:comparison_abstract_nested_constructor(cumulSpec0 typing)
   (full.1,container.(ind_universes))(mkInd name 0)(mkInd marker 0)(abstract_ind_instance container)nrec
   (firstn nrec(to_extended_list(smash_context [] container.(ind_params))))
   (smash_context [] container.(ind_params))(nested_constructor_source name container body cd)result).
 { eapply comparison_abstract_nested_constructor_impl;[| |exact abstracted].
   - intros Δ problem x y A conversion. exact(weakening_env_cumulSpec0 (Σ.1,container.(ind_universes)) Δ problem x y A conversion full.1 wfFull extension).
   - intros Δ x y reduced. eapply weakening_env_positivity_reduction;[exact wfFull|exact extension|exact reduced]. }
 destruct(nested_represented_typed_opening wfFull assumptions Γ name c container body cd(mkInd marker 0)nrec u actual result
   ctor_full missing_full actual_fresh
   (nested_common_abstraction_to_typed (Σ:=(full.1,container.(ind_universes)))wfFull _ _ _ _ _ _ _ _ extended_abstraction)
   represented)as[field_represented field_normal].
 assert(field_erased:trans(nested_constructor_instance u(firstn container.(ind_npars)actual)result)=
  Ast.subst0(List.rev(firstn rawmd.(Ast.Env.ind_npars)args))(subst_instance u output)).
 { rw nested_constructor_instance_trans result_erased -firstn_map arguments npars. reflexivity. }
 split.
 - apply sq. exists(nested_signature_add signature(mkInd marker 0)(ind_realargs body-nrec)).
   split;[exact extended|]. apply sq. exists Γ,(nested_constructor_instance u(firstn container.(ind_npars)actual)result).
   split;[exact depth_eq|]. split;[exact field_erased|now split].
 - apply nested_typed_computation_accessible. eapply nested_symbolic_type_computation_accessible;
   [exact wfΣ|exact translated|exact(nested_symbolic_models extended)| |exact depth_eq|exact field_erased|exact field_saturated].
   eapply nested_type_accessibility_prefix;[exact wfFull|exact extension|exact field_normal].
Qed.
End Opening.
Section Staged.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ){hretroW:RetroknowledgeWellformed Σ}
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations)
 (kn:kername)(md:mutual_inductive_body)(wfAr:wf(arities_env Σ kn md))
 (assumptions:direct_kernel_assumptions).
Theorem nested_represented_typed_inspection_step child parent
 (edge:nested_typed_inspection_descent declarations(nested_positivity_environment_of Σ.1)kn child parent):
 nested_represented_inspection Σ kn md parent -> nested_represented_inspection Σ kn md child.
Proof.
 intros[[signature[valid represented]]]. pose proof edge as original.
 destruct edge;
 try solve[apply sq;exists signature;split;[exact valid|];
  eapply nested_represented_computation_transition;
  [exact wfΣ|exact translated|exact(nested_symbolic_models valid)|exact wfAr|
   exact (nested_represented_arities_extension kn md)|exact assumptions|
   eapply nested_typed_computation_old;split;[exact original|reflexivity]|exact represented]].
 eapply proj1. eapply nested_represented_typed_opening_transition_normal;
 [exact wfΣ|exact hretroW|exact translated|exact wfAr|exact (nested_represented_arities_extension kn md)|
  exact assumptions|exact valid|exact represented|try eassumption..].
 eapply (nested_selected_marker_arities_missing translated kn md);eassumption.
Qed.
Theorem nested_represented_typed_inspection_path child parent
 (path:clos_refl_trans _ (nested_typed_inspection_descent declarations(nested_positivity_environment_of Σ.1)kn)child parent):
 nested_represented_inspection Σ kn md parent -> nested_represented_inspection Σ kn md child.
Proof.
 induction path;intro represented.
 - eapply nested_represented_typed_inspection_step;eassumption.
 - exact represented.
 - apply IHpath1,IHpath2,represented.
Qed.
(** Every opening starts a locally terminating constructor inspection. This
    follows from the declared source's sort, independently of the sort mode. *)
Theorem nested_represented_typed_opening_computation_accessible child parent
 (edge:nested_typed_container_descent declarations(nested_positivity_environment_of Σ.1)kn child parent)
 (represented:nested_represented_inspection Σ kn md parent):
 Acc(nested_typed_computation_descent declarations(nested_positivity_environment_of Σ.1)kn)child.
Proof.
 destruct represented as[[signature[valid represented]]].
 destruct edge as[edge opening]. destruct edge;
 cbn[nested_opens_container]in opening;try discriminate opening.
 eapply proj2. eapply nested_represented_typed_opening_transition_normal;
 [exact wfΣ|exact hretroW|exact translated|exact wfAr|exact (nested_represented_arities_extension kn md)|
  exact assumptions|exact valid|exact represented|try eassumption..].
 eapply (nested_selected_marker_arities_missing translated kn md);eassumption.
Qed.
Theorem nested_represented_typed_inspection_computation_step child parent
 (edge:nested_typed_inspection_descent declarations(nested_positivity_environment_of Σ.1)kn child parent)
 (represented:nested_represented_inspection Σ kn md parent)
 (normal:Acc(nested_typed_computation_descent declarations(nested_positivity_environment_of Σ.1)kn)parent):
 Acc(nested_typed_computation_descent declarations(nested_positivity_environment_of Σ.1)kn)child.
Proof.
 destruct(nested_opens_container child parent)eqn:opens.
 - eapply nested_represented_typed_opening_computation_accessible;[split;eassumption|exact represented].
 - eapply Acc_inv;[exact normal|split;eassumption].
Qed.
Theorem nested_represented_typed_inspection_normal_path child parent
 (path:clos_refl_trans _ (nested_typed_inspection_descent declarations(nested_positivity_environment_of Σ.1)kn)child parent):
 nested_represented_inspection Σ kn md parent ->
 Acc(nested_typed_computation_descent declarations(nested_positivity_environment_of Σ.1)kn)parent ->
 Acc(nested_typed_computation_descent declarations(nested_positivity_environment_of Σ.1)kn)child.
Proof.
 induction path;intros represented normal.
 - eapply nested_represented_typed_inspection_computation_step;eassumption.
 - exact normal.
 - apply IHpath1.
   + eapply nested_represented_typed_inspection_path;[exact path2|exact represented].
   + exact(IHpath2 represented normal).
Qed.
Theorem nested_represented_typed_opening_normalization_from_root root
 (represented:nested_represented_inspection Σ kn md root)
 (normal:Acc(nested_typed_computation_descent declarations(nested_positivity_environment_of Σ.1)kn)root):
 nested_typed_opening_local_normalization declarations(nested_positivity_environment_of Σ.1)kn root.
Proof.
 intros node path. eapply nested_represented_typed_inspection_normal_path;
 [|exact represented|exact normal].
 clear represented normal. induction path.
 - apply clos_t_clos_rt. eapply nested_typed_frontier_inspection_path;exact H.
 - apply rt_refl.
 - eapply rt_trans;eassumption.
Qed.
Theorem nested_represented_typed_inspection_opening_iff_from_root root
 (represented:nested_represented_inspection Σ kn md root)
 (normal:Acc(nested_typed_computation_descent declarations(nested_positivity_environment_of Σ.1)kn)root):
 Acc(nested_typed_inspection_descent declarations(nested_positivity_environment_of Σ.1)kn)root <->
 Acc(nested_typed_opening_frontier declarations(nested_positivity_environment_of Σ.1)kn)root.
Proof.
 rw nested_typed_inspection_accessibility_split. split;[tauto|].
 intro openings. split;[exact openings|].
 exact(nested_represented_typed_opening_normalization_from_root root represented normal).
Qed.
Theorem nested_typed_constructor_inspection_local_production Γ source T q ind
 (fresh:lookup_env Σ kn=None)
 (shape:nested_constructor_telescope ind source)
 (typed:typing(arities_env Σ kn md)Γ source T)
 (depth:#|Γ|=nested_inspection_depth q)(erased:trans source=nested_inspection_term q):
 Acc(nested_typed_computation_descent declarations(nested_positivity_environment_of Σ.1)kn)q.
Proof.
 pose proof(nested_arities_symbolic_signature wfΣ kn md wfAr fresh)as signature.
 destruct(kernel_injectivity assumptions(arities_env Σ kn md)wfAr)as[injectivity].
 destruct(kernel_normalization assumptions(arities_env Σ kn md)wfAr)as[normalization].
 destruct(kernel_comparison assumptions(arities_env Σ kn md)wfAr)as[comparison].
 apply nested_typed_computation_accessible. eapply nested_symbolic_type_computation_accessible;
 [exact wfΣ|exact translated|exact(nested_symbolic_models signature)| |exact depth|exact erased|].
 - eapply nested_type_accessibility_prefix;[exact wfAr|exact (nested_represented_arities_extension kn md)|].
   exact(nested_constructor_type_accessible wfAr injectivity (comparison_neutral_injectivity comparison) normalization comparison ind Γ source T shape typed).
 - exact(nested_typed_head_saturated wfAr typed).
Qed.
End Staged.
