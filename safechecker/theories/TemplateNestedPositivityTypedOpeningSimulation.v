From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
(* Distributed under the terms of the MIT license. *)
(** Erase every declarative typed opening witness for executable candidate coverage. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityOpeningSimulation
 TemplateNestedPositivityTypedSimulation TemplateNestedPositivityTypedRawSoundness
 TemplateNestedPositivityTypedExhaustive PCUICNestedPositivityTypedAbstraction
 TemplateDirectKernelEnvironment TemplateNestedPositivityInstantiation
 TemplateNestedPositivityFieldReadback TemplateConversionFoundations
 TemplateNestedPositivityAbstractionReflection PCUICNestedPositivitySourceTyping
 TemplateNestedPositivity TemplateBlockReadback TemplateConversionTwoContexts.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
Import TemplateConversionTranslation.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Fields.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ){hretroW:RetroknowledgeWellformed Σ}
 (kernel:direct_kernel_assumptions)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations).

Lemma nested_original_comparison_abstraction_trans name container body rawmd rawbody marker nrec cd output
 (block:trans_minductive_body name container=Some rawmd)
 (parameters:container.(ind_npars)=context_assumptions container.(ind_params))
 (metadata:trans_one_ind_body name 1 #|container.(ind_params)| (abstract_ind_instance container) body=Some rawbody)
 (typed:∑ T, typing (Σ.1,container.(ind_universes)) (smash_context [] container.(ind_params))
   (nested_constructor_source name container body cd) T)
 (abstraction:comparison_abstract_nested_constructor (cumulSpec0 typing) (Σ.1,container.(ind_universes)) (mkInd name 0) marker (abstract_ind_instance container) nrec
   (firstn nrec(to_extended_list(smash_context [] container.(ind_params))))
   (smash_context [] container.(ind_params)) (nested_constructor_source name container body cd) output) :
 ∥ nested_typed_constructor_abstraction declarations (nested_positivity_environment_of Σ.1) (mkInd name 0) marker rawmd nrec
  (nested_template_source (mkInd name 0) rawmd
    (trans_constructor_body name 1 #|container.(ind_params)| (abstract_ind_instance container) cd))
  (trans output) ∥.
Proof.
 destruct(nested_translated_block_data _ _ _ block)as [params [instance npars]].
 assert(universes:rawmd.(Ast.Env.ind_universes)=container.(ind_universes)).
 { unfold trans_minductive_body in block. destruct(map_option_out _)as[bodies|];cbn in block;
   inversion block;reflexivity. }
 destruct typed as[T typed].
 destruct(kernel_injectivity kernel (Σ.1,container.(ind_universes)) wfΣ)as[injectivity].
 destruct(kernel_normalization kernel (Σ.1,container.(ind_universes)) wfΣ)as[normalization].
 destruct(kernel_comparison kernel (Σ.1,container.(ind_universes)) wfΣ)as[comparison].
 pose proof(nested_common_abstraction_to_typed (Σ:=(Σ.1,container.(ind_universes))) wfΣ _ _ _ _ _ _ _ _ abstraction)as concrete.
 destruct(nested_typed_abstraction_trans (Σ:=(Σ.1,container.(ind_universes))) (hretroW:=hretroW) wfΣ injectivity
   normalization comparison translated (mkInd name 0) marker (abstract_ind_instance container)nrec
   _ _ _ _ concrete _ typed)as[raw].
 rw(nested_constructor_formal_parameters _ _ _ (eq_sym parameters)) map_map in raw.
 apply sq. unfold nested_typed_constructor_abstraction.
 rw(nested_typed_container_reader_environment declarations Σ.1 rawmd translated) universes params
   nested_typed_parameter_context_trans instance npars
   (nested_constructor_source_trans name container body cd rawmd block) firstn_map.
 exact raw.
Qed.

Lemma nested_typed_opening_payload_trans name u args container body rawmd rawbody marker nrec
 (P:term->Type)(check:Ast.term->Type)
 (declared:declared_inductive Σ (mkInd name 0) container body)
 (parameters:container.(ind_npars)=context_assumptions container.(ind_params))
 (block:trans_minductive_body name container=Some rawmd)
 (metadata:trans_one_ind_body name 1 #|container.(ind_params)| (abstract_ind_instance container) body=Some rawbody)
 (fields:All(fun cd=>∑ abstracted,
   comparison_abstract_nested_constructor (cumulSpec0 typing) (Σ.1,container.(ind_universes)) (mkInd name 0) marker (abstract_ind_instance container) nrec
    (firstn nrec(to_extended_list(smash_context [] container.(ind_params))))
    (smash_context [] container.(ind_params)) (nested_constructor_source name container body cd) abstracted *
   P abstracted) body.(ind_ctors))
 (complete:forall cd, In cd body.(ind_ctors) -> forall abstracted,
   comparison_abstract_nested_constructor (cumulSpec0 typing) (Σ.1,container.(ind_universes)) (mkInd name 0) marker (abstract_ind_instance container) nrec
    (firstn nrec(to_extended_list(smash_context [] container.(ind_params))))
    (smash_context [] container.(ind_params)) (nested_constructor_source name container body cd) abstracted ->
   P abstracted ->
   ∥ check(trans(nested_constructor_instance u(firstn container.(ind_npars) args) abstracted)) ∥) :
 ∥ All(fun source=>∑ abstracted,
  nested_typed_constructor_abstraction declarations (nested_positivity_environment_of Σ.1) (mkInd name 0) marker rawmd nrec source abstracted *
  check(Ast.subst0(List.rev(firstn rawmd.(Ast.Env.ind_npars)(map trans args)))(subst_instance u abstracted)))
  (map(nested_template_source (mkInd name 0) rawmd) rawbody.(Ast.Env.ind_ctors)) ∥.
Proof.
 destruct(nested_translated_block_data _ _ _ block) as [params [instance npars]].
 pose proof(nested_declared_body_sources_typed (wfΣ:=wfΣ) name container body declared) as typed_sources.
 assert(paired:∥ All(fun cd=>∑ abstracted,
  nested_typed_constructor_abstraction declarations (nested_positivity_environment_of Σ.1) (mkInd name 0) marker rawmd nrec
   (nested_template_source (mkInd name 0) rawmd
    (trans_constructor_body name 1 #|container.(ind_params)| (abstract_ind_instance container) cd)) (trans abstracted) *
  check(Ast.subst0(List.rev(firstn rawmd.(Ast.Env.ind_npars)(map trans args)))(subst_instance u(trans abstracted)))) body.(ind_ctors) ∥).
 { revert typed_sources complete. induction fields as [|cd cds [abstracted [abstraction positive]] fields ih].
   - intros. apply sq. constructor.
   - intros typed_sources complete. destruct(nested_all_uncons typed_sources) as [typed remaining].
     destruct(nested_original_comparison_abstraction_trans name container body rawmd rawbody marker nrec cd abstracted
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
