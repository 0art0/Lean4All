From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
(* Distributed under the terms of the MIT license. *)
(** Reflect original checked constructor fields at the container's abstract
    universes and parameter context into the shared comparison specification. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivity TemplateNestedPositivityFieldReadback
 TemplateNestedPositivityTypedRawSoundness TemplateNestedPositivityTypedReflection
 TemplateNestedPositivityTypedExhaustive TemplateNestedPositivityInstantiation
 PCUICNestedPositivityTypedAbstraction TemplateDirectKernelEnvironment
 TemplateConversionFoundations TemplateConversionTwoContexts.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
Import TemplateConversionTranslation.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Readback.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ){hretroW:RetroknowledgeWellformed Σ}(kernel:direct_kernel_assumptions)
 (declarations:Ast.Env.global_declarations)
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations).
Lemma nested_original_typed_abstraction_reflect name md body cd raw marker nrec output T
 (block:trans_minductive_body name md=Some raw)
 (count:context_assumptions md.(ind_params)=md.(ind_npars))
 (typed:typing (Σ.1,md.(ind_universes)) (smash_context [] md.(ind_params))
   (nested_constructor_source name md body cd) T)
 (abstraction:nested_typed_constructor_abstraction declarations (nested_positivity_environment_of Σ.1)
   (mkInd name 0) marker raw nrec
   (nested_template_source (mkInd name 0) raw
     (trans_constructor_body name 1 #|md.(ind_params)| (abstract_ind_instance md) cd)) output):
 ∥ ∑ result,comparison_abstract_nested_constructor (cumulSpec0 typing) (Σ.1,md.(ind_universes))
   (mkInd name 0) marker (abstract_ind_instance md) nrec
   (firstn nrec(to_extended_list(smash_context [] md.(ind_params))))
   (smash_context [] md.(ind_params))(nested_constructor_source name md body cd)result * (trans result=output) ∥.
Proof.
 destruct(nested_translated_block_data _ _ _ block)as [params [instance npars]].
 assert(universes:raw.(Ast.Env.ind_universes)=md.(ind_universes)).
 { unfold trans_minductive_body in block. destruct(map_option_out _)as [bodies|];cbn in block;
   inversion block;reflexivity. }
 unfold nested_typed_constructor_abstraction in abstraction.
 rw (nested_typed_container_reader_environment declarations Σ.1 raw translated) universes params
   nested_typed_parameter_context_trans instance
   (nested_constructor_source_trans name md body cd raw block) npars firstn_map in abstraction.
 destruct(kernel_injectivity kernel (Σ.1,md.(ind_universes)) wfΣ)as [injectivity].
 destruct(kernel_normalization kernel (Σ.1,md.(ind_universes)) wfΣ)as [normalization].
 destruct(kernel_comparison kernel (Σ.1,md.(ind_universes)) wfΣ)as [comparison].
 assert(formals:All(fun a=>∑ A,typing (Σ.1,md.(ind_universes)) (smash_context [] md.(ind_params)) a A)
   (map tRel(firstn nrec(List.rev(seq 0 md.(ind_npars)))))).
 { pose proof(nested_formal_prefix_typed _ nrec (typing_wf_local typed))as ready.
   rw smash_context_length /= count in ready. exact ready. }
 destruct(nested_typed_raw_abstraction_reflect (Σ:=(Σ.1,md.(ind_universes))) (hretroW:=hretroW) wfΣ injectivity normalization comparison translated
   (mkInd name 0) marker (abstract_ind_instance md)nrec _ _ _ _ abstraction _ eq_refl
   _ _ _ typed eq_refl eq_refl formals)as [[result [abstracts output_same]]].
 apply sq. exists result. split;[|exact output_same].
 rw (nested_constructor_formal_parameters _ _ _ count).
 exact(nested_typed_abstraction_to_common _ _ _ _ _ _ _ _ abstracts).
Qed.
End Readback.
