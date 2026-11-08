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
 TemplateConversionFoundations TemplateConversionTwoContexts
 PCUICNestedPositivityMarkerRestoration PCUICAbstractUniverseIdentity.
From MetaRocq.PCUIC Require Import PCUICCumulativitySpec PCUICCtxInst PCUICAnnotatedSmash PCUICClosedTyp PCUICLiftSubst
 PCUICUnivSubst PCUICWeakeningEnvTyp PCUICUnivSubstitutionConv PCUICCaseInstantiation PCUICAstUtils PCUICSubslet PCUICClosed.
From MetaRocq.PCUIC Require PCUICContextSelfInstantiation PCUICConstructorObserver PCUICWeakeningTyp.
From Stdlib Require Import ssreflect ssrbool.
Import TemplateConversionTranslation.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Readback.
Context {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ){hretroW:RetroknowledgeWellformed Σ}(kernel:direct_kernel_assumptions)
 (declarations:Ast.Env.global_declarations)
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations).
(** Note 71 at the root: the formal parameters of a block, read in its
    smashed parameter context, instantiate the whole parameter telescope of the
    block in every extension of that context. *)
Lemma nested_formal_parameter_instance name md ind other nrec
 (declared_any:declared_inductive Σ.1 ind md other)(named:ind.(inductive_mind)=name)
 (count:context_assumptions md.(ind_params)=md.(ind_npars))
 (local:wf_local (Σ.1,md.(ind_universes)) (smash_context [] md.(ind_params))):
 nested_parameter_instance (Σ:=(Σ.1,md.(ind_universes))) (mkInd name 0) (abstract_ind_instance md)
   (smash_context [] md.(ind_params)) (map tRel(firstn nrec(List.rev(seq 0 md.(ind_npars))))).
Proof.
 assert(first:∑ body, declared_inductive Σ.1 (mkInd name 0) md body).
 { destruct declared_any as [minductive nth].
   destruct(nth_error(ind_bodies md) 0)as [b|] eqn:e.
   - exists b. split;[cbn;rw -named;exact minductive|exact e].
   - exfalso. apply nth_error_None in e.
     assert(none:nth_error(ind_bodies md)(inductive_ind ind)=None) by (apply nth_error_None;lia).
     congruence. }
 destruct first as [body declared].
 pose proof(declared_inductive_wf_ext_wk Σ.1 md name wfΣ (proj1 declared))as wk.
 pose proof(onParams(on_declared_inductive (Σ:=Σ.1) (wfΣ:=wfΣ) declared).1)as wfparams.
 assert(identity:(ind_params md)@[abstract_ind_instance md]=ind_params md).
 { exact(abstract_typed_context_identity (Σ.1,md.(ind_universes)) _ wk wfparams). }
 set(S:=smash_context [] md.(ind_params)) in *.
 pose proof(closed_wf_local (Σ:=(Σ.1,md.(ind_universes))) wfΣ local)as closedS.
 rw -(nested_constructor_formal_parameters _ _ nrec count).
 exists md, body, (List.rev((ind_params md)@[abstract_ind_instance md])),
   (List.rev((ind_indices body)@[abstract_ind_instance md])), (skipn nrec(to_extended_list S)).
 split;[exact declared|split].
 - unfold ind_telescope. rw subst_instance_app_ctx /app_context List.rev_app_distr. reflexivity.
 - intros Δ wfΔ. rw firstn_skipn identity.
   apply ctx_inst_of_smash.
   + exact(PCUICWeakeningTyp.weaken_wf_local (Σ:=(Σ.1,md.(ind_universes))) (wfΣ:=wfΣ) _ wfΔ wfparams).
   + rw length_map to_extended_list_k_length /S context_assumptions_smash_context /=. reflexivity.
   + assert(base:subslet (Σ.1,md.(ind_universes)) S (List.rev(to_extended_list S)) S).
     { assert(wfS:wf_local (Σ.1,md.(ind_universes)) ([],,,S)) by (rw app_context_nil_l;exact local).
       pose proof(annotated_subslet_smash (Σ:=(Σ.1,md.(ind_universes)))
         (PCUICContextSelfInstantiation.unfolded_context_substitution_self S)
         (PCUICContextSelfInstantiation.unfolded_context_subslet_self (Σ:=(Σ.1,md.(ind_universes))) (wfΣ:=wfΣ) wfS))as h.
       rw (closed_ctx_lift _ _ _ closedS) in h.
       rw (PCUICConstructorObserver.observer_smash_assumptions (assumption_context_smash_nil _) []) in h.
       rw app_context_nil_l in h. exact h. }
     pose proof(PCUICContextSelfInstantiation.self_instantiation_subslet_lift (Σ:=(Σ.1,md.(ind_universes))) (wfΣ:=wfΣ) wfΔ base)as lifted.
     rw (closed_ctx_lift _ _ _ closedS) in lifted.
     rw -List.map_rev. exact lifted.
Qed.

Lemma nested_original_typed_abstraction_reflect name md body cd raw marker nrec output T
 (block:trans_minductive_body name md=Some raw)
 (count:context_assumptions md.(ind_params)=md.(ind_npars))
 {ind other}(declared:declared_inductive Σ.1 ind md other)(named:ind.(inductive_mind)=name)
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
   _ _ _ typed eq_refl eq_refl formals
   (nested_formal_parameter_instance name md ind other nrec declared named count (typing_wf_local typed)))as [[result [abstracts output_same]]].
 apply sq. exists result. split;[|exact output_same].
 rw (nested_constructor_formal_parameters _ _ _ count).
 exact(nested_typed_abstraction_to_common _ _ _ _ _ _ _ _ abstracts).
Qed.
End Readback.
