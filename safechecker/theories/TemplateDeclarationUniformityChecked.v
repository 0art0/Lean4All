From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
(* Distributed under the terms of the MIT license. *)
(** Typed readers reflect declaration checking into marker-independent
    uniformity certificates, including every mutual member. SProp proofs
    remain opaque. Reader contracts support pending arities as well as
    completed environments. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICAnnotatedTypingBoundary
 PCUICClosedTyp PCUICAnnotatedSpine PCUICTelescopeWf PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations TemplateConversionTwoContexts
 TemplateConversionSimulations TemplateConversionEnvironmentModel TemplateDirectKernelEnvironment TemplateConversionBackend TemplateConversionSplitTotality TemplateDirectConversionModel
 TemplateNestedPositivityTypedUniform TemplateNestedPositivityTypedAbstractionSpec
 TemplateNestedPositivityTypedAbstraction TemplateNestedPositivityTypedCandidates PartialFixpointGraph TemplateNestedPositivityAbstractionReflection
 PCUICNestedPositivityMarkerRestoration PCUICNestedPositivityTypedAbstraction TemplateDirectPositivityReflection TemplateDirectPositivityReduction
 PCUICPositivityTypedReduction.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Import TemplateConversionTranslation TemplateConversionSimulation TemplateConversionEnvironment
 TemplateConversionTwoContextsReaderTotal.
Local Open Scope type_scope.
Set Default Goal Selector "!".
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICUniformParameters
 PCUICGuardSpecification PCUICTelescopeWf PCUICPositivityDefault PCUICComparisonPositivity PCUICLiftSubst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts
 TemplateConversionFoundations TemplateConversionEnvironmentModel
 TemplateUniformityPrimitives TemplateDeclarationUniformity TemplateDeclarationUniformitySources
 TemplateDeclarationUniformityReflection TemplateDeclarationUniformityReaders TemplateDeclarationUniformityTotal
 TemplateStagedEnvironment TemplateStagedConversion TemplateStagedReduction
 TemplateNestedPositivityInstantiation TemplateNestedPositivityTypedExhaustive
 TemplateNestedPositivityTypedReflection UniformPrefixSelection.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Import TemplateConversionTranslation TemplateConversionEnvironment.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma declaration_uniform_checked_setup (Σ:global_env) declarations kn md raw i body cd
 (prefix:trans_global_decls Σ.(PCUICEnvironment.declarations)=Some declarations)
 (block:trans_minductive_body kn md=Some raw):
 declaration_uniform_constructor declarations (nested_positivity_environment_of Σ) kn raw i
   (trans_constructor_body kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) cd) =
 if Nat.leb md.(ind_npars_rec) md.(ind_npars) then
 let staged:=stage_arities declarations kn (trans_mutual_signature md) in
 p_bind (declaration_uniform_abstraction (staged_completed_view staged)
   (staged_split_run staged (template_universes (arities_env (Σ,md.(ind_universes)) kn md)))
   (mkInd kn i) (mkInd kn i) (abstract_ind_instance md) #|md.(ind_bodies)| md.(ind_npars_rec)
   (trans_local (smash_context [] md.(ind_params)))
   (map Ast.tRel (firstn md.(ind_npars_rec) (List.rev (seq 0 md.(ind_npars)))))
   (trans (uniform_constructor_source kn md i body cd)))
   (fun result=>p_ret(match result with Some _=>true|None=>false end))
 else p_ret false.
Proof.
 destruct(nested_translated_block_data _ _ _ block)as[params[instance count]].
 destruct(declaration_uniform_translated_metadata _ _ _ block)as[recursive_count members].
 assert(universes:raw.(Ast.Env.ind_universes)=md.(ind_universes)).
 { unfold trans_minductive_body in block. destruct(map_option_out _);cbn in block;
   inversion block;reflexivity. }
 unfold declaration_uniform_constructor.
 rw (completed_mutual_signature_trans _ _ _ block) recursive_count count params instance members universes
   nested_typed_parameter_context_trans firstn_map
   (declaration_uniform_source_trans kn md i body cd raw block).
 rw (staged_quot_names_translated _ _ (stage_arities_translation (Σ,md.(ind_universes)) declarations kn md prefix)).
 reflexivity.
Qed.

Section CheckedConstructors.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 (Σ:global_env) declarations kn md raw
 (prefix:trans_global_decls Σ.(PCUICEnvironment.declarations)=Some declarations)
 (block:trans_minductive_body kn md=Some raw)
 (count:context_assumptions md.(ind_params)=md.(ind_npars)).
Let stagedΣ := arities_env (Σ,md.(ind_universes)) kn md.
Context (formed:wf stagedΣ){hretroW:RetroknowledgeWellformed stagedΣ}
 (injectivity:Property1 stagedΣ)(normalization:TypingCertificates.DeepNormalizationIn stagedΣ)
 (comparison:DeclarativeComparisonInjectivity stagedΣ).
Let staged := stage_arities declarations kn (trans_mutual_signature md).
Let translated := stage_arities_translation (Σ,md.(ind_universes)) declarations kn md prefix.
Let run := staged_split_run staged (template_universes stagedΣ).
Let reader := declaration_staged_reader formed injectivity normalization comparison staged translated.
Let view := template_environment_positivity_view (staged_environment_view formed staged translated).
Let variables := firstn md.(ind_npars_rec) (List.rev (seq 0 md.(ind_npars))).

Lemma declaration_checked_constructor_sound i body cd levels
 (checked:on_constructor (lift_typing typing) (Σ,md.(ind_universes)) kn md i body body.(ind_indices) cd levels)
 (execution:declaration_uniform_constructor declarations (nested_positivity_environment_of Σ) kn raw i
   (trans_constructor_body kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) cd) ↦ true):
 ∥constructor_uniform (cumulSpec0 typing) (Σ,md.(ind_universes)) kn md cd.(cstr_type)∥.
Proof.
 rw (declaration_uniform_checked_setup Σ declarations kn md raw i body cd prefix block) in execution.
 destruct(Nat.leb md.(ind_npars_rec) md.(ind_npars));
   [|apply uniform_return_observation in execution;discriminate].
 apply uniform_bind_observation in execution as [[output|][computed returned]];
   [|apply uniform_return_observation in returned;discriminate].
 destruct(declaration_uniform_source_typed _ _ _ _ _ _ _ formed checked)as[T typed].
 pose proof(nested_formal_prefix_typed _ md.(ind_npars_rec)(typing_wf_local typed))as parameters.
 rw smash_context_length /= count in parameters.
 destruct(declaration_uniform_execution_reflect formed injectivity comparison view run reader
   (mkInd kn i)(mkInd kn i)(abstract_ind_instance md)#|md.(ind_bodies)|md.(ind_npars_rec)
   _ variables _ T output typed parameters computed)as[certificate].
 apply sq. exists (it_mkProd_or_LetIn cd.(cstr_args) body.(ind_sort)(cstr_concl kn md i cd)),
   (it_sort_of_prod cd.(cstr_args) body.(ind_sort)). split.
 - constructor. exact(cstr_eq checked).
 - unfold constructor_uniform_source.
   rw (nested_constructor_formal_parameters _ _ _ count). exact certificate.
Qed.

Lemma declaration_checked_constructor_total i body cd levels
 (checked:on_constructor (lift_typing typing) (Σ,md.(ind_universes)) kn md i body body.(ind_indices) cd levels):
 exists answer,declaration_uniform_constructor declarations (nested_positivity_environment_of Σ) kn raw i
   (trans_constructor_body kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) cd) ↦ answer.
Proof.
 rw (declaration_uniform_checked_setup Σ declarations kn md raw i body cd prefix block).
 destruct(Nat.leb md.(ind_npars_rec) md.(ind_npars));[|exists false;apply hasdef_ret].
 destruct(declaration_uniform_source_typed _ _ _ _ _ _ _ formed checked)as[T typed].
 pose proof(nested_formal_prefix_typed _ md.(ind_npars_rec)(typing_wf_local typed))as parameters.
 rw smash_context_length /= count in parameters.
 destruct(declaration_uniform_total formed injectivity normalization comparison view run reader
   (mkInd kn i)(mkInd kn i)(abstract_ind_instance md)#|md.(ind_bodies)|md.(ind_npars_rec)
   _ _ T (map tRel variables) typed parameters)as[result computed].
 exists(match result with Some _=>true|None=>false end).
 eapply hasdef_bind;[|apply hasdef_ret].
 rw map_map in computed. exact computed.
Qed.
End CheckedConstructors.
