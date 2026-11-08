From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
(* Distributed under the terms of the MIT license. *)
(** Both abstraction helpers terminate on original declared constructor fields,
    including every prefix tried by the exhaustive checker. The only remaining
    recursive obligation of a field search is inspection of its instantiated
    candidates; this module does not assume those inspections terminate. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivity
 TemplateNestedPositivityTypedHelpersTotal TemplateNestedPositivityTypedReflection
 TemplateNestedPositivityTypedAbstraction TemplateNestedPositivityTypedCandidates
 TemplateNestedPositivityTypedExhaustive TemplateNestedPositivityTypedRawSoundness
 PartialFixpointGraph TemplateNestedPositivityFieldReadback
 TemplateNestedPositivityInstantiation PCUICNestedPositivitySourceTyping
 TemplateConversionFoundations TemplateConversionTwoContexts TemplateConversion
 TemplateDirectKernelEnvironment TemplateNestedPositivityTypedFieldReadback.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Import TemplateConversionTranslation.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Declared.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(valid:wf Σ){hretroW:RetroknowledgeWellformed Σ}(kernel:direct_kernel_assumptions)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations).
Lemma nested_original_typed_helpers_total name md body cd raw marker nrec T
 (block:trans_minductive_body name md=Some raw)
 (count:context_assumptions md.(ind_params)=md.(ind_npars))
 {ind other}(declared:declared_inductive Σ.1 ind md other)(named:ind.(inductive_mind)=name)
 (typed:typing (Σ.1,md.(ind_universes))(smash_context [] md.(ind_params))
   (nested_constructor_source name md body cd)T):
 let run:=nested_typed_container_reader declarations(nested_positivity_environment_of Σ.1)raw in
 let Γ:=nested_typed_parameter_context raw.(Ast.Env.ind_params)in
 let ps:=firstn nrec(map Ast.tRel(List.rev(seq 0 raw.(Ast.Env.ind_npars))))in
 let source:=nested_template_source(mkInd name 0)raw
   (trans_constructor_body name 1 #|md.(ind_params)|(abstract_ind_instance md)cd)in
 (exists result,nested_typed_abstraction declarations run(mkInd name 0)marker
   (nested_template_instance raw)nrec Γ ps source ↦ result)/\
 (exists results,nested_typed_candidates declarations run(mkInd name 0)marker
   (nested_template_instance raw)nrec Γ ps source ↦ results).
Proof.
 cbn zeta.
 destruct(nested_translated_block_data _ _ _ block)as[params[instance npars]].
 assert(universes:raw.(Ast.Env.ind_universes)=md.(ind_universes)).
 { unfold trans_minductive_body in block. destruct(map_option_out _)as[bodies|];cbn in block;
   inversion block;reflexivity. }
 rw (nested_typed_container_reader_environment declarations Σ.1 raw translated)universes params
   nested_typed_parameter_context_trans instance
   (nested_constructor_source_trans name md body cd raw block)npars firstn_map.
 replace(map Ast.tRel(firstn nrec(List.rev(seq 0 md.(ind_npars)))))with
   (map trans(map tRel(firstn nrec(List.rev(seq 0 md.(ind_npars))))))by(now rw map_map).
 change((exists result,nested_typed_abstraction declarations
   (template_split_run declarations(template_universes(Σ.1,md.(ind_universes))))
   (mkInd name 0)marker(abstract_ind_instance md)nrec
   (trans_local(smash_context [] md.(ind_params)))
   (map trans(map tRel(firstn nrec(List.rev(seq 0 md.(ind_npars))))))
   (trans(nested_constructor_source name md body cd)) ↦ result)/\
   (exists results,nested_typed_candidates declarations
   (template_split_run declarations(template_universes(Σ.1,md.(ind_universes))))
   (mkInd name 0)marker(abstract_ind_instance md)nrec
   (trans_local(smash_context [] md.(ind_params)))
   (map trans(map tRel(firstn nrec(List.rev(seq 0 md.(ind_npars))))))
   (trans(nested_constructor_source name md body cd)) ↦ results)).
 eapply(nested_kernel_helpers_total (Σ:=(Σ.1,md.(ind_universes))) (hretroW:=hretroW)valid kernel translated);
   [exact typed| |].
 - pose proof(nested_formal_prefix_typed _ nrec(typing_wf_local typed))as ready.
   rw smash_context_length /= count in ready. exact ready.
 - exact(TemplateNestedPositivityTypedFieldReadback.nested_formal_parameter_instance valid
     name md ind other nrec declared named count(typing_wf_local typed)).
Qed.
Theorem nested_declared_typed_helpers_total name md body cd c raw marker nrec
 (declared:declared_constructor Σ(mkInd name 0,c)md body cd)
 (block:trans_minductive_body name md=Some raw)
 (count:context_assumptions md.(ind_params)=md.(ind_npars)):
 let run:=nested_typed_container_reader declarations(nested_positivity_environment_of Σ.1)raw in
 let Γ:=nested_typed_parameter_context raw.(Ast.Env.ind_params)in
 let ps:=firstn nrec(map Ast.tRel(List.rev(seq 0 raw.(Ast.Env.ind_npars))))in
 let source:=nested_template_source(mkInd name 0)raw
   (trans_constructor_body name 1 #|md.(ind_params)|(abstract_ind_instance md)cd)in
 defined(nested_typed_abstraction declarations run(mkInd name 0)marker
   (nested_template_instance raw)nrec Γ ps source)/\
 defined(nested_typed_candidates declarations run(mkInd name 0)marker
   (nested_template_instance raw)nrec Γ ps source).
Proof.
 destruct(nested_declared_constructor_source_typed(wfΣ:=valid)name md body cd c declared)as[T typed].
 destruct(nested_original_typed_helpers_total _ _ _ _ _ marker nrec _ block count(proj1 declared)eq_refl typed)
   as[[result[first checked]][results[second enumerated]]].
 split;assumption.
Qed.

Theorem nested_declared_typed_search_total
 (worker:forall q,orec nested_template_request nested_template_response(nested_template_response q))name md body cd c raw marker nrec
 (check:Ast.term->orec nested_template_request nested_template_response bool)
 (declared:declared_constructor Σ(mkInd name 0,c)md body cd)
 (block:trans_minductive_body name md=Some raw)
 (count:context_assumptions md.(ind_params)=md.(ind_npars))
 (fields:forall output,nested_typed_constructor_abstraction declarations(nested_positivity_environment_of Σ.1)
   (mkInd name 0)marker raw nrec
   (nested_template_source(mkInd name 0)raw
     (trans_constructor_body name 1 #|md.(ind_params)|(abstract_ind_instance md)cd))output->
   exists accepted,orec_returns worker(check output)accepted):
 exists accepted,orec_returns worker
   (nested_typed_constructor_search declarations(nested_positivity_environment_of Σ.1)(mkInd name 0)marker raw nrec
     (firstn nrec(map Ast.tRel(List.rev(seq 0 raw.(Ast.Env.ind_npars)))))
     (nested_template_source(mkInd name 0)raw
       (trans_constructor_body name 1 #|md.(ind_params)|(abstract_ind_instance md)cd))check)accepted.
Proof.
 destruct(nested_declared_constructor_source_typed(wfΣ:=valid)name md body cd c declared)as[T typed].
 destruct(nested_original_typed_helpers_total _ _ _ _ _ marker nrec _ block count(proj1 declared)eq_refl typed)
   as[preferred enumerated].
 unfold nested_typed_constructor_search. eapply nested_typed_candidate_preferred_total;
   [exact preferred|exact enumerated|exact fields].
Qed.
End Declared.
