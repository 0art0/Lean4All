From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate.
From MetaRocq.PCUIC Require PCUICConversionBoundary.
(* Distributed under the terms of the MIT license. *)
(** Reflect an abstraction computed in a completed declaration table in the
    older staged environment in which its constructor was checked. This retains
    declaration provenance even when completing the owner changes record-eta
    metadata. Only the metadata actually read by positivity is required. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGlobalEnv
 PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICGuardSpecification PCUICNestedPositivity
 PCUICAnnotatedSpine PCUICTelescopeWf.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations
 TemplateConversionEnvironmentModel TemplateDirectPositivityReduction
 TemplateNestedPositivityAbstraction TemplateNestedPositivityAbstractionReflection
 PCUICPositivityStaged PCUICPositivityPreservation PCUICNestedPositivityConstructorPrefix
 PCUICNestedPositivityFreshness TemplateNestedPositivity TemplateNestedPositivityInstantiation
 TemplateNestedPositivityDeclared TemplateDirectKernelEnvironment.
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Import TemplateConversionEnvironment.

Section Views.
Context {cf:checker_flags} {gc:GuardChecker}.
Lemma template_positivity_prefix_view (small full:global_env_ext)
 (valid:wf full) (extension:extends small.1 full.1) declarations
 (view:template_positivity_view full declarations) :
 template_positivity_view small declarations.
Proof.
 constructor.
 - intros kn cb declared. eapply template_positivity_constant; [exact view|].
   eapply weakening_env_declared_constant; eassumption.
 - intros ind md id declared eliminable.
   change(template_completed_inductive_translation full declarations ind md id).
   eapply template_positivity_eliminable; [exact view| |exact eliminable].
   eapply weakening_env_declared_inductive; eassumption.
 - intros ind k md id cd declared.
   change(template_completed_inductive_translation full declarations ind md id).
   eapply template_positivity_constructor; [exact view|].
   eapply weakening_env_declared_constructor; eassumption.
Qed.

Lemma template_positivity_arities_view (Σ:global_env_ext) kn md
 (staged:wf(arities_env Σ kn md)) declarations
 (view:template_positivity_view Σ declarations) :
 template_positivity_view (arities_env Σ kn md) declarations.
Proof.
 constructor.
 - intros name cb declared. apply (template_positivity_constant _ _ view).
   apply declared_constant_from_gen.
   eapply positivity_prefix_constant; [exact(arities_positivity_prefix Σ kn md)|].
   exact(declared_constant_to_gen (wfΣ:=staged) declared).
 - intros ind block body declared eliminable.
   change(template_completed_inductive_translation Σ declarations ind block body).
   eapply template_positivity_eliminable;[exact view| |exact eliminable].
   apply declared_inductive_from_gen. apply lookup_inductive_declared.
   eapply positivity_prefix_eliminable; [exact(arities_positivity_prefix Σ kn md)| |exact eliminable].
   exact(declared_inductive_lookup_gen(declared_inductive_to_gen(wfΣ:=staged)declared)).
 - intros ind k block body cd [declared selected].
   pose proof(declared_inductive_to_gen(wfΣ:=staged)declared)as [found chosen]. cbn in chosen,selected.
   change((if eqb ind.(inductive_mind) kn then Some(InductiveDecl(arities_decl md))
     else lookup_env Σ ind.(inductive_mind))=Some(InductiveDecl block))in found.
   destruct(eqb ind.(inductive_mind) kn).
   + injection found as <-. cbn[arities_decl ind_bodies]in chosen. rw nth_error_map in chosen.
     destruct(nth_error md.(ind_bodies) ind.(inductive_ind))as[b|];[|discriminate].
     injection chosen as <-. cbn[arities_body ind_ctors]in selected. destruct k;discriminate selected.
   + change(template_completed_inductive_translation Σ declarations ind block body).
     apply(template_positivity_constructor _ _ view ind k block body cd).
     split;[|exact selected]. apply declared_inductive_from_gen. now split.
Qed.
End Views.

Lemma nested_missing_prefix_shorter (prefix full:global_env) name declaration
 (extension:strictly_extends_decls prefix full)
 (missing:lookup_env prefix name=None) (found:lookup_env full name=Some declaration):
 #|prefix.(PCUICEnvironment.declarations)| < #|full.(PCUICEnvironment.declarations)|.
Proof.
 destruct extension as[_[newer same]_]. destruct newer as[|first rest].
 - cbn in same. unfold lookup_env in found,missing. rw same missing in found. discriminate.
 - rw same length_app. cbn. lia.
Qed.

Section Reflection.
Context {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect}.
Theorem nested_original_raw_abstraction_reflect (prefix full:global_env_ext)
 name md (valid:wf full) (extension:extends prefix.1 full.1)
 (staged:wf(arities_env prefix name md))
 (injectivity:Property1(arities_env prefix name md))
 (heads:DeclarativeNeutralInjectivity(arities_env prefix name md))
 (normalization:PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn(arities_env prefix name md)) declarations
 (view:template_positivity_view full declarations)
 marker u nrec variables source output Γ t T
 (abstraction:nested_raw_abstraction declarations (mkInd name 0) marker u nrec
   (map Ast.tRel variables) source output)
 (typed:typing(arities_env prefix name md)Γ t T) (erased:trans t=source):
 ∥∑ result, abstract_nested_constructor (arities_env prefix name md)
   (mkInd name 0) marker u nrec (map tRel variables) Γ t result * (trans result=output)∥.
Proof.
 eapply nested_raw_abstraction_reflect;
   [exact staged|exact injectivity|exact heads|exact normalization| |exact abstraction|reflexivity|exact typed|exact erased].
 apply template_positivity_arities_view;[exact staged|].
 exact(template_positivity_prefix_view prefix full valid extension declarations view).
Qed.
End Reflection.

(** Abstraction can introduce its fresh marker, but cannot introduce an
    unrelated name missing from the environment in which the source is typed.
    This includes names exposed by reduction under products and lambdas. *)
Section Provenance.
Context {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect}
 {Σ:global_env_ext} (valid:wf Σ) (injectivity:Property1 Σ)(heads:DeclarativeNeutralInjectivity Σ)
 (normalization:PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ)
 (owner marker:inductive) (u:Instance.t) (nrec:nat)
 (name:kername) (missing:lookup_env Σ name=None)
 (different:name<>marker.(inductive_mind)).
Lemma nested_abstraction_missing_name : forall parameters Γ source output,
 abstract_nested_constructor Σ owner marker u nrec parameters Γ source output ->
 forall T, typing Σ Γ source T -> no_ind_occ name output.
Proof.
 fix provenance 5. intros parameters Γ source output abstraction T typed.
 pose proof(typing_undeclared_inductive_absent name Γ source T valid missing typed)as absent.
 destruct abstraction as [parameters Γ t free
 |parameters Γ args uniform free
 |parameters Γ ind inst args outputs foreign fields
 |parameters Γ na sa sb A B A' B' domain body
 |parameters Γ na sa sb A B b A' b' domain body
 |parameters Γ t next output reduction rest
 |parameters Γ s s' A A' inner].
 - exact absent.
 - cbn in absent|-*. apply andb_and in absent as[_ arguments]. apply andb_and;split.
   + now apply ReflectEq.neqb.
   + now apply forallb_skipn.
 - cbn in absent|-*. apply andb_and in absent as[head _]. apply andb_and;split;[exact head|].
   pose proof(nested_inductive_arguments typed)as arguments.
   clear typed head foreign. revert arguments.
   induction fields as[|a b args outputs child children ih];intro arguments;cbn;[reflexivity|].
   destruct(nested_all_uncons arguments)as[[U typed] tail]. apply andb_and;split.
   + exact(provenance _ _ _ _ child _ typed).
   + exact(ih tail).
 - cbn. apply andb_and;split.
   + exact(provenance _ _ _ _ domain _ (unlift_TypUniv(annotated_prod_decl typed))).
   + exact(provenance _ _ _ _ body _ (inversion_Prod_codom typed)).
 - cbn. apply andb_and;split.
   + exact(provenance _ _ _ _ domain _ (unlift_TypUniv(nested_lambda_inputs typed).1)).
   + exact(provenance _ _ _ _ body _ (nested_lambda_inputs typed).2).
 - exact(provenance _ _ _ _ rest _
     (positivity_reduction_typing valid injectivity heads normalization _ _ _ reduction _ typed)).
 - cbn. exact(provenance _ _ _ _ inner _ (PCUICConversionBoundary.inversion_tUp typed).1).
Qed.
End Provenance.

Section DeclaredProvenance.
Context {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect}
 {Σ:global_env_ext} (valid:wf Σ) (assumptions:direct_kernel_assumptions)
 declarations (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations).

(** The prefix and witness here are derived from the checked declaration and
    the actual raw abstraction, rather than required from the caller. *)
Theorem nested_declared_raw_abstraction_prefix name md body cd c raw marker nrec output
 (declared:declared_constructor Σ (mkInd name 0,c) md body cd)
 (block:trans_minductive_body name md=Some raw)
 (abstraction:nested_raw_abstraction declarations (mkInd name 0) marker (abstract_ind_instance md) nrec
   (firstn nrec(map Ast.tRel(List.rev(seq 0 raw.(Ast.Env.ind_npars)))))
   (nested_template_source(mkInd name 0)raw
     (trans_constructor_body name 1 #|md.(ind_params)|(abstract_ind_instance md)cd))output):
 ∥∑ prefix:global_env,
 wf_ext(prefix,md.(ind_universes)) *
 ((lookup_env prefix name=None) * (strictly_extends_decls prefix Σ.1 *
 (wf(arities_env(prefix,md.(ind_universes))name md) *
 (∑ T result,
 typing(arities_env(prefix,md.(ind_universes))name md)
   (smash_context [] md.(ind_params))(nested_constructor_source name md body cd)T *
 (abstract_nested_constructor(arities_env(prefix,md.(ind_universes))name md)
   (mkInd name 0)marker(abstract_ind_instance md)nrec
   (firstn nrec(to_extended_list(smash_context [] md.(ind_params))))
   (smash_context [] md.(ind_params))(nested_constructor_source name md body cd)result *
 (trans result=output))))))∥.
Proof.
 destruct(nested_declared_constructor_sources_prefix Σ.1 name md body valid (proj1 declared))
   as[prefix[prefix_valid[fresh[extension[staged sources]]]]].
 destruct(All_nth_error _ _ _ _ _ sources (proj2 declared))as[T typed].
 destruct(kernel_injectivity assumptions(arities_env(prefix,md.(ind_universes))name md)staged)
   as[injectivity].
 destruct(kernel_comparison assumptions(arities_env(prefix,md.(ind_universes))name md)staged) as[comparison].
 destruct(kernel_normalization assumptions(arities_env(prefix,md.(ind_universes))name md)staged) as[normalization].
 destruct(on_declared_constructor(wfΣ:=valid)declared)as[[formed _]_].
 pose proof(template_completed_environment_view valid declarations translated)as view.
 destruct(nested_translated_block_data _ _ _ block)as[_[_ npars]].
 rw (nested_constructor_source_trans name md body cd raw block) npars firstn_map in abstraction.
 destruct(nested_original_raw_abstraction_reflect (prefix,md.(ind_universes)) Σ name md valid
   (strictly_extends_decls_extends_subrel _ _ extension) staged injectivity (comparison_neutral_injectivity comparison) normalization declarations view
   marker(abstract_ind_instance md)nrec(firstn nrec(List.rev(seq 0 md.(ind_npars))))
   _ output _ _ T abstraction typed eq_refl)as[[result[witness erased]]].
 apply sq. exists prefix. split;[exact prefix_valid|]. split;[exact fresh|].
 split;[exact extension|]. split;[exact staged|]. exists T,result. split;[exact typed|].
 split;[|exact erased]. rw(nested_constructor_formal_parameters _ _ _ (onNpars formed)). exact witness.
Qed.

(** Thus a constructor opening can introduce only names from an older checked
    prefix and its fresh symbolic marker. The owner's name is removed as well.
    Containers brought in by actual parameters are intentionally not covered:
    their descent is the remaining part of the opening-termination argument. *)
Corollary nested_declared_raw_abstraction_provenance name md body cd c raw marker nrec output
 (declared:declared_constructor Σ (mkInd name 0,c) md body cd)
 (block:trans_minductive_body name md=Some raw)
 (abstraction:nested_raw_abstraction declarations (mkInd name 0) marker (abstract_ind_instance md) nrec
   (firstn nrec(map Ast.tRel(List.rev(seq 0 raw.(Ast.Env.ind_npars)))))
   (nested_template_source(mkInd name 0)raw
     (trans_constructor_body name 1 #|md.(ind_params)|(abstract_ind_instance md)cd))output):
 ∥∑ prefix:global_env,
 wf_ext(prefix,md.(ind_universes)) * ((lookup_env prefix name=None) *
 (strictly_extends_decls prefix Σ.1 *
 ((#|prefix.(PCUICEnvironment.declarations)| < #|Σ.1.(PCUICEnvironment.declarations)|) *
 (forall other, lookup_env prefix other=None -> other<>marker.(inductive_mind) ->
 template_no_ind_occ other output))))∥.
Proof.
 destruct(nested_declared_raw_abstraction_prefix name md body cd c raw marker nrec output
   declared block abstraction)as[[prefix[prefix_valid[fresh[extension[staged[T[result[typed[witness erased]]]]]]]]]].
 destruct(kernel_injectivity assumptions(arities_env(prefix,md.(ind_universes))name md)staged)
   as[injectivity].
 destruct(kernel_comparison assumptions(arities_env(prefix,md.(ind_universes))name md)staged) as[comparison].
 destruct(kernel_normalization assumptions(arities_env(prefix,md.(ind_universes))name md)staged) as[normalization].
 apply sq. exists prefix. split;[exact prefix_valid|]. split;[exact fresh|]. split;[exact extension|].
 split.
 - eapply nested_missing_prefix_shorter;[exact extension|exact fresh|].
   exact(proj1(declared_inductive_to_gen(wfΣ:=valid)(proj1 declared))).
 - intros other missing different. destruct(eqb_specT other name)as[same|unequal].
   + subst other. eapply (nested_raw_abstraction_absent declarations (mkInd name 0) marker);[|exact abstraction]. cbn. congruence.
   + assert(absent:lookup_env(arities_env(prefix,md.(ind_universes))name md)other=None).
     { change((if eqb other name then Some(InductiveDecl(arities_decl md)) else lookup_env prefix other)=None).
       destruct(eqb_specT other name);[contradiction|exact missing]. }
     rw -erased no_ind_occ_trans.
     exact(nested_abstraction_missing_name staged injectivity (comparison_neutral_injectivity comparison) normalization _ _ _ _ other absent different
       _ _ _ _ witness _ typed).
Qed.

(** After instantiation, additional names can come from the actual parameters.
    This is an occurrence bound at the opening itself, not a claim that raw
    parameter syntax bounds all names subsequently exposed by reduction. *)
Corollary nested_declared_raw_instance_provenance name md body cd c raw marker nrec output
 (declared:declared_constructor Σ (mkInd name 0,c) md body cd)
 (block:trans_minductive_body name md=Some raw)
 (abstraction:nested_raw_abstraction declarations (mkInd name 0) marker (abstract_ind_instance md) nrec
   (firstn nrec(map Ast.tRel(List.rev(seq 0 raw.(Ast.Env.ind_npars)))))
   (nested_template_source(mkInd name 0)raw
     (trans_constructor_body name 1 #|md.(ind_params)|(abstract_ind_instance md)cd))output):
 ∥∑ prefix:global_env,
 wf_ext(prefix,md.(ind_universes)) * ((lookup_env prefix name=None) *
 (strictly_extends_decls prefix Σ.1 *
 ((#|prefix.(PCUICEnvironment.declarations)| < #|Σ.1.(PCUICEnvironment.declarations)|) *
 (forall u actual other, lookup_env prefix other=None -> other<>marker.(inductive_mind) ->
 forallb(no_ind_occ other)actual ->
 template_no_ind_occ other
   (Ast.subst0(List.rev(map trans actual))(subst_instance u output))))))∥.
Proof.
 destruct(nested_declared_raw_abstraction_provenance name md body cd c raw marker nrec output
   declared block abstraction)as[[prefix[prefix_valid[fresh[extension[shorter provenance]]]]]].
 destruct(nested_declared_raw_abstraction_prefix name md body cd c raw marker nrec output
   declared block abstraction)as[[original[original_valid[original_fresh[original_extension[staged[T[result[typed[witness erased]]]]]]]]]].
 apply sq. exists prefix. split;[exact prefix_valid|]. split;[exact fresh|]. split;[exact extension|].
 split;[exact shorter|]. intros u actual other missing different parameters.
 pose proof(provenance other missing different)as absent.
 rw -erased -nested_constructor_instance_trans no_ind_occ_trans.
 unfold nested_constructor_instance. apply no_ind_occ_subst.
 - now rw forallb_rev.
 - rw no_ind_occ_subst_instance. now rw -no_ind_occ_trans erased.
Qed.

End DeclaredProvenance.
