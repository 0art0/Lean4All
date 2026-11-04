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
 TemplateConversionSimulations TemplateConversionEnvironmentModel TemplateDirectKernelCore TemplateConversionBackend TemplateConversionSplitTotality TemplateDirectConversionModel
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
 TemplateDeclarationUniformityEnvironment
 TemplateStagedEnvironment TemplateStagedConversion TemplateStagedReduction
 TemplateNestedPositivityInstantiation TemplateNestedPositivityTypedExhaustive
 TemplateNestedPositivityTypedReflection UniformPrefixSelection.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Import TemplateConversionTranslation TemplateConversionEnvironment.
Set Default Goal Selector "!".
Local Open Scope type_scope.

From MetaRocq.PCUIC Require Import PCUICUniformDeclaration.
From MetaRocq.SafeChecker Require Import TemplateDeclarationUniformityChecked.

Lemma declaration_uniform_translation_cons kn declaration prefix raw
 (translated:trans_global_decls ((kn,declaration)::prefix)=Some raw):
 exists current earlier,raw=(kn,current)::earlier /\
 trans_global_decl kn declaration=Some current /\ trans_global_decls prefix=Some earlier.
Proof.
 cbn[trans_global_decls map_option_out List.map fst snd] in translated.
 fold(trans_global_decls prefix)in translated.
 destruct(trans_global_decl kn declaration)as[current|]eqn:one;
 destruct(trans_global_decls prefix)as[earlier|]eqn:rest;
 cbn in translated;try discriminate.
 inversion translated;subst. exists current,earlier. repeat split;assumption.
Qed.

Section Environments.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 (assumptions:direct_kernel_assumptions).

Lemma declaration_uniform_checked_environment univs retro declarations
 (universes:on_global_univs univs)
 (checked:on_global_decls (lift_typing typing) univs retro declarations):
 forall raw,trans_global_decls declarations=Some raw ->
 retroknowledge_wellformed_env(mk_global_env univs declarations retro) ->
 (exists answer,declaration_uniform_environment
   (nested_positivity_environment_of(mk_global_env univs declarations retro)) raw ↦ answer) /\
 (declaration_uniform_environment
   (nested_positivity_environment_of(mk_global_env univs declarations retro)) raw ↦ true ->
  uniform_declaration_certificates univs retro declarations).
Proof.
 induction checked as[|prefix kn declaration checked ih step];intros raw translated retro_checked.
 - cbn in translated. inversion translated;subst. split.
   + exists true. apply hasdef_ret.
   + intro execution. exact I.
 - destruct(declaration_uniform_translation_cons _ _ _ _ translated)
     as[current[earlier[-> [one rest]]]].
   assert(retro_prefix:retroknowledge_wellformed_env(mk_global_env univs prefix retro)).
   { intros tag c cd registered declared.
     exact(retro_checked tag c cd registered (or_intror declared)). }
   destruct(ih earlier rest retro_prefix)as[earlier_total earlier_sound].
   assert(current_total:exists answer,
     (match current with Ast.Env.ConstantDecl _=>p_ret true|
      Ast.Env.InductiveDecl rawmd=>declaration_uniform_block earlier
       (nested_positivity_environment_of(mk_global_env univs prefix retro)) kn rawmd end) ↦ answer).
   { destruct declaration as[constant|md].
     - cbn in one. inversion one;subst. exists true. apply hasdef_ret.
     - cbn in one. destruct(trans_minductive_body kn md)as[rawmd|]eqn:block;
         cbn in one;inversion one;subst.
       destruct step as[fresh udecl valid typed].
       assert(formed:wf(arities_env(mk_global_env univs prefix retro,md.(ind_universes))kn md)).
       { eapply wf_arities_env;eassumption. }
       pose proof(retroknowledge_wellformed_of_env
         (mk_global_env univs prefix retro,md.(ind_universes))retro_prefix)as prefix_retro.
       destruct(kernel_injectivity assumptions _ formed)as[injective],
         (kernel_normalization assumptions _ formed)as[normalization],
         (kernel_comparison assumptions _ formed)as[comparison].
       eapply declaration_checked_block_total;try eassumption.
       all: first [exact(onNpars typed) | apply retroknowledge_wellformed_arities_env; exact prefix_retro]. }
   split.
   + destruct earlier_total as[[|] before].
     * destruct current_total as[answer current_run]. exists answer.
       eapply hasdef_bind;[exact before|exact current_run].
     * exists false. eapply hasdef_bind;[exact before|apply hasdef_ret].
   + intro execution. apply uniform_bind_observation in execution as[[|][before current_run]];
       [|apply uniform_return_observation in current_run;discriminate].
     split;[exact(earlier_sound before)|].
     destruct declaration as[constant|md];[exact I|].
     cbn in one. destruct(trans_minductive_body kn md)as[rawmd|]eqn:block;
       cbn in one;inversion one;subst.
     destruct step as[fresh udecl valid typed].
     assert(formed:wf(arities_env(mk_global_env univs prefix retro,md.(ind_universes))kn md)).
     { eapply wf_arities_env;eassumption. }
     pose proof(retroknowledge_wellformed_of_env
       (mk_global_env univs prefix retro,md.(ind_universes))retro_prefix)as prefix_retro.
     destruct(kernel_injectivity assumptions _ formed)as[injective],
       (kernel_normalization assumptions _ formed)as[normalization],
       (kernel_comparison assumptions _ formed)as[comparison].
     eapply declaration_checked_block_sound;try eassumption.
     all: first [exact(onNpars typed) | apply retroknowledge_wellformed_arities_env; exact prefix_retro].
Qed.
Lemma declaration_uniform_validation Σ raw (checked:wf Σ)
 (translated:trans_global_env Σ=Some raw)
 (retro_checked:retroknowledge_wellformed_env Σ):
 (exists answer,validate_declaration_uniformity raw ↦ answer) /\
 (forall result,validate_declaration_uniformity raw ↦ Some result ->
   result=raw /\ ∥@wf (uniform_comparison_positivity_criterion(cumulSpec0 typing)) cf gc Σ∥).
Proof.
 destruct Σ as[univs declarations retro].
 change(option_map (fun raws=>Ast.Env.mk_global_env univs raws retro)
   (trans_global_decls declarations)=Some raw)in translated.
 destruct(trans_global_decls declarations)as[raws|]eqn:decls;
   cbn in translated;try discriminate;inversion translated;subst.
 destruct checked as[[valid]wellformed].
 destruct(declaration_uniform_checked_environment _ _ _ valid wellformed _ decls retro_checked)
   as[total sound]. split.
 - destruct total as[[|]computed].
   + exists(Some(Ast.Env.mk_global_env univs raws retro)).
     eapply hasdef_bind;[exact computed|apply hasdef_ret].
   + exists None. eapply hasdef_bind;[exact computed|apply hasdef_ret].
 - intros result execution. apply uniform_bind_observation in execution as[[|][computed returned]];
     apply uniform_return_observation in returned;[|discriminate].
   injection returned as <-. split;[reflexivity|].
   apply uniform_global_environment;[split;[constructor;exact valid|exact wellformed]|exact(sound computed)].
Qed.

Lemma declaration_uniform_wrapper_domain check
 (sound:forall raw,check ↦ Some raw ->
  ∥∑ Σ,(wf Σ*(trans_global_env Σ=Some raw))*retroknowledge_wellformed_env Σ∥):
 defined check -> defined(with_declaration_uniformity check).
Proof.
 intro domain. pose proof(proj2(hasdef_equiv _ _ domain) eq_refl)as execution.
 destruct(value check domain)as[raw|]eqn:result.
 - destruct(sound raw execution)as[[Σ[[checked translated]retro]]].
   destruct(declaration_uniform_validation _ _ checked translated retro)as[[answer computed]facts].
   assert(finished:with_declaration_uniformity check ↦ answer).
   { eapply hasdef_bind;[exact execution|exact computed]. } exact(proj1 finished).
 - assert(finished:with_declaration_uniformity check ↦ None).
   { eapply hasdef_bind;[exact execution|apply hasdef_ret]. } exact(proj1 finished).
Qed.
End Environments.
