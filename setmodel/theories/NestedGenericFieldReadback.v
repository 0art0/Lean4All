(* Distributed under the terms of the MIT license. *)
(** Typed readback of generic constructor inspection. Only the original
    container source is typed; the symbolic copy is handled structurally. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICClosed PCUICCaseInstantiation PCUICGuardSpecification PCUICPositivityReduction.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations TemplateConversionSimulations TemplateConversionEnvironmentModel
 TemplateNestedPositivity TemplateNestedPositivityRawSoundness TemplateNestedPositivityFieldReadback
 TemplateNestedPositivityOpeningReflection TemplateNestedPositivityReductionReflection
 TemplateNestedPositivityAbstractionReflection TemplateNestedPositivityInstantiation TemplateNestedPositivityDeclared TemplateNestedPositivityProperties
 PCUICNestedPositivitySaturation PCUICNestedPositivitySaturationContexts PCUICNestedPositivitySaturationReduction
 PCUICNestedPositivitySaturationAbstraction PCUICNestedPositivityConstructorShape PCUICNestedPositivitySymbolicSignature
 PCUICNestedPositivitySourceTyping PCUICNestedPositivitySelectedMarker PCUICPositivitySkeleton.
From Stdlib Require Import ssreflect ssrbool Lia.
Import TemplateConversionTranslation TemplateConversionEnvironment TemplateConversionSimulation.
Local Open Scope type_scope.
Set Default Goal Selector "!".
From MetaRocq.SafeChecker Require Import TemplateNestedGenericPositivitySoundness.
From MetaRocq.SetModel Require Import NestedUniformInstantiation
 NestedUniformInstantiationTemplate NestedUniformInstantiationInvariants.
Section GenericReadback.
Context {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect}
 {Σ:global_env_ext} (wfΣ:wf Σ) (hInj:forall universes,∥ Property1(Σ.1,universes) ∥)
 (hHeads:forall universes,∥ DeclarativeNeutralInjectivity(Σ.1,universes) ∥)
 (declarations:Ast.Env.global_declarations)
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations).

Lemma nested_generic_field_reflect signature name container body cd rawmd marker nrec raw_output u actual (Γ:context) T s
 (models:nested_signature_models Σ signature)
 (block:trans_minductive_body name container=Some rawmd)
 (parameters:container.(ind_npars)=context_assumptions container.(ind_params))
 (owner_count:signature(mkInd name 0) None=Some(ind_realargs body))
 (marker_missing:signature(mkInd marker 0) None=None)
 (length_actual:#|firstn container.(ind_npars) actual|=#|smash_context [] container.(ind_params)|)
 (bounded:nrec<=container.(ind_npars))
 (actual_saturated:forallb(nested_head_saturated signature) actual)
 (closed_arguments:forallb(closedn #|Γ|) actual)
 (typed:typing (Σ.1,container.(ind_universes)) (smash_context [] container.(ind_params))
   (nested_constructor_source name container body cd) T)
 (original:nested_generic_abstraction declarations (mkInd name 0) (mkInd marker 0) rawmd nrec
   (nested_template_source (mkInd name 0) rawmd
     (trans_constructor_body name 1 #|container.(ind_params)| (abstract_ind_instance container) cd)) raw_output) :
 ∥ ∑ abstracted,
   abstract_nested_constructor Σ (mkInd name 0) (mkInd marker 0) (abstract_ind_instance container) nrec
     (firstn nrec (to_extended_list(smash_context [] container.(ind_params))))
     (smash_context [] container.(ind_params)) (nested_constructor_source name container body cd) abstracted *
   let result := it_mkProd_or_LetIn
     (nested_uniform_context u nrec (firstn container.(ind_npars) actual) container.(ind_params))
     (subst_instance u s)
     (nested_uniform_instance u nrec (firstn container.(ind_npars) actual) abstracted) in
   (trans result=Ast.subst0 (List.rev(firstn rawmd.(Ast.Env.ind_npars) (map trans actual)))
      (subst_instance u raw_output)) *
   closedn #|Γ| result *
   nested_head_saturated (nested_signature_add signature (mkInd marker 0) (ind_realargs body-nrec)) result *
   nested_constructor_telescope (mkInd marker 0) result ∥.
Proof.
 destruct original as [raw_abstracted [original output]]. subst raw_output.
 destruct(nested_translated_block_data _ _ _ block) as [params [universes npars]].
 unfold nested_reduction_abstraction in original. rw universes in original.
 pose proof(template_completed_environment_view wfΣ declarations translated) as view.
 pose proof(nested_template_environment_view_universes Σ container.(ind_universes) declarations view) as source_view.
 destruct(hInj container.(ind_universes)) as [container_injectivity].
 destruct(hHeads container.(ind_universes)) as [container_heads].
 destruct(nested_original_abstraction_raw_reflect (Σ:=(Σ.1,container.(ind_universes)))
   wfΣ container_injectivity container_heads declarations source_view
   name container body cd rawmd (mkInd marker 0) nrec raw_abstracted T block (eq_sym parameters) typed original)
   as [[abstracted [abstraction erased]]].
 have abstraction_here : abstract_nested_constructor Σ (mkInd name 0) (mkInd marker 0)
   (abstract_ind_instance container) nrec
   (firstn nrec (to_extended_list(smash_context [] container.(ind_params))))
   (smash_context [] container.(ind_params)) (nested_constructor_source name container body cd) abstracted.
 { eapply abstract_nested_constructor_red_impl; [|exact abstraction].
   intros Δ a b reduces. destruct Σ as [global universes0].
   exact(nested_positivity_reduction_universes global container.(ind_universes) universes0 Δ a b reduces). }
 pose(target_signature:=nested_signature_add signature (mkInd marker 0) (ind_realargs body-nrec)).
 have extends : nested_signature_extension signature target_signature
   by (apply nested_signature_add_extends; exact marker_missing).
 have source_models : nested_signature_models (Σ.1,container.(ind_universes)) signature by exact models.
 have target_models : nested_signature_models (Σ.1,container.(ind_universes)) target_signature
   by (eapply nested_signature_models_extension; eassumption).
 have source_sat : nested_head_saturated signature (nested_constructor_source name container body cd).
 { exact(env_prop_typing typing_head_saturation (Σ.1,container.(ind_universes)) wfΣ _ _ _ typed signature source_models). }
 have abstracted_sat : nested_head_saturated target_signature abstracted.
 { eapply nested_abstraction_head_saturated; eassumption. }
 have params_sat : test_context (nested_head_saturated target_signature) (smash_context [] container.(ind_params)).
 { exact(env_prop_wf_local typing_head_saturation (Σ.1,container.(ind_universes)) wfΣ _ (typing_wf_local typed) target_signature target_models). }
 have count : #|firstn container.(ind_npars) actual|=context_assumptions container.(ind_params)
   by now rw length_actual smash_context_length.
 have scoped : closedn #|firstn container.(ind_npars) actual| abstracted.
 { eapply nested_constructor_abstraction_closed; [exact abstraction_here|].
   rw length_actual. exact(subject_closed (Σ:=(Σ.1,container.(ind_universes))) (wfΣ:=wfΣ) typed). }
 have context_scope : closedn_ctx 0 (smash_context [] container.(ind_params)).
 { exact(closed_wf_local (Σ:=(Σ.1,container.(ind_universes))) wfΣ (typing_wf_local typed)). }
 have args_scope : forallb (closedn #|Γ|) (firstn nrec (firstn container.(ind_npars) actual))
   by (apply All_forallb,All_firstn,All_firstn; now apply forallb_All).
 have args_sat : forallb (nested_head_saturated target_signature) (firstn nrec (firstn container.(ind_npars) actual)).
 { apply All_forallb,All_firstn,All_firstn. apply forallb_All in actual_saturated.
   eapply All_impl; [exact actual_saturated|].
   intros t sat. exact(nested_head_saturated_extension _ _ extends _ sat). }
 have shape : nested_constructor_telescope (mkInd marker 0) abstracted.
 { eapply nested_constructor_abstraction_telescope; [exact abstraction_here|apply nested_constructor_source_telescope]. }
 have bound : nrec<=#|firstn container.(ind_npars) actual| by (rw count -parameters; exact bounded).
 destruct(nested_uniform_callback_invariants target_signature (mkInd marker 0) u nrec
   (firstn container.(ind_npars) actual) container.(ind_params) s abstracted #|Γ|
   count bound context_scope scoped args_scope params_sat abstracted_sat args_sat shape)
   as [[result_scope result_sat] result_shape].
 apply sq. exists abstracted. split; [exact abstraction_here|].
 repeat split; try assumption.
 rw -(nested_generic_callback_readback rawmd container.(ind_params) nrec u
   (firstn container.(ind_npars) actual) s abstracted params count).
 rw erased -firstn_map npars. reflexivity.
Qed.
End GenericReadback.
