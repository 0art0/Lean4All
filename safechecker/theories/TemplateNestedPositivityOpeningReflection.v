(* Distributed under the terms of the MIT license. *)
(** Reflect recursive/foreign heads and selected-marker freshness from raw
    guards and structural signatures. No typing of symbolic fields is used. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGlobalEnv.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations
 TemplateDirectPositivity TemplateNestedPositivity TemplateNestedPositivityRawSoundness
 PCUICNestedPositivitySaturation PCUICNestedPositivitySymbolicSignature PCUICNestedPositivitySourceTyping
 TemplateNestedPositivityReductionReflection TemplateNestedPositivityFieldReadback
 TemplateNestedPositivitySaturation TemplateNestedPositivityInstantiation TemplateNestedPositivityFreshReflection TemplateConversionSimulations.
From Stdlib Require Import ssreflect ssrbool Lia.
Import TemplateConversionTranslation TemplateConversionEnvironment TemplateConversionSimulation.
Local Open Scope type_scope.
Lemma nested_recursive_field_readback Σ kn md heads signature t ind u args
 (valid:nested_symbolic_signature Σ kn md heads signature)
 (saturated:nested_head_saturated signature t)
 (decomposed:AstUtils.decompose_app(trans t)=(Ast.tInd ind u,args))
 (accepted:direct_positive_occurrence kn (abstract_ind_instance md) (map ind_realargs md.(ind_bodies)) (trans t)) :
 ∑ body actual, mdecl_at_i kn md body ind * (u=abstract_ind_instance md) *
   (source_surface_core t=tInd ind u actual) * (map trans actual=args).
Proof.
 unfold direct_positive_occurrence in accepted. rw decomposed in accepted.
 apply andb_and in accepted as [before after]. apply andb_and in before as [owner instance].
 apply eqb_eq in owner,instance. rw nth_error_map in after.
 destruct(nth_error md.(ind_bodies) ind.(inductive_ind)) as [body|] eqn:chosen; [|discriminate].
 cbn in after. apply andb_and in after as [count absent]. apply Nat.eqb_eq in count.
 assert (head:signature ind None=Some(ind_realargs body)).
 { destruct ind as [name idx]; cbn in owner,chosen |- *. subst name.
   exact(nested_symbolic_current valid idx body chosen). }
 destruct(nested_saturated_inductive_readback signature t ind u args (ind_realargs body)
   saturated head count decomposed) as [actual [same erased]].
 exists body,actual. repeat split; assumption.
Qed.
Section Foreign.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:PCUICGuardSpecification.GuardCheckerCorrect} {Σ:global_env_ext} (wfΣ:wf Σ)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations).
Lemma nested_foreign_field_readback signature (models:nested_signature_models Σ signature)
 kn depth t ind u args rawmd rawbody
 (saturated:nested_head_saturated signature t)
 (decomposed:AstUtils.decompose_app(trans t)=(Ast.tInd ind u,args))
 (lookup:template_inductive declarations ind=Some(rawmd,rawbody))
 (opened:nested_raw_open_valid kn depth ind u args rawmd rawbody) :
 ∑ container body actual, declared_inductive Σ ind container body *
   (trans_minductive_body ind.(inductive_mind) container=Some rawmd) *
   (trans_one_ind_body ind.(inductive_mind) #|container.(ind_bodies)| #|container.(ind_params)|
     (abstract_ind_instance container) body=Some rawbody) *
   (source_surface_core t=tInd ind u actual) * (map trans actual=args).
Proof.
 destruct(nested_inductive_lookup_reflect translated _ _ _ lookup) as [container [body [[declared block] erased]]].
 destruct(nested_translated_block_data _ _ _ block) as [_ [_ npars]].
 unfold nested_raw_open_valid in opened. cbn zeta in opened.
 apply andb_and in opened as [opened closed]. apply andb_and in opened as [opened absent].
 apply andb_and in opened as [opened independent]. apply andb_and in opened as [opened count].
 apply Nat.eqb_eq in count.
 rw npars (template_translated_indices _ _ _ _ _ _ erased) trans_context_assumptions in count.
 assert(size:#|args|=ind_realargs body).
 { rw(nested_declared_inductive_arity (wfΣ:=wfΣ) _ _ _ _ declared)
     -(declared_minductive_ind_npars (wfΣ:=wfΣ) (proj1 declared)). exact count. }
 assert(head:signature ind None=Some(ind_realargs body)).
 { exact(nested_declared_signature_count wfΣ signature models ind container body declared). }
 destruct(nested_saturated_inductive_readback signature t ind u args (ind_realargs body)
   saturated head size decomposed) as [actual [same arguments]].
 exists container,body,actual. repeat first [assumption|split].
Qed.
Lemma nested_selected_fresh_readback kn selected heads actual sources
 (fresh:nested_template_freshb declarations kn selected heads (map trans actual) sources) :
 (lookup_env Σ selected=None) * (selected<>kn) *
 All(fun h:nesting_head=>selected<>h.1.(inductive_mind)) heads * All(no_ind_occ selected) actual.
Proof.
 unfold nested_template_freshb in fresh.
 apply andb_and in fresh as [fresh _]. apply andb_and in fresh as [fresh actuals].
 apply andb_and in fresh as [fresh active]. apply andb_and in fresh as [missing different].
 assert(found:template_lookup declarations selected=None).
 { destruct(template_lookup declarations selected); [discriminate|reflexivity]. }
 assert(original:lookup_env Σ selected=None).
 { eapply nested_translated_fresh; eassumption. }
 assert(current:selected<>kn) by now apply ReflectEq.neqb.
 repeat split; try assumption.
 - apply forallb_All in active. eapply All_impl; [exact active|].
   intros head apart. now apply ReflectEq.neqb.
 - apply forallb_All in actuals. apply All_map_inv in actuals.
   eapply All_impl; [exact actuals|]. intros arg absent. now rw no_ind_occ_trans in absent.
Qed.
End Foreign.
