(* Distributed under the terms of the MIT license. *)
(** Soundness of accepted nested-inductive declaration checking under the
    existing checker resources. No additional normalization premise is used. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree PCUICAst PCUICTyping PCUICGuardSpecification PCUICGlobalEnv PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateVariance.
From MetaRocq.SafeChecker Require Import TemplateNestedInductiveTyping TemplateNestedInductiveCheck
 TemplateDirectInductiveAssembly TemplateDirectInductiveCorrectness TemplateDirectInductiveTyping
 TemplateDirectInductiveCheck TemplateStagedEnvironment TemplateDirectArityCheck TemplateDirectEnvCheck
 TemplateDirectCheck TemplateDirectCheckRecursive TemplateDirectCheckAcceptanceHelpers
 TemplateNestedPositivity TemplateDirectConversionModel.
From MetaRocq.SafeChecker Require Import TemplateDirectKernelEnvironment TemplateNestedPositivityLinks.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma nested_inductive_bodies_length positivity ds prefix_constraints levels constraints valid_sort guard kn signature rawmd i bodies raws checked :
 nested_inductive_bodies positivity ds prefix_constraints levels constraints valid_sort guard kn signature rawmd i bodies raws ↦ Some checked ->
 #|bodies|=#|raws|.
Proof.
 induction bodies as [|body bodies ih] in i,raws,checked |- *; destruct raws as [|raw raws];
   cbn[nested_inductive_bodies]; intro execution.
 - reflexivity.
 - destruct execution as [domain impossible]. discriminate(impossible domain).
 - destruct execution as [domain impossible]. discriminate(impossible domain).
 - apply nested_direct_bind_some_inv in execution as [head [first rest]].
   apply nested_direct_bind_some_inv in rest as [tail [executed returned]].
   cbn. f_equal. exact(ih (S i) raws tail executed).
Qed.
Lemma nested_staged_completed_prefix decls kn signature :
 direct_freshb kn decls=true -> staged_completed_view(stage_arities decls kn signature)=decls.
Proof.
 intro fresh. unfold stage_arities. cbn[staged_completed_view]. rw staged_completed_view_completed.
 unfold direct_freshb in fresh.
 induction decls as [|[name decl] decls ih]; cbn in fresh |- *; [reflexivity|].
 apply andb_and in fresh as [different fresh].
 destruct(eqb_spec kn name) as [same|other].
 - subst name. rw eqb_refl in different. discriminate.
 - cbn. now rw ih.
Qed.

Theorem nested_inductive_sound {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:GuardCheckerCorrect} guard
 (resources:direct_inductive_resources guard) positivity (psound:nested_positivity_sound positivity) (Σ:global_env_ext) {hretroW : RetroknowledgeWellformed Σ} decls
 (wfΣ:wf Σ) (translated:trans_global_decls Σ.1.(declarations)=Some decls)
 kn raw checked (own:raw.(Ast.Env.ind_universes)=Σ.2)
 (execution:nested_inductive use_sprop guard positivity (direct_raw_ext Σ decls) kn raw ↦ Some checked) :
 ∥ ∑ source,on_inductive (lift_typing typing) Σ kn source *
   (trans_minductive_body kn source=Some checked) * (source.(ind_universes)=Σ.2) ∥.
Proof.
 assert (kernel : direct_kernel_assumptions).
 { destruct resources as [injectivity normalization comparison guarded].
   exact {| kernel_injectivity := injectivity; kernel_normalization := normalization;
     kernel_comparison := comparison |}. }
 destruct resources as [injectivity normalization comparison guarded].
 destruct(injectivity Σ wfΣ) as [hInj],(normalization Σ wfΣ) as [hNorm],(comparison Σ wfΣ) as [hComparison].
 pose proof(prefix:=staged_translation_completed _ _ translated).
 destruct(guarded Σ _ wfΣ prefix) as [guardPrefix].
 unfold nested_inductive,direct_raw_ext,direct_prefix in execution.
  cbv zeta in execution.
 cbn in execution.
 unfold direct_arities_worker, direct_prepared_arities_worker in execution. rw direct_arities_with_prepared_universes in execution. rw own in execution.
 apply nested_direct_bind_some_inv in execution as [signature [arities rest]].
 apply nested_direct_bind_some_inv in rest as [bodies [checkedBodies returned]].
 rw nested_prepared_inductive_bodies_prepare in checkedBodies.
 destruct returned as [domain finished]. specialize(finished domain).
 destruct(template_variance_okb(direct_finished_block signature bodies)) eqn:variance;
   cbn in finished; [injection finished as <-|discriminate finished].
 assert(rawFresh:direct_freshb kn decls=true).
 { unfold direct_arities, direct_arities_with_universe_check in arities. destruct(direct_freshb kn decls); [reflexivity|].
   destruct arities as [arity_domain impossible]. discriminate(impossible arity_domain). }
 assert(fresh:lookup_env Σ kn=None).
 { apply fresh_global_iff_lookup_global_None. exact(proj1(direct_freshb_spec _ _ _ translated) rawFresh). }
 destruct(direct_arities_correct wfΣ hInj (comparison_neutral_injectivity hComparison) hNorm hComparison translated
   (direct_sortb use_sprop (global_ext_levels Σ)) (direct_instanceb (global_ext_levels Σ) Σ)
   (direct_sortb_spec Σ) (direct_instanceb_spec _ _)
   (guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) (stage_completed decls)) guardPrefix kn raw own)
   as [result [computed accepted]].
 rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated) in arities.
 pose proof(direct_hasdef_unique _ _ _ computed arities) as same_result. subst result.
 destruct accepted as [[md [[wfAr erased] sameUniverses]]]. subst signature.
 pose proof(pending:=stage_arities_translation Σ decls kn md translated).
 destruct(injectivity _ wfAr) as [hInjAr],(normalization _ wfAr) as [hNormAr],
   (comparison _ wfAr) as [hComparisonAr],(guarded _ _ wfAr pending) as [guardPending].
 assert(prefixCompleted:trans_global_decls Σ.1.(declarations)=
   Some(staged_completed_view(stage_arities decls kn (trans_mutual_signature md)))).
 { rw(nested_staged_completed_prefix decls kn _ rawFresh). exact translated. }
 assert(instance:nested_template_instance raw=abstract_ind_instance md).
 { unfold nested_template_instance,abstract_ind_instance. now rw own sameUniverses. }
 assert(bodycount:#|raw.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|).
 { pose proof(nested_inductive_bodies_length _ _ _ _ _ _ _ _ _ _ _ _ _ _ checkedBodies) as dimensions.
   cbn[trans_mutual_signature signature_bodies] in dimensions. rw length_map in dimensions. symmetry. exact dimensions. }
 destruct(nested_inductive_bodies_sound Σ kn md wfΣ wfAr sameUniverses fresh
   kernel hInjAr hNormAr hComparisonAr _ pending prefixCompleted
   (direct_sortb use_sprop (global_ext_levels(arities_env Σ kn md)))
   (direct_sortb_spec(arities_env Σ kn md)) _ guardPending positivity psound raw 0 md.(ind_bodies) raw.(Ast.Env.ind_bodies) bodies
   instance bodycount (direct_all_bodies_selected md.(ind_bodies)) checkedBodies)
   as [[sources [[[same formed] erased] readback]]].
 apply sq. exists(direct_source_finished_block md sources). split; [split|].
 - refine(direct_finished_block_correct Σ kn md sources same (direct_arities_formation Σ kn md sameUniverses wfAr) formed _).
   now rw -(template_variance_okb_trans _ _ _ (direct_finished_block_erasure kn md sources bodies same erased)).
 - exact(direct_finished_block_erasure kn md sources bodies same erased).
 - exact sameUniverses.
Qed.
