(* Distributed under the terms of the MIT license. *)

(** * TemplateNestedPositivityEvidence *)

From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
(** Recover the typed canonical inputs and formation callback for the nested
    checker from the existing direct constructor checks. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes UniversesDec.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityTypedChecker TemplateNestedPositivitySoundness TemplateDirectInductiveCorrectness TemplateConversionFoundations TemplateNestedPositivityChecker TemplateDirectInductive TemplateDirectConstructorCheck TemplateIndCheck.
From MetaRocq.PCUIC Require Import PCUICConstructorType PCUICTelescopeType.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySpec TemplateNestedPositivityLinks.
From Partial Require Import Util Partial.
From Stdlib Require ssreflect ssrbool Lia Program.Equality.
From MetaRocq.PCUIC Require PCUICPositivityDefault PCUICWeakeningEnvTyp PCUICGlobalEnv PCUICCumulativitySpec PCUICUnivSubst PCUICCtxInst.
From MetaRocq.SafeChecker Require TemplateConversion TemplateStaged TemplateDirectInductive TemplateDirectConversionModel TemplateDirectConstructorCheck TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectCheckCompleteness TemplateDirectArityCheck TemplateConversionEnvironmentModel TemplateConversionTwoContexts TemplateDirectInductiveCorrectness TemplateDirectEnvCheck.
From MetaRocq.PCUIC Require PCUICEnvUniverses.
From MetaRocq.SafeChecker Require TemplateConstructorCompleteness TemplateCheckCompleteness TemplateNestedPositivityCompleteness TemplateDirectDeclarationCheck TemplateDirectArityCheckCompleteness TemplateStagedDirectCheckCompleteness.
From Partial Require PFix.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require PCUICToTemplateVariance.
From MetaRocq.PCUIC.Typing Require PCUICWeakeningEnvTyp.
Import TemplateConversionEnvironment.
Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Lemma direct_nested_constructor_evidence_list {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:GuardCheckerCorrect}
 (Σ:global_env_ext) kn md i body raws datas (wfAr:wf(arities_env Σ kn md))
 (relevant:isSortRel body.(ind_sort) body.(ind_relevance))
 (evidence:All2 (direct_constructor_evidence (arities_env Σ kn md) kn #|md.(ind_bodies)| i
   (abstract_ind_instance md) md.(ind_params) body.(ind_indices) body.(ind_sort)) raws datas) :
 ∑ cds,
   All2 (nested_typed_constructor_input (Σ:=Σ) kn md i) (map direct_constructor_checked datas) cds *
   All2 (direct_constructor_encoding kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md)) cds datas *
   (All (fun cd=>positive_constructor Σ kn md i cd.(cstr_type)) cds ->
     on_constructors (lift_typing typing) Σ kn md i body body.(ind_indices) cds
       (map (fun cd=>assumption_sorts cd.(cstr_args)) cds)) *
   All2 (constructor_readback kn #|md.(ind_bodies)| md.(ind_params) (abstract_ind_instance md)) raws cds *
   All (nested_constructor_shape kn md i) cds.
Proof.
 induction evidence as [|raw data raws datas head tail [cds [[[[inputs encoded] formed] readback] shapes]]].
 - exists []. repeat split; constructor.
 - exists(constructor_source _ _ _ _ _ _ _ _ _ _ head::cds). repeat split.
   + constructor; [|exact inputs]. split; [split|].
     * eexists. exact(constructor_source_typing _ _ _ _ _ _ _ _ _ _ head).
     * exact(box(constructor_source_erasure _ _ _ _ _ _ _ _ _ _ head)).
     * rw (constructor_source_shape _ _ _ _ _ _ _ _ _ _ head).
       unfold cstr_canonical. apply nested_constructor_telescope_products,
         nested_constructor_telescope_products,nct_conclusion.
   + constructor; [apply direct_constructor_encoding_evidence|exact encoded].
   + intro positive. constructor.
     * exact(direct_evidence_on_nested_constructor Σ kn md #|md.(ind_bodies)| i body raw data wfAr head relevant (All_hd positive)).
     * exact(formed(All_tl positive)).
   + constructor; [exact(constructor_source_readback _ _ _ _ _ _ _ _ _ _ head)|exact readback].
   + constructor; [|exact shapes]. eexists. exact(constructor_source_shape _ _ _ _ _ _ _ _ _ _ head).
Qed.

Theorem template_nested_checked_constructors_sound
 {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:GuardCheckerCorrect}
 {Σ:global_env_ext} (wfΣ:wf Σ){hretroW:RetroknowledgeWellformed Σ} (kernel:direct_kernel_assumptions)
 kn md (wfAr:wf(arities_env Σ kn md)) (fresh:lookup_env Σ kn=None)
 declarations (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations)
 (positivity:nested_positivity_check) (sound:nested_positivity_sound positivity)
 rawmd i body raws datas
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (own:md.(ind_universes)=Σ.2) (count:context_assumptions md.(ind_params)=md.(ind_npars))
 (relevant:isSortRel body.(ind_sort) body.(ind_relevance))
 (evidence:All2 (direct_constructor_evidence (arities_env Σ kn md) kn #|md.(ind_bodies)| i
   (abstract_ind_instance md) md.(ind_params) body.(ind_indices) body.(ind_sort)) raws datas)
 (execution:positivity declarations (nested_positivity_environment_of Σ.1) kn (TemplateStaged.trans_mutual_signature md) rawmd
    (map ind_realargs md.(ind_bodies)) i (map direct_constructor_checked datas) ↦ true) :
 ∥ ∑ cds,
   on_constructors (lift_typing typing) Σ kn md i body body.(ind_indices) cds
      (map(fun cd=>assumption_sorts cd.(cstr_args)) cds) *
   All2 (direct_constructor_encoding kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md)) cds datas *
   All2 (constructor_readback kn #|md.(ind_bodies)| md.(ind_params) (abstract_ind_instance md)) raws cds ∥.
Proof.
 destruct(direct_nested_constructor_evidence_list Σ kn md i body raws datas wfAr relevant evidence)
   as [cds [[[[inputs encoded] formed] readback] shapes]].
 destruct(sound Σ wfΣ hretroW kernel kn md wfAr fresh declarations translated
   rawmd i _ _ instance bodycount inputs own count shapes execution) as [positive].
 apply sq. exists cds. repeat split; try assumption. exact(formed positive).
Qed.

(** * TemplateNestedInductiveAssembly *)

Set Default Goal Selector "1".
Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
Import TemplateNestedPositivitySoundness TemplateConversionFoundations PCUICConstructorType PCUICNestedPositivitySpec.
Import TemplateNestedPositivityTypedChecker.
Import PCUICPrimitiveFree.
(** Nested positivity feeds the existing constructor sort/projection checks and
    declaration assembly. Accepted execution is sound independently of a global
    termination argument for nested inspection. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICGlobalEnv.
Import PCUICNormalInjectivity.
Import PCUICToTemplate.
Import TemplateConversion TemplateStaged TemplateNestedPositivityLinks TemplateDirectConstructorCheck TemplateDirectInductive TemplateNestedPositivityChecker TemplateNestedPositivitySoundness TemplateIndCheck PCUICTelescopeType.
Import TemplateDirectInductiveCorrectness TemplateNestedPositivityLinks.
Import Util Partial PFix.
Import ssreflect ssrbool.
Local Open Scope type_scope.


Section Assembly.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:GuardCheckerCorrect}
 (Σ:global_env_ext) (wfΣ:wf Σ){hretroW:RetroknowledgeWellformed Σ} (kernel:direct_kernel_assumptions)
 kn md (wfAr:wf(arities_env Σ kn md)) (fresh:lookup_env Σ kn=None)
 (ds:template_staged_declarations)
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some(staged_completed_view ds))
 (formed:on_inductive (lift_typing typing) Σ kn (arities_decl md)) (own:md.(ind_universes)=Σ.2)
 (positivity:nested_positivity_check) (psound:nested_positivity_sound positivity).
Theorem nested_finish_constructor_checks_sound rawmd i body raw datas checked
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (bodyValid:on_ind_body (lift_typing typing) Σ kn (arities_decl md) i (arities_body body))
 (evidence:All2 (direct_constructor_evidence (arities_env Σ kn md) kn #|md.(ind_bodies)| i
   (abstract_ind_instance md) md.(ind_params) body.(ind_indices) body.(ind_sort)) raw.(Ast.Env.ind_ctors) datas)
 (execution:nested_finish_constructor_checks positivity ds (nested_positivity_environment_of Σ.1) Σ kn (trans_mutual_signature md) rawmd i
   (trans_inductive_signature body) raw datas ↦ Some checked) :
 ∥ ∑ completed,
   direct_same_signature body completed *
   on_ind_body (lift_typing typing) Σ kn md i completed *
   (trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) completed=Some checked) *
   All2 (constructor_readback kn #|md.(ind_bodies)| md.(ind_params) (abstract_ind_instance md))
     raw.(Ast.Env.ind_ctors) completed.(ind_ctors) ∥.
Proof.
 unfold nested_finish_constructor_checks in execution.
 rw (direct_arities_signature_counts Σ kn md formed) in execution.
 apply nested_partial_bind_inv in execution as [positive [accepted finish]].
 unfold direct_finish_constructor_metadata, direct_prepared_finish_constructor_metadata in finish.
 cbv beta iota zeta delta [TemplateDirectInductive.ninds TemplateDirectInductive.params
   TemplateDirectInductive.u trans_mutual_signature trans_inductive_signature signature_bodies signature_params
   signature_universes signature_finite signature_npars signature_sort signature_indices] in finish.
 rw ?length_map ?trans_local_length in finish. fold(abstract_ind_instance md) in finish.
 destruct positive; [|destruct finish as [domain impossible]; discriminate(impossible domain)].
 cbn [andb] in finish.
 fold (direct_block_sorts kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) Σ) in finish.
 destruct (direct_block_sorts kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) Σ
   (Some raw.(Ast.Env.ind_kelim)) datas md.(ind_finite) body.(ind_sort)) eqn:sorts.
 2:{ destruct finish as [domain impossible]; discriminate(impossible domain). }
 cbn [andb] in finish.
 destruct (direct_block_projections kn #|md.(ind_bodies)| i (abstract_ind_instance md) md.(ind_npars)
   (trans_local md.(ind_params)) (trans_local body.(ind_indices)) (Some raw.(Ast.Env.ind_kelim))
   md.(ind_finite) datas raw.(Ast.Env.ind_projs)) eqn:projections.
 2:{ destruct finish as [domain impossible]; discriminate(impossible domain). }
 destruct finish as [domain finished]. specialize(finished domain). cbn in finished.
 injection finished as same. subst checked.
 destruct(template_nested_checked_constructors_sound wfΣ kernel kn md wfAr fresh
   (staged_completed_view ds) translated positivity psound rawmd i body _ datas instance bodycount
   own (onNpars formed) (ind_relevance_compat bodyValid) evidence accepted) as [[cds [[constructors encoded] readback]]].
 eapply direct_finished_body_correct; eassumption.
Qed.
End Assembly.

(** * TemplateNestedInductiveTyping *)

Import TemplateNestedPositivityTypedChecker.
(** Accepted constructor typing and nested positivity assemble checked bodies. *)
Import utils.
Import config BasicAst Universes.
Import PCUICPrimitiveFree PCUICAst PCUICTyping PCUICGuardSpecification PCUICCumulativitySpec PCUICUnivSubst PCUICGlobalEnv.
Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction.
Import PCUICToTemplate.
Import TemplateNestedPositivityLinks TemplateStaged TemplateDirectConversionModel TemplateDirectConstructorCheck TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectCheckCompleteness TemplateDirectArityCheck TemplateIndCheck TemplateConversionEnvironmentModel TemplateConversionTwoContexts TemplateNestedPositivitySoundness TemplateDirectInductive.
Import TemplateDirectInductiveCorrectness TemplateNestedPositivityLinks.
Import Util Partial PFix.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Lemma nested_direct_bind_some_inv {A B} (p:partial(option A)) (k:A->partial(option B)) result :
 direct_bind p k ↦ Some result -> exists x,p ↦ Some x /\ k x ↦ Some result.
Proof.
 intro execution. unfold direct_bind in execution.
 apply nested_partial_bind_inv in execution as [[x|] [first rest]].
 - exists x. now split.
 - destruct rest as [domain impossible]. discriminate(impossible domain).
Qed.

Section Body.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:GuardCheckerCorrect} (Σ:global_env_ext) {hretroW : RetroknowledgeWellformed Σ} kn md
 (wfΣ:wf Σ) (wfAr:wf(arities_env Σ kn md)) (fresh:lookup_env Σ kn=None)
 (kernel:direct_kernel_assumptions)
 (hInj:DeepTypeCtorInjStatement(arities_env Σ kn md)) (hNorm:TypingCertificates.DeepNormalizationIn(arities_env Σ kn md))
 (hComparison:DeclarativeComparisonInjectivity(arities_env Σ kn md))
 ds (translated:staged_declarations_translation (arities_env Σ kn md).1.(declarations) ds)
 (completed:trans_global_decls Σ.1.(declarations)=Some(staged_completed_view ds))
 (valid_sort:sort->bool) (sorts:forall s,valid_sort s=true <-> wf_sort(arities_env Σ kn md) s)
 guard (guarded:direct_recursive_guard_spec (Σ:=arities_env Σ kn md) guard)
 (formed:on_inductive (lift_typing typing) Σ kn (arities_decl md)) (own:md.(ind_universes)=Σ.2)
 (positivity:nested_positivity_check) (psound:nested_positivity_sound positivity).
Theorem nested_inductive_body_sound rawmd i body raw checked
 (instance:TemplateNestedPositivityChecker.nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (bodyValid:on_ind_body (lift_typing typing) Σ kn (arities_decl md) i (arities_body body))
 (declared:declared_inductive (arities_env Σ kn md) (mkInd kn i) (arities_decl md) (arities_body body))
 (consistent:consistent_instance_ext (arities_env Σ kn md) md.(ind_universes) (abstract_ind_instance md))
 (params_identity:md.(ind_params)@[abstract_ind_instance md]=md.(ind_params))
 (indices_identity:body.(ind_indices)@[abstract_ind_instance md]=body.(ind_indices))
 (sort_identity:body.(ind_sort)@[abstract_ind_instance md]=body.(ind_sort))
 (wfparams:wf_local (arities_env Σ kn md) md.(ind_params))
 (wfindices:wf_local (arities_env Σ kn md) (md.(ind_params),,,body.(ind_indices)))
 (execution:nested_inductive_body positivity ds (nested_positivity_environment_of Σ.1) (global_ext_levels(arities_env Σ kn md)) (arities_env Σ kn md)
   valid_sort guard kn (trans_mutual_signature md) rawmd i (trans_inductive_signature body) raw ↦ Some checked) :
 ∥ ∑ source,
   direct_same_signature body source * on_ind_body (lift_typing typing) Σ kn md i source *
   (trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) source=Some checked) *
   All2 (constructor_readback kn #|md.(ind_bodies)| md.(ind_params) (abstract_ind_instance md))
     raw.(Ast.Env.ind_ctors) source.(ind_ctors) ∥.
Proof.
 unfold nested_inductive_body in execution.
 apply nested_direct_bind_some_inv in execution as [datas [typed finished]].
 cbv beta iota zeta delta [trans_mutual_signature trans_inductive_signature signature_bodies signature_params
   signature_universes signature_indices] in typed.
 rw length_map in typed.
 pose proof(contract:=staged_direct_environment_contract wfAr ds translated).
 destruct(direct_block_constructors_correct wfAr hInj hNorm hComparison contract
   (staged_direct_conversion_contract wfAr hInj (comparison_neutral_injectivity hComparison) hNorm hComparison ds translated)
   valid_sort (direct_instanceb (global_ext_levels(arities_env Σ kn md)) (arities_env Σ kn md))
   sorts (direct_instanceb_spec _ _) guard guarded kn #|md.(ind_bodies)| i (abstract_ind_instance md)
   md.(ind_params) body.(ind_indices) (arities_decl md) (arities_body body) raw.(Ast.Env.ind_ctors)
   declared consistent params_identity indices_identity wfparams wfindices) as [result [computed sound]].
 unfold staged_block_constructors, staged_prepared_block_constructors in typed.
 rw (staged_summary_translated _ _ translated) in typed.
 pose proof(direct_hasdef_unique _ _ _ computed typed) as result_eq. subst result.
 destruct sound as [evidence]. cbn in evidence. rw sort_identity in evidence.
 pose (repaired := direct_staged_projection_metadata ds
   (direct_instanceb (global_ext_levels (arities_env Σ kn md)) (arities_env Σ kn md))
   kn (trans_mutual_signature md) i (trans_inductive_signature body) raw datas).
 assert (samectors : repaired.(Ast.Env.ind_ctors) = raw.(Ast.Env.ind_ctors))
   by apply direct_staged_projection_metadata_ctors.
 rw -samectors in evidence |- *.
 eapply nested_finish_constructor_checks_sound; eassumption.
Qed.
End Body.

Section Bodies.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:GuardCheckerCorrect} (Σ:global_env_ext) {hretroW : RetroknowledgeWellformed Σ} kn md
 (wfΣ:wf Σ) (wfAr:wf(arities_env Σ kn md)) (own:md.(ind_universes)=Σ.2) (fresh:lookup_env Σ kn=None)
 (kernel:direct_kernel_assumptions)
 (hInj:DeepTypeCtorInjStatement(arities_env Σ kn md)) (hNorm:TypingCertificates.DeepNormalizationIn(arities_env Σ kn md))
 (hComparison:DeclarativeComparisonInjectivity(arities_env Σ kn md))
 ds (translated:staged_declarations_translation (arities_env Σ kn md).1.(declarations) ds)
 (completed:trans_global_decls Σ.1.(declarations)=Some(staged_completed_view ds))
 (valid_sort:sort->bool) (sorts:forall s,valid_sort s=true <-> wf_sort(arities_env Σ kn md) s)
 guard (guarded:direct_recursive_guard_spec (Σ:=arities_env Σ kn md) guard)
 (positivity:nested_positivity_check) (psound:nested_positivity_sound positivity).
Theorem nested_inductive_bodies_sound rawmd i bodies raws checked
 (instance:TemplateNestedPositivityChecker.nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (selected:Alli (fun j body=>nth_error md.(ind_bodies) j=Some body) i bodies)
 (execution:nested_inductive_bodies positivity ds (nested_positivity_environment_of Σ.1) (global_ext_levels(arities_env Σ kn md)) (arities_env Σ kn md)
   valid_sort guard kn (trans_mutual_signature md) rawmd i (map trans_inductive_signature bodies) raws ↦ Some checked) :
 ∥ ∑ sources,
   All2 direct_same_signature bodies sources *
   Alli (on_ind_body (lift_typing typing) Σ kn md) i sources *
   All2 (fun source raw=>trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)|
     (abstract_ind_instance md) source=Some raw) sources checked *
   All2 (fun raw source=>All2 (constructor_readback kn #|md.(ind_bodies)| md.(ind_params)
     (abstract_ind_instance md)) raw.(Ast.Env.ind_ctors) source.(ind_ctors)) raws sources ∥.
Proof.
 induction selected as [i|i body bodies found selected ih] in raws,checked,execution |- *;
   destruct raws as [|raw raws]; cbn [map nested_inductive_bodies] in execution.
 - destruct execution as [domain finished]. specialize(finished domain). cbn in finished.
   injection finished as <-. apply sq. exists []; repeat split; constructor.
 - destruct execution as [domain impossible]. discriminate(impossible domain).
 - destruct execution as [domain impossible]. discriminate(impossible domain).
 - apply nested_direct_bind_some_inv in execution as [head [executed remaining]].
   apply nested_direct_bind_some_inv in remaining as [tail [executed_tail returned]].
   destruct returned as [domain finished]. specialize(finished domain). cbn in finished.
   injection finished as <-.
   destruct(direct_pending_metadata Σ kn md wfΣ wfAr own i body found)
     as [[valid declared consistent parameters indices sort wfparams wfindices]].
   destruct(nested_inductive_body_sound Σ kn md wfΣ wfAr fresh kernel hInj hNorm hComparison
     ds translated completed valid_sort sorts guard guarded (direct_arities_formation Σ kn md own wfAr) own positivity psound
     rawmd i body raw head instance bodycount valid declared consistent parameters indices sort wfparams wfindices executed)
     as [[source [[[same formed] erased] readback]]].
   destruct(ih raws tail executed_tail) as [[sources [[[same_tail formed_tail] erased_tail] readback_tail]]].
   apply sq. exists(source::sources). repeat split; constructor; assumption.
Qed.
End Bodies.

(** * TemplateNestedInductiveCorrectness *)

(** Soundness of accepted nested-inductive declaration checking under the
    existing checker resources. No additional normalization premise is used. *)
Import utils.
Import config BasicAst Universes.
Import PCUICPrimitiveFree PCUICAst PCUICTyping PCUICGuardSpecification PCUICGlobalEnv PCUICCumulativitySpec.
Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction.
Import PCUICToTemplate PCUICToTemplateVariance.
Import TemplateNestedPositivityLinks TemplateDirectInductiveCorrectness TemplateDirectInductive TemplateStaged TemplateDirectArityCheck TemplateDirectEnvCheck TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectCheckCompleteness TemplateNestedPositivityChecker TemplateDirectConversionModel.
Import TemplateDirectInductiveCorrectness TemplateNestedPositivityLinks.
Import TemplateDirectDeclarationCheck.
Import Util Partial PFix.
Import ssreflect ssrbool.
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
 intro fresh. unfold stage_arities.
 change (filter (fun kd => negb (eqb kn kd.1))
   (staged_completed_view (stage_completed decls)) = decls).
 rw staged_completed_view_completed.
 unfold direct_freshb in fresh.
 induction decls as [|[name decl] decls ih]; cbn in fresh |- *; [reflexivity|].
 apply andb_and in fresh as [different fresh].
 destruct(eqb_spec kn name) as [same|other].
 - subst name. rw eqb_refl in different. discriminate.
 - cbn. now rw ih.
Qed.

Lemma nested_inductive_with_arities_sound {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:GuardCheckerCorrect} guard
 (resources:direct_inductive_resources guard) positivity (psound:nested_positivity_sound positivity) (Σ:global_env_ext) {hretroW : RetroknowledgeWellformed Σ} decls
 (wfΣ:wf Σ) (translated:trans_global_decls Σ.1.(declarations)=Some decls)
 kn raw checked (own:raw.(Ast.Env.ind_universes)=Σ.2)
 check_arities
 (recover_arities : forall signature,
    check_arities decls Σ.1.(universes)
      (prepare_universes (direct_ext_constraints Σ.1.(universes) raw.(Ast.Env.ind_universes)))
      Σ.1.(retroknowledge) (direct_sortb use_sprop (direct_ext_levels Σ.1.(universes) raw.(Ast.Env.ind_universes)))
      (guard Σ.1.(universes) raw.(Ast.Env.ind_universes) Σ.1.(retroknowledge) (stage_completed decls))
      kn raw ↦ Some signature ->
    (direct_freshb kn decls = true) /\
    ∥ ∑ md, wf (arities_env Σ kn md) * (trans_mutual_signature md = signature) *
      (md.(ind_universes) = Σ.2) *
      (forall b, In b md.(ind_bodies) ->
        Forall (fun d => PCUICErasureNormalDeterminism.not_up d.(decl_type))
          (md.(ind_params) ,,, b.(ind_indices))) ∥)
 (execution:nested_inductive_with_arities check_arities use_sprop guard positivity (direct_raw_ext Σ decls) kn raw ↦ Some checked) :
 ∥ ∑ source,on_inductive (lift_typing typing) Σ kn source *
   (trans_minductive_body kn source=Some checked) * (source.(ind_universes)=Σ.2) *
   inductive_surface source ∥.
Proof.
 assert (kernel : direct_kernel_assumptions).
 { destruct resources as [injectivity normalization comparison guarded].
   exact {| kernel_injectivity := injectivity; kernel_normalization := normalization;
     kernel_comparison := comparison |}. }
 destruct resources as [injectivity normalization comparison guarded].
 unfold nested_inductive_with_arities,direct_raw_ext,direct_prefix in execution.
 cbv zeta in execution. cbn in execution.
 apply nested_direct_bind_some_inv in execution as [signature [arities rest]].
 apply nested_direct_bind_some_inv in rest as [bodies [checkedBodies returned]].
 rw nested_prepared_inductive_bodies_prepare in checkedBodies.
 destruct returned as [domain finished]. specialize(finished domain).
 destruct(template_variance_okb(direct_finished_block signature bodies)) eqn:variance;
   cbn in finished; [injection finished as <-|discriminate finished].
 destruct (recover_arities signature arities) as [rawFresh accepted].
 assert(fresh:lookup_env Σ kn=None).
 { apply fresh_global_iff_lookup_global_None. exact(proj1(direct_freshb_spec _ _ _ translated) rawFresh). }
 rewrite own in checkedBodies.
 destruct accepted as [[md [[[wfAr erased] sameUniverses] surfaceMd]]]. subst signature.
 pose proof(pending:=stage_arities_translation Σ decls kn md translated).
 destruct(injectivity _ wfAr) as [hInjAr],(normalization _ wfAr) as [hNormAr],
   (comparison _ wfAr) as [hComparisonAr].
 pose proof (guarded _ _ wfAr pending) as guardPending.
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
 apply sq. exists(direct_source_finished_block md sources). split; [split; [split|]|].
 - refine(direct_finished_block_correct Σ kn md sources same (direct_arities_formation Σ kn md sameUniverses wfAr) formed _).
   now rw -(template_variance_okb_trans _ _ _ (direct_finished_block_erasure kn md sources bodies same erased)).
 - exact(direct_finished_block_erasure kn md sources bodies same erased).
 - exact sameUniverses.
 - exact(direct_finished_block_surface Σ kn md sources wfAr hNormAr hInjAr surfaceMd same formed).
Qed.

Theorem nested_inductive_sound {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:GuardCheckerCorrect} guard
 (resources:direct_inductive_resources guard) positivity (psound:nested_positivity_sound positivity) (Σ:global_env_ext) {hretroW : RetroknowledgeWellformed Σ} decls
 (wfΣ:wf Σ) (translated:trans_global_decls Σ.1.(declarations)=Some decls)
 kn raw checked (own:raw.(Ast.Env.ind_universes)=Σ.2)
 (execution:nested_inductive use_sprop guard positivity (direct_raw_ext Σ decls) kn raw ↦ Some checked) :
 ∥ ∑ source,on_inductive (lift_typing typing) Σ kn source *
   (trans_minductive_body kn source=Some checked) * (source.(ind_universes)=Σ.2) *
   inductive_surface source ∥.
Proof.
 refine (nested_inductive_with_arities_sound guard resources positivity psound Σ decls
   wfΣ translated kn raw checked own direct_prepared_arities_worker _ execution).
 intros signature arities.
 destruct resources as [injectivity normalization comparison guarded].
 destruct(injectivity Σ wfΣ) as [hInj],(normalization Σ wfΣ) as [hNorm],(comparison Σ wfΣ) as [hComparison].
 pose proof(prefix:=staged_translation_completed _ _ translated).
 pose proof (guarded Σ _ wfΣ prefix) as guardPrefix.
 unfold direct_prepared_arities_worker in arities.
 rw direct_arities_with_prepared_universes own in arities.
 assert(rawFresh:direct_freshb kn decls=true).
 { unfold direct_arities, direct_arities_with_universe_check in arities. destruct(direct_freshb kn decls); [reflexivity|].
   destruct arities as [arity_domain impossible]. discriminate(impossible arity_domain). }
 destruct(direct_arities_correct wfΣ hInj (comparison_neutral_injectivity hComparison) hNorm hComparison translated
   (direct_sortb use_sprop (global_ext_levels Σ)) (direct_instanceb (global_ext_levels Σ) Σ)
   (direct_sortb_spec Σ) (direct_instanceb_spec _ _)
   (guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) (stage_completed decls)) guardPrefix kn raw own)
   as [result [computed accepted]].
 rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_summary_translated _ _ translated) in arities.
 pose proof(direct_hasdef_unique _ _ _ computed arities) as same_result. subst result.
 exact (conj rawFresh accepted).
Qed.

(** * TemplateNestedInductiveExecution *)

Import TemplateNestedPositivityTypedChecker.
(** Exact completed results on well-formed nested declarations. Existing typing,
    comparison and guard-completeness resources discharge all other checks;
    execution-result positivity completeness rules out rejection. No ordinary
    positivity or recursive-inspection accessibility premise is needed. *)
Import utils.
Import config BasicAst Universes.
Import PCUICPrimitiveFree PCUICAst PCUICTyping PCUICCumulativitySpec PCUICCtxInst.
Import PCUICWeakeningEnvTyp.
Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction.
Import PCUICToTemplate PCUICToTemplateVariance.
Import TemplateDirectInductiveCorrectness TemplateDirectArityCheck TemplateDirectEnvCheck PCUICEnvUniverses TemplateStaged TemplateDirectInductive TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectCheckCompleteness TemplateDirectConstructorCheck TemplateDirectConversionModel TemplateConversionFoundations TemplateConversionEnvironmentModel TemplateConstructorCompleteness TemplateCheckCompleteness TemplateIndCheck PCUICTelescopeType PCUICConstructorType.
Import TemplateDirectArityCheckCompleteness.
Import Util Partial PFix.
Import ssreflect ssrbool Program.Equality.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import TemplateDirectConstructorCheck TemplateNestedPositivityLinks TemplateNestedPositivityChecker TemplateNestedPositivitySoundness TemplateNestedPositivityCompleteness TemplateDirectInductiveCorrectness PCUICNestedPositivitySpec.
Import TemplateConversionEnvironment.

Lemma nested_direct_bind_known_some {A B}(p:partial(option A))(k:A->partial(option B)) x result:
 p ↦ Some x -> direct_bind p k ↦ result -> k x ↦ result.
Proof.
 intros known execution. unfold direct_bind in execution.
 apply nested_partial_bind_inv in execution as[value[first remaining]].
 pose proof(direct_hasdef_unique p (Some x) value known first)as equal.
 now subst value.
Qed.

(** The declarations the positivity checker of block [kn] runs against:
    the environment extended with the arities of the block. *)
Definition nested_checked_declarations decls kn md :=
  staged_completed_view (stage_arities decls kn (trans_mutual_signature md)).

Section Bodies.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} (Σ : global_env_ext) {hretroW : RetroknowledgeWellformed Σ} kn md
  (wfΣ : wf Σ) (wfAr : wf (arities_env Σ kn md))
  (own : md.(ind_universes) = Σ.2)
  (hInj : DeepTypeCtorInjStatement (arities_env Σ kn md))
  (hNorm : TypingCertificates.DeepNormalizationIn (arities_env Σ kn md))
  (hComparison : DeclarativeComparisonInjectivity (arities_env Σ kn md))
  ds (translated : staged_declarations_translation (arities_env Σ kn md).1.(declarations) ds).
Context (positivity : nested_positivity_check) (condition : nested_positivity_condition)
 (pcomplete : nested_positivity_complete positivity condition)
 (fixfree : nested_block_condition condition Σ kn md (staged_completed_view ds)).
Context (kernel:direct_kernel_assumptions)
 (fresh:lookup_env Σ kn=None)
 (completed:trans_global_decls Σ.1.(declarations)=Some(staged_completed_view ds))
 (rawmd:Ast.Env.mutual_inductive_body)
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|).
Lemma nested_finish_constructor_execution_complete i body raw datas result
    (free : All (fun cd => condition Σ (staged_completed_view ds) kn md i cd) body.(ind_ctors))
    (valid : on_ind_body (lift_typing typing) Σ kn md i body)
    (erased : trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) body = Some raw)
    (same : Forall2 (fun cd data => trans_constructor_body kn #|md.(ind_bodies)| #|md.(ind_params)|
        (abstract_ind_instance md) cd = data.(direct_constructor_checked) /\
      Forall2 (direct_sort_below (arities_env Σ kn md)) (map decl_sort cd.(cstr_args)) data.(direct_constructor_sorts)) body.(ind_ctors) datas) :
  nested_finish_constructor_checks positivity ds (nested_positivity_environment_of Σ.1) Σ kn (trans_mutual_signature md) rawmd i
    (trans_inductive_signature body) raw datas ↦ result -> result=Some raw.
Proof.
 intro execution.
 assert(formed:All(fun cd=>((∑ T,typing(arities_env Σ kn md)[] cd.(cstr_type)T)*
   nested_constructor_telescope(mkInd kn i)cd.(cstr_type))*
   positive_constructor Σ kn md i cd.(cstr_type))body.(ind_ctors)).
 { pose proof(constructors:=onConstructors valid). clear -constructors.
   induction constructors as[|cd us cds sortss checked rest ih];constructor;[|exact ih].
   split;[split|exact(on_ctype_positive checked)].
   - destruct(on_ctype checked)as[_[sort[typed _]]]. now exists(tSort sort).
   - rw(cstr_eq checked). unfold cstr_canonical.
     apply nested_constructor_telescope_products,nested_constructor_telescope_products,nct_conclusion. }
 assert(inputs:∥ All2(nested_typed_constructor_input(Σ:=Σ)kn md i)
     (map direct_constructor_checked datas)body.(ind_ctors) ∥).
 { clear -formed same. induction same as[|cd data cds datas[encoded sorts]same ih];[apply sq;constructor|].
   destruct(TemplateDirectInductive.All_hd formed)as[[typed shape]positive].
   destruct(ih(TemplateDirectInductive.All_tl formed))as[tail].
   apply sq. constructor;[exact ((typed, box encoded), shape)|exact tail]. }
 destruct inputs as[inputs].
 pose proof free as positive.
 unfold nested_finish_constructor_checks in execution.
 cbv beta iota zeta delta[trans_mutual_signature signature_bodies signature_params]in execution.
 rw (direct_arities_signature_counts Σ kn md(direct_arities_formation Σ kn md own wfAr))in execution.
 apply nested_partial_bind_inv in execution as[accepted[checked finished]].
 assert(accepted=true).
 { eapply(pcomplete Σ wfΣ hretroW kernel kn md wfAr fresh _ completed);
     eassumption. }
 subst accepted.
 pose proof(direct_finish_constructor_metadata_complete Σ kn md i body raw datas valid erased same)as expected.
 symmetry. eapply direct_hasdef_unique;[exact expected|exact finished].
Qed.

Context (valid_sort : sort -> bool)
  (sorts : forall s, valid_sort s = true <-> wf_sort (arities_env Σ kn md) s)
  guard (guarded : direct_recursive_guard_spec (Σ := arities_env Σ kn md) guard)
  (complete_guard : direct_recursive_guard_complete (Σ := arities_env Σ kn md) guard).
Local Definition settings := TemplateStagedDirectCheckCompleteness.staged_direct_settings wfAr hInj (comparison_neutral_injectivity hComparison) hNorm hComparison ds translated valid_sort sorts guard guarded complete_guard.

Theorem nested_inductive_body_execution_complete i body raw result
    (selected : nth_error md.(ind_bodies) i = Some body)
    (valid : on_ind_body (lift_typing typing) Σ kn md i body)
    (erased : trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) body = Some raw) :
  nested_inductive_body positivity ds (nested_positivity_environment_of Σ.1) (global_ext_levels (arities_env Σ kn md)) (arities_env Σ kn md)
    valid_sort guard kn (trans_mutual_signature md) rawmd i (trans_inductive_signature body) raw ↦ result -> result=Some raw.
Proof.
 intro execution.
  destruct (direct_pending_metadata Σ kn md wfΣ wfAr own i body selected) as [metadata].
  assert (ready : All (fun cd => wf_local (arities_env Σ kn md) (md.(ind_params) ,,, cd.(cstr_args)) *
      ctx_inst (typing (arities_env Σ kn md)) (md.(ind_params) ,,, cd.(cstr_args)) cd.(cstr_indices)
        (List.rev (lift_context #|cd.(cstr_args)| 0 body.(ind_indices))) *
      (∑ r, typing (arities_env Σ kn md) [] cd.(cstr_type) (tSort r)) *
      (cd.(cstr_type) = cstr_canonical (abstract_ind_instance md) kn i md.(ind_params) cd.(cstr_args) cd.(cstr_indices) body.(ind_sort)) *
      (context_assumptions cd.(cstr_args) = cd.(cstr_arity))) body.(ind_ctors)).
  { pose proof (constructors := onConstructors valid). clear -constructors wfAr gcc pc pst.
    induction constructors as [|cd us cds sortss formed rest ih]; [constructor|]. constructor; [|exact ih].
    pose proof (ctx := source_constructor_context wfAr formed).
    pose proof (inst := source_constructor_indices_typing formed).
    pose proof (shape := cstr_eq formed). pose proof (arity := cstr_args_length formed).
    destruct (on_ctype formed) as [_ [r [typed _]]]. repeat split; try assumption. now exists r. }
  destruct (direct_block_constructors_complete_sorts settings kn #|md.(ind_bodies)| i (abstract_ind_instance md)
    md.(ind_params) body.(ind_indices) body.(ind_sort) body.(ind_ctors)
    (pending_indices_typed _ _ _ _ _ metadata) ready) as [datas [checked same]].
  assert (rawctors : raw.(Ast.Env.ind_ctors) = map (trans_constructor_body kn #|md.(ind_bodies)|
    #|md.(ind_params)| (abstract_ind_instance md)) body.(ind_ctors)).
  { unfold trans_one_ind_body in erased. destruct body.(ind_kelim); [|discriminate].
    cbn in erased. now injection erased as <-. }
  unfold nested_inductive_body in execution.
  assert(first:staged_block_constructors ds (global_ext_levels(arities_env Σ kn md))
   (arities_env Σ kn md) Σ.1.(retroknowledge) valid_sort guard kn #|(signature_bodies(trans_mutual_signature md))| i
   (abstract_instance(signature_universes(trans_mutual_signature md)))
   (signature_params(trans_mutual_signature md)) (signature_indices(trans_inductive_signature body))
   raw.(Ast.Env.ind_ctors) ↦ Some datas).
  { cbv beta iota zeta delta[trans_mutual_signature trans_inductive_signature
     signature_bodies signature_params signature_universes signature_indices].
    rw length_map rawctors.
    unfold staged_block_constructors, staged_prepared_block_constructors.
    rw (staged_summary_translated _ _ translated). exact checked. }
  pose proof(nested_direct_bind_known_some _ _ datas result first execution)as finished.
  rw (direct_staged_projection_metadata_complete Σ kn md i body raw datas valid erased same) in finished.
  pose proof (fixfree i body selected) as free.
  eapply nested_finish_constructor_execution_complete; eassumption.
Qed.

Theorem nested_inductive_bodies_execution_complete i bodies raws
 (selected:Alli(fun i body=>nth_error md.(ind_bodies)i=Some body)i bodies)
 (valid:Alli(on_ind_body(lift_typing typing)Σ kn md)i bodies)
 (erased:All2(fun body raw=>Box (trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)|
    (abstract_ind_instance md)body=Some raw))bodies raws):
 forall result,nested_inductive_bodies positivity ds (nested_positivity_environment_of Σ.1)(global_ext_levels(arities_env Σ kn md))(arities_env Σ kn md)
  valid_sort guard kn(trans_mutual_signature md)rawmd i(map trans_inductive_signature bodies)raws ↦ result ->result=Some raws.
Proof.
 induction erased as[|body raw bodies raws [erased] rest ih]in i,selected,valid|-*;intros result execution.
 - symmetry. eapply direct_hasdef_unique;[apply hasdef_ret|exact execution].
 - inversion selected;subst. inversion valid;subst.
   cbn[map nested_inductive_bodies]in execution. unfold direct_bind at 1 in execution.
   apply nested_partial_bind_inv in execution as[first[checked remaining]].
   assert(first=Some raw)by(eapply nested_inductive_body_execution_complete;eassumption).
   subst first. cbn in remaining. unfold direct_bind in remaining.
   apply nested_partial_bind_inv in remaining as[tail[checked_tail returned]].
   assert(tail=Some raws)by(eapply ih;eassumption). subst tail.
   symmetry. eapply direct_hasdef_unique;[apply hasdef_ret|exact returned].
Qed.
End Bodies.

Theorem nested_inductive_execution_complete {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard
    (resources : direct_inductive_resources guard) (guards_complete : direct_inductive_guard_complete guard)
    positivity condition (pcomplete : nested_positivity_complete positivity condition)
    (Σ : global_env_ext) {hretroW : RetroknowledgeWellformed Σ} decls (wfΣ : wf Σ)
    (translated : trans_global_decls Σ.1.(declarations) = Some decls)
    kn md raw result (own : md.(ind_universes) = Σ.2)
    (fresh : fresh_global kn Σ.1.(declarations)) (universesValid : on_udecl Σ.1.(universes) md.(ind_universes))
    (valid : on_inductive (lift_typing typing) Σ kn md)
    (fixfree : nested_block_condition condition Σ kn md (nested_checked_declarations decls kn md))
    (erased : trans_minductive_body kn md = Some raw) :
  nested_inductive use_sprop guard positivity (direct_raw_ext Σ decls) kn raw ↦ result -> result=Some raw.
Proof.
 intro execution.
  assert (wfAr : wf (arities_env Σ kn md)).
  { destruct Σ as [[univs source retro] udecl]. cbn in *. subst udecl.
    exact (wf_arities_env (unbox wfΣ.1) wfΣ.2 fresh universesValid valid). }
  pose proof (signature := completed_mutual_signature_trans kn md raw erased).
  assert (rawown : raw.(Ast.Env.ind_universes) = Σ.2).
  { pose proof (equal := f_equal signature_universes signature). cbn in equal. now rw equal. }
  destruct resources as [injectivity normalization comparison guarded].
  assert (kernel : direct_kernel_assumptions).
  { exact {|kernel_injectivity:=injectivity;kernel_normalization:=normalization;kernel_comparison:=comparison|}. }
  destruct (injectivity Σ wfΣ) as [hInj], (normalization Σ wfΣ) as [hNorm], (comparison Σ wfΣ) as [hComparison].
  pose proof (prefix := staged_translation_completed _ _ translated).
  pose proof (guarded Σ _ wfΣ prefix) as guardPrefix.
  pose proof (guards_complete Σ _ wfΣ prefix) as completePrefix.
  pose (settings := TemplateDirectCheckCompleteness.public_direct_settings wfΣ hInj (comparison_neutral_injectivity hComparison) hNorm hComparison translated
    (direct_sortb use_sprop (global_ext_levels Σ)) (direct_sortb_spec Σ) _ guardPrefix completePrefix).
  pose proof (arity := direct_arities_complete settings translated kn md raw valid fresh ltac:(now rw rawown -own) signature).
  pose proof (pending := stage_arities_translation Σ decls kn md translated).
  destruct (injectivity _ wfAr) as [hInjAr], (normalization _ wfAr) as [hNormAr], (comparison _ wfAr) as [hComparisonAr].
  pose proof (guarded _ _ wfAr pending) as guardPending.
  pose proof (guards_complete _ _ wfAr pending) as completePending.
  assert(missing:lookup_env Σ kn=None)by(now apply fresh_global_iff_lookup_global_None).
  assert(prefixCompleted:trans_global_decls Σ.1.(declarations)=
    Some(staged_completed_view(stage_arities decls kn(trans_mutual_signature md)))).
  { rw(nested_staged_completed_prefix decls kn _ ltac:(now apply(direct_freshb_spec _ _ _ translated))).
    exact translated. }
  assert(instance:nested_template_instance raw=abstract_ind_instance md).
  { unfold nested_template_instance,abstract_ind_instance. now rw rawown own. }
  pose proof(template_translated_block_length kn md raw erased)as bodycount.
  unfold nested_inductive,nested_inductive_with_arities,direct_raw_ext,direct_prefix in execution.
  cbv zeta in execution.
 cbn in execution.
  unfold direct_arities_worker, direct_prepared_arities_worker in execution. rw direct_arities_with_prepared_universes in execution. rw rawown in execution.
  rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_summary_translated _ _ translated) in execution.
  pose proof(nested_direct_bind_known_some _ _ (trans_mutual_signature md) result arity execution)as rest.
  unfold direct_bind in rest. apply nested_partial_bind_inv in rest as[bodies[checked returned]].
 rw nested_prepared_inductive_bodies_prepare in checked.
  assert(bodies=Some raw.(Ast.Env.ind_bodies)).
  { eapply(nested_inductive_bodies_execution_complete Σ kn md wfΣ wfAr own hInjAr hNormAr hComparisonAr
      _ pending positivity condition pcomplete fixfree kernel missing prefixCompleted raw instance bodycount
      (direct_sortb use_sprop(global_ext_levels(arities_env Σ kn md)))(direct_sortb_spec(arities_env Σ kn md))
      _ guardPending completePending 0 md.(ind_bodies)raw.(Ast.Env.ind_bodies)
      (direct_all_bodies_selected md.(ind_bodies))(onInductives valid)(direct_translated_bodies kn md raw erased));
      exact checked. }
  subst bodies. cbn in returned. rw -signature in returned.
  have finished : direct_finished_block (completed_mutual_signature raw) raw.(Ast.Env.ind_bodies) = raw
    by destruct raw.
  rw finished (template_variance_okb_trans _ _ _ erased)
    (onVariance valid : pcuic_inductive_variance_ok kn md = true) in returned.
  symmetry. eapply direct_hasdef_unique;[apply hasdef_ret|exact returned].
Qed.

(** * TemplateNestedInductiveRefinement *)

Import TemplateNestedPositivityTypedChecker.
(** Acceptance by ordinary positivity is preserved by the nested declaration path. *)
Import utils.
Import config BasicAst Universes.
Import PCUICPrimitiveFree PCUICAst PCUICTyping PCUICGuardSpecification PCUICGlobalEnv PCUICCumulativitySpec PCUICUnivSubst.
Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction.
Import PCUICToTemplate PCUICToTemplateVariance.
Import TemplateNestedPositivityLinks TemplateNestedPositivityChecker TemplateNestedPositivityCompleteness TemplateNestedPositivitySoundness TemplateDirectCheckCompleteness TemplateConversionEnvironmentModel TemplateStaged TemplateDirectConversionModel TemplateDirectConstructorCheck TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectArityCheck TemplateIndCheck TemplateConversionTwoContexts TemplateDirectInductiveCorrectness TemplateDirectInductive TemplateDirectEnvCheck.
Import Util Partial PFix.
Import ssreflect ssrbool.
Import PCUICPositivityDefault.
Import PCUICWeakeningEnvTyp.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Section Finish.
Context {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect}
 (Σ:global_env_ext) {hretroW : RetroknowledgeWellformed Σ} kn md (wfAr:wf(arities_env Σ kn md))
 (hInj:DeepTypeCtorInjStatement(arities_env Σ kn md)) (hHeads:DeclarativeNeutralInjectivity(arities_env Σ kn md)) (hNorm:TypingCertificates.DeepNormalizationIn(arities_env Σ kn md))
 (hComparison:DeclarativeComparisonInjectivity(arities_env Σ kn md))
 ds (view:template_environment_view (arities_env Σ kn md) (staged_completed_view ds))
 (formed:on_inductive (lift_typing typing) Σ kn (arities_decl md)).
Theorem nested_finish_preserves_direct_acceptance rawmd i body raw datas checked
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (bodyValid:on_ind_body (lift_typing typing) Σ kn (arities_decl md) i (arities_body body))
 (evidence:All2 (direct_constructor_evidence (arities_env Σ kn md) kn #|md.(ind_bodies)| i
   (abstract_ind_instance md) md.(ind_params) body.(ind_indices) body.(ind_sort)) raw.(Ast.Env.ind_ctors) datas)
 (execution:direct_finish_constructor_checks ds Σ kn (trans_mutual_signature md) i
   (trans_inductive_signature body) raw datas ↦ Some checked) :
 nested_finish_constructor_checks template_nested_positivity_check ds (nested_positivity_environment_of Σ.1) Σ kn (trans_mutual_signature md) rawmd i
   (trans_inductive_signature body) raw datas ↦ Some checked.
Proof.
 unfold direct_finish_constructor_checks, direct_prepared_finish_constructor_checks in execution.
 apply nested_partial_bind_inv in execution as [answer [accepted finish]].
 destruct answer.
 2:{ unfold direct_finish_constructor_metadata, direct_prepared_finish_constructor_metadata in finish. cbn in finish.
     destruct finish as [domain impossible]. discriminate(impossible domain). }
 cbv beta iota zeta delta [TemplateDirectInductive.ninds TemplateDirectInductive.params
   TemplateDirectInductive.u TemplateDirectInductive.arities trans_mutual_signature
   trans_inductive_signature signature_bodies signature_params signature_universes] in accepted.
 rw ?length_map ?trans_local_length (direct_arities_signature_counts Σ kn md formed) in accepted.
 fold(abstract_ind_instance md) in accepted.
 destruct(direct_constructor_evidence_list Σ kn md #|md.(ind_bodies)| i body _ datas wfAr
   (ind_relevance_compat bodyValid) evidence) as [cds [[[inputs encoded] constructors] readback]].
 destruct(direct_block_positivity_correct wfAr hInj hHeads hNorm hComparison view kn md #|md.(ind_bodies)|
   #|md.(ind_params)| i cds datas inputs) as [result [computed sound]].
 pose proof(direct_hasdef_unique _ _ _ computed accepted) as same. subst result.
 destruct(sound eq_refl) as [positive].
 unfold nested_finish_constructor_checks, template_nested_positivity_check. rw(direct_arities_signature_counts Σ kn md formed).
 eapply hasdef_bind; [|exact finish].
 eapply template_nested_typed_exhaustive_ordinary_checked_constructors_complete; try eassumption.
 now rw bodycount.
Qed.
End Finish.

Section Body.
Context {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect} (Σ:global_env_ext) {hretroW : RetroknowledgeWellformed Σ} kn md
 (wfAr:wf(arities_env Σ kn md))
 (hInj:DeepTypeCtorInjStatement(arities_env Σ kn md)) (hNorm:TypingCertificates.DeepNormalizationIn(arities_env Σ kn md))
 (hComparison:DeclarativeComparisonInjectivity(arities_env Σ kn md))
 ds (translated:staged_declarations_translation (arities_env Σ kn md).1.(declarations) ds)
 (valid_sort:sort->bool) (sorts:forall s,valid_sort s=true <-> wf_sort(arities_env Σ kn md) s)
 guard (guarded:direct_recursive_guard_spec (Σ:=arities_env Σ kn md) guard)
 (formed:on_inductive (lift_typing typing) Σ kn (arities_decl md)).
Theorem nested_body_preserves_direct_acceptance rawmd i body raw checked
 (instance:TemplateNestedPositivityChecker.nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (bodyValid:on_ind_body (lift_typing typing) Σ kn (arities_decl md) i (arities_body body))
 (declared:declared_inductive (arities_env Σ kn md) (mkInd kn i) (arities_decl md) (arities_body body))
 (consistent:consistent_instance_ext (arities_env Σ kn md) md.(ind_universes) (abstract_ind_instance md))
 (params_identity:md.(ind_params)@[abstract_ind_instance md]=md.(ind_params))
 (indices_identity:body.(ind_indices)@[abstract_ind_instance md]=body.(ind_indices))
 (sort_identity:body.(ind_sort)@[abstract_ind_instance md]=body.(ind_sort))
 (wfparams:wf_local (arities_env Σ kn md) md.(ind_params))
 (wfindices:wf_local (arities_env Σ kn md) (md.(ind_params),,,body.(ind_indices)))
 (execution:direct_inductive_body ds (global_ext_levels(arities_env Σ kn md)) (arities_env Σ kn md)
   Σ.1.(retroknowledge) valid_sort guard kn (trans_mutual_signature md) i (trans_inductive_signature body) raw ↦ Some checked) :
 nested_inductive_body template_nested_positivity_check ds (nested_positivity_environment_of Σ.1) (global_ext_levels(arities_env Σ kn md)) (arities_env Σ kn md)
   valid_sort guard kn (trans_mutual_signature md) rawmd i (trans_inductive_signature body) raw ↦ Some checked.
Proof.
 unfold direct_inductive_body, direct_prepared_inductive_body in execution.
 apply nested_direct_bind_some_inv in execution as [datas [typed finished]].
 pose proof typed as original_typed.
 cbv beta iota zeta delta [TemplateDirectInductive.ninds TemplateDirectInductive.u TemplateDirectInductive.params trans_mutual_signature trans_inductive_signature signature_bodies signature_params
   signature_universes signature_indices] in typed.
 rw length_map in typed.
 pose proof(contract:=staged_direct_environment_contract wfAr ds translated).
 destruct(direct_block_constructors_correct wfAr hInj hNorm hComparison contract
   (staged_direct_conversion_contract wfAr hInj (comparison_neutral_injectivity hComparison) hNorm hComparison ds translated)
   valid_sort (direct_instanceb (global_ext_levels(arities_env Σ kn md)) (arities_env Σ kn md))
   sorts (direct_instanceb_spec _ _) guard guarded kn #|md.(ind_bodies)| i (abstract_ind_instance md)
   md.(ind_params) body.(ind_indices) (arities_decl md) (arities_body body) raw.(Ast.Env.ind_ctors)
   declared consistent params_identity indices_identity wfparams wfindices) as [result [computed sound]].
 unfold staged_prepared_block_constructors in typed.
 rw (staged_summary_translated _ _ translated) in typed.
 pose proof(direct_hasdef_unique _ _ _ computed typed) as result_eq. subst result.
 destruct sound as [evidence]. cbn in evidence. rw sort_identity in evidence.
 unfold nested_inductive_body. eapply direct_bind_some; [exact original_typed|].
 eapply (nested_finish_preserves_direct_acceptance Σ kn md wfAr hInj (comparison_neutral_injectivity hComparison) hNorm hComparison ds
   (@direct_environment_view _ _ _ _ contract) formed); try eassumption.
 all: try (rw direct_staged_projection_metadata_ctors; exact evidence).
Qed.
End Body.

Section Bodies.
Context {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect} (Σ:global_env_ext) {hretroW : RetroknowledgeWellformed Σ} kn md
 (wfΣ:wf Σ) (wfAr:wf(arities_env Σ kn md)) (own:md.(ind_universes)=Σ.2)
 (hInj:DeepTypeCtorInjStatement(arities_env Σ kn md)) (hNorm:TypingCertificates.DeepNormalizationIn(arities_env Σ kn md))
 (hComparison:DeclarativeComparisonInjectivity(arities_env Σ kn md))
 ds (translated:staged_declarations_translation (arities_env Σ kn md).1.(declarations) ds)
 (valid_sort:sort->bool) (sorts:forall s,valid_sort s=true <-> wf_sort(arities_env Σ kn md) s)
 guard (guarded:direct_recursive_guard_spec (Σ:=arities_env Σ kn md) guard).
Theorem nested_bodies_preserves_direct_acceptance rawmd i bodies raws checked
 (instance:TemplateNestedPositivityChecker.nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (selected:Alli (fun j body=>nth_error md.(ind_bodies) j=Some body) i bodies)
 (execution:direct_inductive_bodies ds (global_ext_levels(arities_env Σ kn md)) (arities_env Σ kn md)
   Σ.1.(retroknowledge) valid_sort guard kn (trans_mutual_signature md) i (map trans_inductive_signature bodies) raws ↦ Some checked) :
 nested_inductive_bodies template_nested_positivity_check ds (nested_positivity_environment_of Σ.1) (global_ext_levels(arities_env Σ kn md)) (arities_env Σ kn md)
   valid_sort guard kn (trans_mutual_signature md) rawmd i (map trans_inductive_signature bodies) raws ↦ Some checked.
Proof.
 induction selected as [i|i body bodies found selected ih] in raws,checked,execution |- *;
   destruct raws as [|raw raws]; cbn [map direct_inductive_bodies direct_prepared_inductive_bodies] in execution.
 - destruct execution as [domain finished]. specialize(finished domain). cbn in finished.
   injection finished as <-. apply hasdef_ret.
 - destruct execution as [domain impossible]. discriminate(impossible domain).
 - destruct execution as [domain impossible]. discriminate(impossible domain).
 - apply nested_direct_bind_some_inv in execution as [head [executed remaining]].
   apply nested_direct_bind_some_inv in remaining as [tail [executed_tail returned]].
   destruct returned as [domain finished]. specialize(finished domain). cbn in finished.
   injection finished as <-.
   destruct(direct_pending_metadata Σ kn md wfΣ wfAr own i body found)
     as [[valid declared consistent parameters indices sort wfparams wfindices]].
   cbn[map nested_inductive_bodies]. eapply direct_bind_some.
   + eapply (nested_body_preserves_direct_acceptance Σ kn md); try eassumption.
     exact(direct_arities_formation Σ kn md own wfAr).
   + eapply direct_bind_some; [exact(ih raws tail executed_tail)|apply hasdef_ret].
Qed.
End Bodies.

Lemma direct_inductive_bodies_length ds levels constraints retro valid_sort guard kn signature i bodies raws checked :
 direct_inductive_bodies ds levels constraints retro valid_sort guard kn signature i bodies raws ↦ Some checked ->
 #|bodies|=#|raws|.
Proof.
 induction bodies as [|body bodies ih] in i,raws,checked |- *; destruct raws as [|raw raws];
   cbn[direct_inductive_bodies direct_prepared_inductive_bodies]; intro execution.
 - reflexivity.
 - destruct execution as [domain impossible]. discriminate(impossible domain).
 - destruct execution as [domain impossible]. discriminate(impossible domain).
 - apply nested_direct_bind_some_inv in execution as [head [first rest]].
   apply nested_direct_bind_some_inv in rest as [tail [executed returned]].
   cbn. f_equal. exact(ih (S i) raws tail executed).
Qed.

Theorem nested_inductive_preserves_direct_acceptance {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect} guard
 (resources:direct_inductive_resources guard) (Σ:global_env_ext) {hretroW : RetroknowledgeWellformed Σ} decls
 (wfΣ:wf Σ) (translated:trans_global_decls Σ.1.(declarations)=Some decls)
 kn raw checked (own:raw.(Ast.Env.ind_universes)=Σ.2)
 (execution:direct_inductive use_sprop guard (direct_raw_ext Σ decls) kn raw ↦ Some checked) :
 nested_inductive use_sprop guard template_nested_positivity_check (direct_raw_ext Σ decls) kn raw ↦ Some checked.
Proof.
 destruct resources as [injectivity normalization comparison guarded].
 destruct(injectivity Σ wfΣ) as [hInj],(normalization Σ wfΣ) as [hNorm],(comparison Σ wfΣ) as [hComparison].
 pose proof(prefix:=staged_translation_completed _ _ translated).
 pose proof (guarded Σ _ wfΣ prefix) as guardPrefix.
 unfold direct_inductive,direct_raw_ext,direct_prefix in execution. cbn in execution.
 unfold direct_arities_worker, direct_prepared_arities_worker in execution. rw direct_arities_with_prepared_universes in execution. rw own in execution.
 apply nested_direct_bind_some_inv in execution as [signature [arities rest]].
 apply nested_direct_bind_some_inv in rest as [bodies [checkedBodies returned]].
 destruct returned as [domain finished]. specialize(finished domain).
 destruct(template_variance_okb(direct_finished_block signature bodies)) eqn:variance;
   cbn in finished; [injection finished as <-|discriminate finished].
 destruct(direct_arities_correct wfΣ hInj (comparison_neutral_injectivity hComparison) hNorm hComparison translated
   (direct_sortb use_sprop (global_ext_levels Σ)) (direct_instanceb (global_ext_levels Σ) Σ)
   (direct_sortb_spec Σ) (direct_instanceb_spec _ _)
   (guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) (stage_completed decls)) guardPrefix kn raw own)
   as [result [computed accepted]].
 rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_summary_translated _ _ translated) in arities.
 pose proof(direct_hasdef_unique _ _ _ computed arities) as same_result. subst result.
 destruct accepted as [[md [[[wfAr erased] sameUniverses] surfaceMd]]]. subst signature.
 pose proof(pending:=stage_arities_translation Σ decls kn md translated).
 destruct(injectivity _ wfAr) as [hInjAr],(normalization _ wfAr) as [hNormAr],
   (comparison _ wfAr) as [hComparisonAr].
 pose proof (guarded _ _ wfAr pending) as guardPending.
 assert(instance:nested_template_instance raw=abstract_ind_instance md).
 { unfold nested_template_instance,abstract_ind_instance. now rw own sameUniverses. }
 assert(bodycount:#|raw.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|).
 { pose proof(direct_inductive_bodies_length _ _ _ _ _ _ _ _ _ _ _ _ checkedBodies) as dimensions.
   cbn[trans_mutual_signature signature_bodies] in dimensions. rw length_map in dimensions. symmetry. exact dimensions. }
 unfold nested_inductive,nested_inductive_with_arities,direct_raw_ext,direct_prefix.
  cbv zeta.
 cbn.
 unfold direct_arities_worker, direct_prepared_arities_worker. rw direct_arities_with_prepared_universes. rw own.
 rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_summary_translated _ _ translated).
 eapply direct_bind_some; [exact arities|].
 rw nested_prepared_inductive_bodies_prepare.
 eapply direct_bind_some.
 - eapply (nested_bodies_preserves_direct_acceptance Σ kn md wfΣ wfAr sameUniverses); try eassumption.
   + exact(direct_sortb_spec(arities_env Σ kn md)).
   + exact(direct_all_bodies_selected md.(ind_bodies)).
 - cbv beta. rw variance. apply hasdef_ret.
Qed.
