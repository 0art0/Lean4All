(* Distributed under the terms of the MIT license. *)

(** * TemplateNestedKernel *)

(** The production environment checker with container-nested positivity.
    Recorded-prefix uniform parameters are checked per inductive body,
    behind the same positivity link as nested positivity
    ([TemplateNestedUniformPositivity]); soundness concludes
    well-formedness for [uniform_comparison_positivity_criterion]. This
    module proves soundness of accepted partial executions; definedness of
    every execution is a separate termination obligation. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICCumulativitySpec.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateNestedInductive TemplateNestedPositivityLinks TemplateDirectInductiveCorrectness TemplateDirectInductive TemplateDirectEnvCheck TemplateDirectDeclarationCheck TemplateDirectCheck TemplateDirectCheckCompleteness TemplateDirectConversionModel TemplateStaged.
From MetaRocq.PCUIC Require Import PCUICEnvUniverses.
From MetaRocq.TemplatePCUIC Require Import TemplateEnvWalk.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
Set Default Goal Selector "!".
Local Open Scope type_scope.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
 PCUICUniformParameters PCUICGuardSpecification PCUICPrimitiveFree
 PCUICPositivityDefault PCUICComparisonPositivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateDeclarationUniformityKernel
  TemplateDeclarationUniformity TemplateGuardSpecification TemplateDirectCheck
  TemplateDirectInductiveCorrectness TemplateNestedPositivityLinks.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require TemplateKernelView TemplateDirectInductive TemplateDirectEnvCheck TemplateDirectArityCheck TemplateStaged.
From MetaRocq.PCUIC Require PCUICEnvUniverses.
From MetaRocq.SafeChecker Require TemplateDirectKernelCompleteness TemplateDirectInductiveCorrectness TemplateDirectDeclarationCheck TemplateDirectCheckCompleteness TemplateDirectConversionModel.
From MetaRocq.TemplatePCUIC Require TemplateEnvWalk.
From MetaRocq.PCUIC Require PCUICIndProjCheck.
From MetaRocq.SafeChecker Require TemplateNestedInductive TemplateNestedPositivitySoundness TemplateNestedPositivityChecker TemplateDirectKernelEnvironment.
From MetaRocq.SafeChecker Require TemplateGuardSpecificationCompleteness.
From MetaRocq.TemplatePCUIC Require PCUICToTemplateVariance.
From Partial Require PFix.
From MetaRocq.PCUIC Require PCUICWeakeningEnvTyp.
Set Default Goal Selector "!".
From MetaRocq.SafeChecker Require Import TemplateNestedUniformPositivity.
From MetaRocq.PCUIC Require Import PCUICUniformPositivity.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Definition nested_kernel_environment sprop guard positivity :=
 direct_global_environment sprop (direct_completed_guard guard) (nested_inductive sprop guard positivity).

Section Correctness.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:GuardCheckerCorrect} guard
 (resources:direct_inductive_resources guard)
 positivity (psound:nested_positivity_sound positivity) (univs:ContextSet.t) (retro:Retroknowledge.t)
 (hunivs:on_global_univs univs).
Lemma nested_kernel_declaration_sound_with_inductive check_ind
 (inductive_sound : forall (Σ : global_env_ext) decls (formed : wf Σ)
   (translated : trans_global_decls Σ.1.(declarations) = Some decls)
   (hretroW : RetroknowledgeWellformed Σ) kn raw checked,
   direct_freshb kn decls = true ->
   raw.(Ast.Env.ind_universes) = Σ.2 ->
   check_ind (direct_raw_ext Σ decls) kn raw ↦ Some checked ->
   ∥ ∑ md, on_inductive (lift_typing typing) Σ kn md *
     (trans_minductive_body kn md = Some checked) * (md.(ind_universes) = Σ.2) *
     inductive_surface md ∥)
 ds decls
 (wfds:on_global_decls (lift_typing typing) univs retro ds)
 (translated:trans_global_decls ds=Some decls)
 (hretro:retroknowledge_wellformed_env (mk_global_env univs ds retro))
 (surface:surface_inductives (mk_global_env univs ds retro)) kn raw checked
 (execution:direct_global_declaration use_sprop (direct_completed_guard guard) check_ind
   univs retro decls kn raw ↦ Some checked) :
 ∥ ∑ d,on_global_decls_data (lift_typing typing) univs retro ds kn d *
   (trans_global_decl kn d=Some checked) *
   retroknowledge_wellformed_env (mk_global_env univs ((kn,d)::ds) retro) *
   surface_inductives (mk_global_env univs ((kn,d)::ds) retro) ∥.
Proof.
 destruct raw as [rawc|rawm].
 - destruct (direct_kernel_constant_correct_with guard resources check_ind univs retro hunivs
     ds decls wfds translated hretro surface kn rawc) as [result [computed sound]].
   assert (same : result = Some checked).
   { eapply direct_hasdef_unique; [exact computed|exact execution]. }
   now subst result.
 - unfold direct_global_declaration in execution. try rw direct_declaration_universes_prepare in execution. fold (on_udecl_dec univs) in execution.
   destruct(direct_freshb kn decls) eqn:rawFresh.
   2:{ destruct execution as [domain impossible]. discriminate(impossible domain). }
   pose proof (proj1 (direct_freshb_spec _ _ _ translated) rawFresh) as fresh.
   destruct(on_udecl_dec univs(raw_universes_decl (Ast.Env.InductiveDecl rawm))) as [udecl|bad].
   2:{ destruct execution as [domain impossible]. discriminate(impossible domain). }
   pose(Σ:=(mk_global_env univs ds retro,raw_universes_decl (Ast.Env.InductiveDecl rawm)):global_env_ext).
   assert(wfΣ:wf Σ) by exact(box hunivs,wfds).
   apply nested_direct_bind_some_inv in execution as [result [computed returned]].
   destruct returned as [domain finished]. specialize(finished domain). cbn in finished. injection finished as <-.
   destruct (inductive_sound Σ decls wfΣ translated (retroknowledge_wellformed_of_env Σ hretro)
     kn rawm result rawFresh eq_refl computed)
     as [[md [[[typed erased] equal] surfaceM]]].
   apply sq. exists(InductiveDecl md). split; [split; [split|]|]; cycle 3.
   { apply surface_inductives_cons; [exact surface|now intros ? [= <-]]. }
   + refine {|kn_fresh:=fresh; on_udecl_udecl:=_; on_global_decl_d:=_|}.
     * cbn. rw equal. exact udecl.
     * cbn. rw equal. exact typed.
   + cbn. now rw erased.
   + apply (retroknowledge_wellformed_cons _ _ _ _ _ hretro).
     intros tag cdecl _ e. discriminate e.
Qed.
Lemma nested_kernel_declaration_sound ds decls
 (wfds:on_global_decls (lift_typing typing) univs retro ds)
 (translated:trans_global_decls ds=Some decls)
 (hretro:retroknowledge_wellformed_env (mk_global_env univs ds retro))
 (surface:surface_inductives (mk_global_env univs ds retro)) kn raw checked
 (execution:direct_global_declaration use_sprop (direct_completed_guard guard) (nested_inductive use_sprop guard positivity)
   univs retro decls kn raw ↦ Some checked) :
 ∥ ∑ d,on_global_decls_data (lift_typing typing) univs retro ds kn d *
   (trans_global_decl kn d=Some checked) *
   retroknowledge_wellformed_env (mk_global_env univs ((kn,d)::ds) retro) *
   surface_inductives (mk_global_env univs ((kn,d)::ds) retro) ∥.
Proof.
 refine (nested_kernel_declaration_sound_with_inductive (nested_inductive use_sprop guard positivity)
   _ ds decls wfds translated hretro surface kn raw checked execution).
 intros Σ prefix formed erased retro_wf name block result _ own observed.
 exact (nested_inductive_sound guard resources positivity psound Σ prefix formed erased
   name block result own (hretroW := retro_wf) observed).
Qed.
Theorem nested_kernel_declarations_sound raws checked
 (execution:direct_global_declarations use_sprop (direct_completed_guard guard) (nested_inductive use_sprop guard positivity)
   univs retro raws ↦ Some checked) :
 ∥ ∑ ds,on_global_decls (lift_typing typing) univs retro ds * (trans_global_decls ds=Some checked) *
   retroknowledge_wellformed_env (mk_global_env univs ds retro) *
   surface_inductives (mk_global_env univs ds retro) ∥.
Proof.
 induction raws as [|[kn raw] rest ih] in checked,execution |- *.
 - destruct execution as [domain finished]. specialize(finished domain). cbn in finished. injection finished as <-.
   apply sq. exists []; split; [split; [split; [constructor|reflexivity]|apply retroknowledge_wellformed_nil]|].
   intros kn' m. discriminate.
 - cbn[direct_global_declarations] in execution.
   apply nested_direct_bind_some_inv in execution as [decls [computed remaining]].
   apply nested_direct_bind_some_inv in remaining as [head [accepted returned]].
   destruct returned as [domain finished]. specialize(finished domain). cbn in finished. injection finished as <-.
   destruct(ih decls computed) as [[ds [[[wfds translated] hretro] surface]]].
   destruct(nested_kernel_declaration_sound ds decls wfds translated hretro surface kn raw head accepted) as [[d [[[typed erased] hretro'] surface']]].
   apply sq. exists((kn,d)::ds). split; [split; [split; [constructor;assumption|now apply trans_global_declarations_cons]|exact hretro']|exact surface'].
Qed.
End Correctness.
Theorem nested_kernel_environment_sound {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:GuardCheckerCorrect} guard
 (resources:direct_inductive_resources guard) positivity (psound:nested_positivity_sound positivity) raw checked
 (execution:nested_kernel_environment use_sprop guard positivity raw ↦ Some checked) :
 ∥ ∑ Σ,(wf Σ * Box (trans_global_env Σ=Some checked)) * Box (retroknowledge_wellformed_env Σ) ∥.
Proof.
 unfold nested_kernel_environment,direct_global_environment in execution.
 destruct(on_global_univs_dec raw.(Ast.Env.universes)) as [univs|bad].
 2:{ destruct execution as [domain impossible]. discriminate(impossible domain). }
 apply nested_direct_bind_some_inv in execution as [decls [computed returned]].
 destruct returned as [domain finished]. specialize(finished domain). cbn in finished. injection finished as <-.
 destruct(nested_kernel_declarations_sound guard resources positivity psound raw.(Ast.Env.universes) raw.(Ast.Env.retroknowledge)
   univs raw.(Ast.Env.declarations) decls computed) as [[sources [[[wfdecls translated] hretro] _]]].
 apply sq. exists(mk_global_env raw.(Ast.Env.universes) sources raw.(Ast.Env.retroknowledge)). split; [split|exact (box hretro)].
 - exact(box univs,wfdecls).
 - apply box. unfold trans_global_env. cbn[declarations universes retroknowledge]. now rw translated.
Qed.


(** ** Refinement of definedness

    [nested_run_refines fine coarse]: every completed run of [coarse] is
    matched by a completed run of [fine] that either rejects or returns the
    same answer. A positivity check refining the base check
    ([nested_positivity_refines]) yields a kernel run refining the base
    kernel run; in particular the refined run is defined whenever the base
    run is. *)
From MetaRocq.SafeChecker Require Import TemplateUniformityPrimitives.
Import TemplateStaged TemplateDirectConversionModel TemplateDirectConstructorCheck TemplateDirectCheck TemplateDirectArityCheck TemplateIndCheck TemplateConversionEnvironmentModel TemplateNestedPositivitySoundness TemplateDirectInductiveCorrectness TemplateDirectEnvCheck TemplateDirectCheckCompleteness TemplateDirectCheckEliminations TemplateDirectInductive.
Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction.

Definition nested_run_refines {A} (fine coarse:partial(option A)) : Prop :=
 forall result, coarse ↦ result -> exists result', fine ↦ result' /\ (result' = None \/ result' = result).

Lemma nested_run_refines_refl {A} (p:partial(option A)) : nested_run_refines p p.
Proof. intros result run. exists result. split; [exact run|now right]. Qed.

Lemma nested_run_refines_bind {A B} (p' p:partial(option A)) (k' k:A->partial(option B))
 (prior:nested_run_refines p' p)
 (later:forall x, p ↦ Some x -> nested_run_refines (k' x) (k x)) :
 nested_run_refines (direct_bind p' k') (direct_bind p k).
Proof.
 intros result execution. unfold direct_bind in execution.
 apply nested_partial_bind_inv in execution as [answer [computed continued]].
 destruct(prior answer computed) as [answer' [computed' related]].
 destruct related as [same|same]; subst answer'.
 - exists None. split; [unfold direct_bind; eapply hasdef_bind;[exact computed'|apply hasdef_ret]|now left].
 - destruct answer as [x|].
   + destruct(later x computed result continued) as [result' [continued' related]].
     exists result'. split; [unfold direct_bind; eapply hasdef_bind;[exact computed'|exact continued']|exact related].
   + exists None. split; [unfold direct_bind; eapply hasdef_bind;[exact computed'|apply hasdef_ret]|now left].
Qed.

Lemma nested_run_refines_defined {A} (fine coarse:partial(option A)) :
 nested_run_refines fine coarse -> defined coarse -> defined fine.
Proof.
 intros refines domain.
 destruct(refines _ (proj2(hasdef_equiv _ _ domain) eq_refl)) as [result [[fine_domain _] _]].
 exact fine_domain.
Qed.

Section RefinedAssembly.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:GuardCheckerCorrect}
 (Σ:global_env_ext) (wfΣ:wf Σ){hretroW:RetroknowledgeWellformed Σ} (kernel:direct_kernel_assumptions)
 kn md (wfAr:wf(arities_env Σ kn md)) (fresh:lookup_env Σ kn=None)
 (ds:template_staged_declarations)
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some(staged_completed_view ds))
 (formed:on_inductive (lift_typing typing) Σ kn (arities_decl md)) (own:md.(ind_universes)=Σ.2)
 (fine coarse:nested_positivity_check) (refines:nested_positivity_refines fine coarse).
Lemma nested_finish_constructor_checks_refines rawmd i body raw datas
 (bodyValid:on_ind_body (lift_typing typing) Σ kn (arities_decl md) i (arities_body body))
 (evidence:All2 (direct_constructor_evidence (arities_env Σ kn md) kn #|md.(ind_bodies)| i
   (abstract_ind_instance md) md.(ind_params) body.(ind_indices) body.(ind_sort)) raw.(Ast.Env.ind_ctors) datas) :
 nested_run_refines
  (nested_finish_constructor_checks fine ds (nested_positivity_environment_of Σ.1) Σ kn (trans_mutual_signature md) rawmd i
   (trans_inductive_signature body) raw datas)
  (nested_finish_constructor_checks coarse ds (nested_positivity_environment_of Σ.1) Σ kn (trans_mutual_signature md) rawmd i
   (trans_inductive_signature body) raw datas).
Proof.
 intros result execution.
 unfold nested_finish_constructor_checks in execution |- *.
 rw (direct_arities_signature_counts Σ kn md formed) in execution |- *.
 apply nested_partial_bind_inv in execution as [positive [accepted finish]].
 destruct(direct_nested_constructor_evidence_list Σ kn md i body _ datas wfAr (ind_relevance_compat bodyValid) evidence)
   as [cds [[[[inputs _] _] _] shapes]].
 destruct(refines Σ wfΣ hretroW kernel kn md wfAr fresh (staged_completed_view ds) translated rawmd i _ cds
   inputs own (onNpars formed) shapes positive accepted) as [positive' [accepted' related]].
 destruct positive'.
 - rw (related eq_refl) in finish. exists result.
   split; [eapply hasdef_bind;[exact accepted'|exact finish]|now right].
 - exists None. split; [eapply hasdef_bind;[exact accepted'|apply hasdef_ret]|now left].
Qed.
End RefinedAssembly.

Section RefinedBody.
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
 (fine coarse:nested_positivity_check) (refines:nested_positivity_refines fine coarse).
Theorem nested_inductive_body_refines rawmd i body raw
 (bodyValid:on_ind_body (lift_typing typing) Σ kn (arities_decl md) i (arities_body body))
 (declared:declared_inductive (arities_env Σ kn md) (mkInd kn i) (arities_decl md) (arities_body body))
 (consistent:consistent_instance_ext (arities_env Σ kn md) md.(ind_universes) (abstract_ind_instance md))
 (params_identity:md.(ind_params)@[abstract_ind_instance md]=md.(ind_params))
 (indices_identity:body.(ind_indices)@[abstract_ind_instance md]=body.(ind_indices))
 (sort_identity:body.(ind_sort)@[abstract_ind_instance md]=body.(ind_sort))
 (wfparams:wf_local (arities_env Σ kn md) md.(ind_params))
 (wfindices:wf_local (arities_env Σ kn md) (md.(ind_params),,,body.(ind_indices))) :
 nested_run_refines
  (nested_inductive_body fine ds (nested_positivity_environment_of Σ.1) (global_ext_levels(arities_env Σ kn md)) (arities_env Σ kn md)
   valid_sort guard kn (trans_mutual_signature md) rawmd i (trans_inductive_signature body) raw)
  (nested_inductive_body coarse ds (nested_positivity_environment_of Σ.1) (global_ext_levels(arities_env Σ kn md)) (arities_env Σ kn md)
   valid_sort guard kn (trans_mutual_signature md) rawmd i (trans_inductive_signature body) raw).
Proof.
 unfold nested_inductive_body.
 apply nested_run_refines_bind; [apply nested_run_refines_refl|].
 intros datas typed.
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
 eapply (nested_finish_constructor_checks_refines Σ wfΣ kernel kn md wfAr fresh ds completed formed own
   fine coarse refines rawmd i body _ datas bodyValid).
 rw direct_staged_projection_metadata_ctors. exact evidence.
Qed.
End RefinedBody.

Section RefinedBodies.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:GuardCheckerCorrect} (Σ:global_env_ext) {hretroW : RetroknowledgeWellformed Σ} kn md
 (wfΣ:wf Σ) (wfAr:wf(arities_env Σ kn md)) (own:md.(ind_universes)=Σ.2) (fresh:lookup_env Σ kn=None)
 (kernel:direct_kernel_assumptions)
 (hInj:DeepTypeCtorInjStatement(arities_env Σ kn md)) (hNorm:TypingCertificates.DeepNormalizationIn(arities_env Σ kn md))
 (hComparison:DeclarativeComparisonInjectivity(arities_env Σ kn md))
 ds (translated:staged_declarations_translation (arities_env Σ kn md).1.(declarations) ds)
 (completed:trans_global_decls Σ.1.(declarations)=Some(staged_completed_view ds))
 (valid_sort:sort->bool) (sorts:forall s,valid_sort s=true <-> wf_sort(arities_env Σ kn md) s)
 guard (guarded:direct_recursive_guard_spec (Σ:=arities_env Σ kn md) guard)
 (fine coarse:nested_positivity_check) (refines:nested_positivity_refines fine coarse).
Theorem nested_inductive_bodies_refines rawmd i bodies raws
 (selected:Alli (fun j body=>nth_error md.(ind_bodies) j=Some body) i bodies) :
 nested_run_refines
  (nested_inductive_bodies fine ds (nested_positivity_environment_of Σ.1) (global_ext_levels(arities_env Σ kn md)) (arities_env Σ kn md)
   valid_sort guard kn (trans_mutual_signature md) rawmd i (map trans_inductive_signature bodies) raws)
  (nested_inductive_bodies coarse ds (nested_positivity_environment_of Σ.1) (global_ext_levels(arities_env Σ kn md)) (arities_env Σ kn md)
   valid_sort guard kn (trans_mutual_signature md) rawmd i (map trans_inductive_signature bodies) raws).
Proof.
 induction selected as [i|i body bodies found selected ih] in raws |- *;
   destruct raws as [|raw raws]; cbn [map nested_inductive_bodies]; try apply nested_run_refines_refl.
 apply nested_run_refines_bind.
 - destruct(direct_pending_metadata Σ kn md wfΣ wfAr own i body found)
     as [[valid declared consistent parameters indices sort wfparams wfindices]].
   exact(nested_inductive_body_refines Σ kn md wfΣ wfAr fresh kernel hInj hNorm hComparison
     ds translated completed valid_sort sorts guard guarded (direct_arities_formation Σ kn md own wfAr) own fine coarse refines
     rawmd i body raw valid declared consistent parameters indices sort wfparams wfindices).
 - intros head _. apply nested_run_refines_bind; [exact(ih raws)|].
   intros. apply nested_run_refines_refl.
Qed.
End RefinedBodies.

Theorem nested_inductive_refines {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:GuardCheckerCorrect} guard
 (resources:direct_inductive_resources guard) fine coarse (refines:nested_positivity_refines fine coarse)
 (Σ:global_env_ext) {hretroW : RetroknowledgeWellformed Σ} decls
 (wfΣ:wf Σ) (translated:trans_global_decls Σ.1.(declarations)=Some decls)
 kn raw (own:raw.(Ast.Env.ind_universes)=Σ.2) :
 nested_run_refines (nested_inductive use_sprop guard fine (direct_raw_ext Σ decls) kn raw)
   (nested_inductive use_sprop guard coarse (direct_raw_ext Σ decls) kn raw).
Proof.
 assert (kernel : direct_kernel_assumptions).
 { destruct resources as [injectivity normalization comparison guarded].
   exact {| kernel_injectivity := injectivity; kernel_normalization := normalization;
     kernel_comparison := comparison |}. }
 destruct resources as [injectivity normalization comparison guarded].
 destruct(injectivity Σ wfΣ) as [hInj],(normalization Σ wfΣ) as [hNorm],(comparison Σ wfΣ) as [hComparison].
 pose proof(prefix:=staged_translation_completed _ _ translated).
 pose proof (guarded Σ _ wfΣ prefix) as guardPrefix.
 unfold nested_inductive,nested_inductive_with_arities,direct_raw_ext,direct_prefix. cbv zeta. cbn.
 unfold direct_arities_worker, direct_prepared_arities_worker. rw direct_arities_with_prepared_universes. rw own.
 apply nested_run_refines_bind; [apply nested_run_refines_refl|].
 intros signature arities.
 apply nested_run_refines_bind; [|intros; apply nested_run_refines_refl].
 rw !nested_prepared_inductive_bodies_prepare.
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
 rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_summary_translated _ _ translated) in arities.
 pose proof(direct_hasdef_unique _ _ _ computed arities) as same_result. subst result.
 destruct accepted as [[md [[[wfAr erased] sameUniverses] surfaceMd]]]. subst signature.
 pose proof(pending:=stage_arities_translation Σ decls kn md translated).
 destruct(injectivity _ wfAr) as [hInjAr],(normalization _ wfAr) as [hNormAr],
   (comparison _ wfAr) as [hComparisonAr].
 pose proof (guarded _ _ wfAr pending) as guardPending.
 assert(prefixCompleted:trans_global_decls Σ.1.(declarations)=
   Some(staged_completed_view(stage_arities decls kn (trans_mutual_signature md)))).
 { rw(nested_staged_completed_prefix decls kn _ rawFresh). exact translated. }
 exact(nested_inductive_bodies_refines Σ kn md wfΣ wfAr sameUniverses fresh
   kernel hInjAr hNormAr hComparisonAr _ pending prefixCompleted
   (direct_sortb use_sprop (global_ext_levels(arities_env Σ kn md)))
   (direct_sortb_spec(arities_env Σ kn md)) _ guardPending fine coarse refines raw 0 md.(ind_bodies) raw.(Ast.Env.ind_bodies)
   (direct_all_bodies_selected md.(ind_bodies))).
Qed.

Section RefinedEnvironment.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:GuardCheckerCorrect} guard
 (resources:direct_inductive_resources guard)
 fine coarse (refines:nested_positivity_refines fine coarse) (psound:nested_positivity_sound coarse)
 (univs:ContextSet.t) (retro:Retroknowledge.t) (hunivs:on_global_univs univs).
Lemma nested_declaration_refines ds decls
 (wfds:on_global_decls (lift_typing typing) univs retro ds)
 (translated:trans_global_decls ds=Some decls)
 (hretro:retroknowledge_wellformed_env (mk_global_env univs ds retro)) kn raw :
 nested_run_refines
  (direct_global_declaration use_sprop (direct_completed_guard guard) (nested_inductive use_sprop guard fine) univs retro decls kn raw)
  (direct_global_declaration use_sprop (direct_completed_guard guard) (nested_inductive use_sprop guard coarse) univs retro decls kn raw).
Proof.
 destruct raw as [rawc|rawm]; [apply nested_run_refines_refl|].
 unfold direct_global_declaration. cbv zeta beta.
 destruct(direct_freshb kn decls); [|apply nested_run_refines_refl].
 match goal with |- nested_run_refines (if ?c then _ else _) _ => destruct c end; [|apply nested_run_refines_refl].
 apply nested_run_refines_bind; [|intros; apply nested_run_refines_refl].
 pose(Σ:=(mk_global_env univs ds retro,raw_universes_decl (Ast.Env.InductiveDecl rawm)):global_env_ext).
 assert(wfΣ:wf Σ) by exact(box hunivs,wfds).
 exact(nested_inductive_refines (hretroW:=retroknowledge_wellformed_of_env Σ hretro) guard resources fine coarse refines
   Σ decls wfΣ translated kn rawm eq_refl).
Qed.

Lemma nested_declarations_refines raws :
 nested_run_refines
  (direct_global_declarations use_sprop (direct_completed_guard guard) (nested_inductive use_sprop guard fine) univs retro raws)
  (direct_global_declarations use_sprop (direct_completed_guard guard) (nested_inductive use_sprop guard coarse) univs retro raws).
Proof.
 induction raws as [|[kn raw] rest ih]; [apply nested_run_refines_refl|].
 cbn[direct_global_declarations]. apply nested_run_refines_bind; [exact ih|].
 intros decls computed.
 destruct(nested_kernel_declarations_sound guard resources coarse psound univs retro hunivs rest decls computed)
   as [[ds [[[wfds translated] hretro] _]]].
 apply nested_run_refines_bind; [exact(nested_declaration_refines ds decls wfds translated hretro kn raw)|].
 intros. apply nested_run_refines_refl.
Qed.
End RefinedEnvironment.

Theorem nested_kernel_environment_refines {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:GuardCheckerCorrect} guard
 (resources:direct_inductive_resources guard)
 fine coarse (refines:nested_positivity_refines fine coarse) (psound:nested_positivity_sound coarse) raw :
 nested_run_refines (nested_kernel_environment use_sprop guard fine raw) (nested_kernel_environment use_sprop guard coarse raw).
Proof.
 unfold nested_kernel_environment, direct_global_environment.
 destruct(on_global_univs_dec raw.(Ast.Env.universes)) as [univs|bad]; [|apply nested_run_refines_refl].
 apply nested_run_refines_bind; [|intros; apply nested_run_refines_refl].
 exact(nested_declarations_refines guard resources fine coarse refines psound _ _ univs raw.(Ast.Env.declarations)).
Qed.

(** ** Uniform simulation

    An accepted run of the base check whose output passes the
    recorded-prefix uniform-parameter validation is also an accepted run of
    the uniform check, with the same output. The uniform check is applied to
    exactly the constructors the output block records, against the same
    prefix, constraints and staged signature. *)
From MetaRocq.SafeChecker Require Import TemplateUniformityPrimitives.
Import PCUICToTemplateVariance TemplateDirectInductive TemplateDirectCheck TemplateDirectEnvCheck TemplateStaged
  TemplateDeclarationUniformity TemplateNestedUniformPositivity.

Section UniformSimulation.
Context (base:nested_positivity_check).

Lemma nested_finish_output_shape positivity ds env prepared kn signature rawmd i body raw datas out :
 nested_prepared_finish_constructor_checks positivity ds env prepared kn signature rawmd i body raw datas ↦ Some out ->
 out=direct_finished_body body raw datas.
Proof.
 unfold nested_prepared_finish_constructor_checks. intro execution.
 apply uniform_bind_observation in execution as [positive [_ rest]].
 unfold direct_prepared_finish_constructor_metadata in rest.
 destruct (_ && _ && _); apply uniform_return_observation in rest; [now injection rest|discriminate].
Qed.

Lemma nested_uniform_finish_simulation ds env prepared kn signature rawmd i body raw datas out
 (execution:nested_prepared_finish_constructor_checks base ds env prepared kn signature rawmd i body raw datas ↦ Some out)
 (accepted:declaration_uniform_signature_constructors (staged_completed_view ds) env kn signature i
   out.(Ast.Env.ind_ctors) ↦ true) :
 nested_prepared_finish_constructor_checks (nested_uniform_positivity_check base) ds env prepared kn signature rawmd i
   body raw datas ↦ Some out.
Proof.
 pose proof (nested_finish_output_shape _ _ _ _ _ _ _ _ _ _ _ _ execution) as shape. subst out.
 unfold nested_prepared_finish_constructor_checks in execution |- *.
 apply uniform_bind_observation in execution as [[|] [first rest]].
 2:{ unfold direct_prepared_finish_constructor_metadata in rest. cbn in rest.
     apply uniform_return_observation in rest. discriminate. }
 eapply hasdef_bind; [|exact rest].
 unfold nested_uniform_positivity_check. eapply hasdef_bind; [exact first|exact accepted].
Qed.

Lemma nested_body_output_shape positivity ds env levels prepared valid_sort guard kn signature rawmd i body raw out :
 nested_prepared_inductive_body positivity ds env levels prepared valid_sort guard kn signature rawmd i body raw ↦ Some out ->
 completed_inductive_signature out=body.
Proof.
 unfold nested_prepared_inductive_body. intro execution.
 apply nested_direct_bind_some_inv in execution as [datas [_ finish]].
 rw (nested_finish_output_shape _ _ _ _ _ _ _ _ _ _ _ _ finish). now destruct body.
Qed.

Lemma nested_uniform_body_simulation ds env levels prepared valid_sort guard kn signature rawmd i body raw out
 (execution:nested_prepared_inductive_body base ds env levels prepared valid_sort guard kn signature rawmd i body raw ↦ Some out)
 (accepted:declaration_uniform_signature_constructors (staged_completed_view ds) env kn signature i
   out.(Ast.Env.ind_ctors) ↦ true) :
 nested_prepared_inductive_body (nested_uniform_positivity_check base) ds env levels prepared valid_sort guard kn
   signature rawmd i body raw ↦ Some out.
Proof.
 unfold nested_prepared_inductive_body in execution |- *.
 apply nested_direct_bind_some_inv in execution as [datas [typed finish]].
 eapply direct_bind_some; [exact typed|].
 exact (nested_uniform_finish_simulation _ _ _ _ _ _ _ _ _ _ _ finish accepted).
Qed.

Lemma nested_bodies_output_shape positivity ds env levels prepared valid_sort guard kn signature rawmd i bodies raws outs :
 nested_prepared_inductive_bodies positivity ds env levels prepared valid_sort guard kn signature rawmd i bodies raws ↦ Some outs ->
 map completed_inductive_signature outs=bodies.
Proof.
 induction bodies as [|body bodies ih] in i, raws, outs |- *; destruct raws as [|raw raws];
   cbn [nested_prepared_inductive_bodies]; intro execution;
   try (apply uniform_return_observation in execution; injection execution as <-; reflexivity);
   try (apply uniform_return_observation in execution; discriminate).
 apply nested_direct_bind_some_inv in execution as [out [head tail]].
 apply nested_direct_bind_some_inv in tail as [rest [tail returned]].
 apply uniform_return_observation in returned. injection returned as <-.
 cbn. rw (nested_body_output_shape _ _ _ _ _ _ _ _ _ _ _ _ _ _ head) (ih _ _ _ tail). reflexivity.
Qed.

Lemma nested_uniform_bodies_simulation ds env levels prepared valid_sort guard kn signature rawmd i bodies raws outs
 (execution:nested_prepared_inductive_bodies base ds env levels prepared valid_sort guard kn signature rawmd i bodies raws ↦ Some outs)
 (accepted:forall j out,nth_error outs j=Some out ->
   declaration_uniform_signature_constructors (staged_completed_view ds) env kn signature (i+j)
     out.(Ast.Env.ind_ctors) ↦ true) :
 nested_prepared_inductive_bodies (nested_uniform_positivity_check base) ds env levels prepared valid_sort guard kn
   signature rawmd i bodies raws ↦ Some outs.
Proof.
 induction bodies as [|body bodies ih] in i, raws, outs, execution, accepted |- *; destruct raws as [|raw raws];
   cbn [nested_prepared_inductive_bodies] in execution |- *; try exact execution.
 apply nested_direct_bind_some_inv in execution as [out [head tail]].
 apply nested_direct_bind_some_inv in tail as [rest [tail returned]].
 apply uniform_return_observation in returned. injection returned as <-.
 eapply direct_bind_some.
 { apply (nested_uniform_body_simulation _ _ _ _ _ _ _ _ _ _ _ _ _ head).
   pose proof (accepted 0 out eq_refl) as first. now rw Nat.add_0_r in first. }
 eapply direct_bind_some; [|apply hasdef_ret].
 apply (ih (S i) raws rest tail). intros j member found.
 pose proof (accepted (S j) member found) as next. rw Nat.add_succ_r in next. exact next.
Qed.

Lemma completed_finished_block signature bodies
 (shape:map completed_inductive_signature bodies=signature.(signature_bodies)) :
 completed_mutual_signature (direct_finished_block signature bodies)=signature.
Proof. destruct signature. cbn in *. unfold completed_mutual_signature. cbn. now rw shape. Qed.

Lemma declaration_uniform_constructors_signature_accept declarations environment kn md i constructors :
 declaration_uniform_constructors declarations environment kn md i constructors ↦ true ->
 declaration_uniform_signature_constructors declarations environment kn (completed_mutual_signature md) i
   constructors ↦ true.
Proof.
 intro execution. apply declaration_uniform_signature_constructors_accept. intros cd present.
 rw -declaration_uniform_constructor_signature.
 exact (declaration_uniform_constructors_observations _ _ _ _ _ _ execution cd present).
Qed.

Lemma nested_uniform_inductive_simulation sprop guard (env:Ast.Env.global_env_ext) kn raw out
 (fresh:direct_freshb kn env.1.(Ast.Env.declarations)=true)
 (execution:nested_inductive sprop guard base env kn raw ↦ Some out)
 (accepted:declaration_uniform_block env.1.(Ast.Env.declarations)
   {| nested_global_constraints:=env.1.(Ast.Env.universes).2;
      nested_retroknowledge:=env.1.(Ast.Env.retroknowledge) |} kn out ↦ true) :
 nested_inductive sprop guard (nested_uniform_positivity_check base) env kn raw ↦ Some out.
Proof.
 unfold nested_inductive,nested_inductive_with_arities in execution |- *. cbv zeta in execution |- *.
 apply nested_direct_bind_some_inv in execution as [signature [arity rest]].
 apply nested_direct_bind_some_inv in rest as [bodies [checked final]].
 destruct (template_variance_okb (direct_finished_block signature bodies)) eqn:variance;
   apply uniform_return_observation in final; [|discriminate]. injection final as <-.
 pose proof (nested_bodies_output_shape _ _ _ _ _ _ _ _ _ _ _ _ _ _ checked) as shape.
 eapply direct_bind_some; [exact arity|].
 eapply (direct_bind_some _ _ bodies); [apply (nested_uniform_bodies_simulation _ _ _ _ _ _ _ _ _ _ _ _ _ checked)|cbv beta; rw variance; apply hasdef_ret].
 intros j out member. rw (nested_staged_completed_prefix _ kn signature fresh).
 unfold declaration_uniform_block in accepted. cbn [Ast.Env.ind_npars_rec Ast.Env.ind_npars direct_finished_block] in accepted.
 destruct (Nat.leb _ _); [|apply uniform_return_observation in accepted; discriminate].
 pose proof (declaration_uniform_bodies_observed _ _ _ _ _ _ accepted j out member) as constructors.
 apply declaration_uniform_constructors_signature_accept in constructors.
 rw (completed_finished_block signature bodies shape) in constructors. exact constructors.
Qed.

Lemma nested_uniform_declaration_simulation sprop guard iguard univs retro decls kn raw out
 (execution:direct_global_declaration sprop guard (nested_inductive sprop iguard base) univs retro decls kn raw ↦ Some out)
 (accepted:match out with
   | Ast.Env.InductiveDecl md =>
     declaration_uniform_block decls {| nested_global_constraints:=univs.2; nested_retroknowledge:=retro |} kn md ↦ true
   | Ast.Env.ConstantDecl _ => True end) :
 direct_global_declaration sprop guard (nested_inductive sprop iguard (nested_uniform_positivity_check base))
   univs retro decls kn raw ↦ Some out.
Proof.
 unfold direct_global_declaration in execution |- *. cbv zeta in execution |- *.
 revert execution. destruct (direct_freshb kn decls) eqn:fresh;
   [|intros [domain impossible]; discriminate (impossible domain)].
 match goal with |- context[if ?test then _ else _] => destruct test end;
   [|intros [domain impossible]; discriminate (impossible domain)].
 destruct raw as [rawc|rawm]; [exact id|]. intro execution.
 apply nested_direct_bind_some_inv in execution as [checked [computed returned]].
 apply uniform_return_observation in returned. injection returned as <-.
 eapply direct_bind_some; [|apply hasdef_ret].
 exact (nested_uniform_inductive_simulation _ _ (direct_prefix univs retro decls, raw_universes_decl (Ast.Env.InductiveDecl rawm)) _ _ _ fresh computed accepted).
Qed.

Lemma nested_uniform_declarations_simulation sprop guard iguard univs retro raws outs
 (execution:direct_global_declarations sprop guard (nested_inductive sprop iguard base) univs retro raws ↦ Some outs)
 (accepted:declaration_uniform_environment_observations
   {| nested_global_constraints:=univs.2; nested_retroknowledge:=retro |} outs) :
 direct_global_declarations sprop guard (nested_inductive sprop iguard (nested_uniform_positivity_check base))
   univs retro raws ↦ Some outs.
Proof.
 induction raws as [|[kn raw] rest ih] in outs, execution, accepted |- *; [exact execution|].
 cbn [direct_global_declarations] in execution |- *.
 apply nested_direct_bind_some_inv in execution as [decls [computed remaining]].
 apply nested_direct_bind_some_inv in remaining as [head [declared returned]].
 apply uniform_return_observation in returned. injection returned as <-.
 destruct accepted as [prefix current].
 eapply direct_bind_some; [exact (ih decls computed prefix)|].
 eapply direct_bind_some; [|apply hasdef_ret].
 apply (nested_uniform_declaration_simulation _ _ _ _ _ _ _ _ _ declared).
 destruct head; exact current.
Qed.

Theorem nested_uniform_environment_simulation sprop guard raw checked
 (execution:nested_kernel_environment sprop guard base raw ↦ Some checked)
 (validated:declaration_uniform_environment_observations
   {| nested_global_constraints:=checked.(Ast.Env.universes).2;
      nested_retroknowledge:=checked.(Ast.Env.retroknowledge) |} checked.(Ast.Env.declarations)) :
 nested_kernel_environment sprop guard (nested_uniform_positivity_check base) raw ↦ Some checked.
Proof.
 unfold nested_kernel_environment, direct_global_environment in execution |- *.
 revert execution. destruct (on_global_univs_dec _);
   [|intros [domain impossible]; discriminate (impossible domain)]. intro execution.
 apply nested_direct_bind_some_inv in execution as [decls [computed returned]].
 apply uniform_return_observation in returned. injection returned as <-.
 eapply direct_bind_some; [|apply hasdef_ret].
 exact (nested_uniform_declarations_simulation _ _ _ _ _ _ _ computed validated).
Qed.
End UniformSimulation.

(** ** Public partial API

    The production kernel checks nested positivity and recorded-prefix
    uniform parameters in one per-body positivity link
    ([template_uniform_positivity_check]). Running the checker does not
    require a kernel certificate or a proof that this input terminates.
    [None] is a completed refusal; absence of a result is not [None]. *)
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateDirectInductiveCorrectness.
(** The Template guard specifications do not read the positivity criterion. *)
Definition uniform_guard_coincide {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}{tgc:TemplateGuardChecker}
 (tgco:@TemplateGuardCoincide cf gc pcuic_positivity_criterion _ tgc) :
 @TemplateGuardCoincide cf gc (uniform_comparison_positivity_criterion (convSpec0 typing))
   uniform_comparison_positivity_stable tgc.
Proof.
 destruct tgco as [[fixes] [cofixes]]. constructor; constructor; [exact fixes|exact cofixes].
Defined.
Definition uniform_guard_obligations {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}{tgc:TemplateGuardChecker}
 (tgob:@TemplateGuardObligations cf gc pcuic_positivity_criterion _ tgc) :
 @TemplateGuardObligations cf gc (uniform_comparison_positivity_criterion (convSpec0 typing))
   uniform_comparison_positivity_stable tgc.
Proof. destruct tgob as [obligations]. constructor. exact obligations. Defined.

Definition run_template_nested_kernel_environment {tgc:TemplateGuardChecker}
 sprop raw : partial (option Ast.Env.global_env) :=
 nested_kernel_environment sprop template_recursive_guard template_uniform_positivity_check raw.

Theorem run_template_nested_kernel_environment_uniform_sound {gc:GuardChecker}{tgc:TemplateGuardChecker}
 sprop raw(certificate:direct_kernel_environment_certificate sprop)checked:
 run_template_nested_kernel_environment sprop raw ↦ Some checked ->
 ∥∑ (cf:checker_flags)Σ,
 @wf (uniform_comparison_positivity_criterion(convSpec0 typing)) cf gc Σ *
 Box (trans_global_env Σ=Some checked)∥.
Proof.
 intro computed. destruct certificate as [cf gcc tgco tgob -> assumptions].
 destruct(nested_kernel_environment_sound (pc:=uniform_comparison_positivity_criterion (convSpec0 typing))
   (pst:=uniform_comparison_positivity_stable) template_recursive_guard
   (template_guard_resources (pc:=uniform_comparison_positivity_criterion (convSpec0 typing)) (pst:=uniform_comparison_positivity_stable) (gcc:=gcc) (tgco:=uniform_guard_coincide tgco) (tgob:=uniform_guard_obligations tgob) (uniform_kernel_assumptions (gcc:=gcc) assumptions))
   template_uniform_positivity_check template_uniform_positivity_sound raw checked computed)
   as [[Σ [[wellformed translated] _]]].
 apply sq. exists cf,Σ. now split.
Qed.

Theorem run_template_nested_kernel_environment_sound {gc:GuardChecker} {tgc:TemplateGuardChecker}
 sprop raw (certificate:direct_kernel_environment_certificate sprop) checked :
 run_template_nested_kernel_environment sprop raw ↦ Some checked ->
 ∥ ∑ (cf:checker_flags) Σ,wf Σ * Box (trans_global_env Σ=Some checked) ∥.
Proof.
 intro computed.
 destruct(run_template_nested_kernel_environment_uniform_sound sprop raw certificate checked computed)
   as [[cf [Σ [wellformed translated]]]].
 apply sq. exists cf,Σ. split; [exact (wf_uniform_production _ wellformed)|exact translated].
Qed.

(** Criterion-generic acceptance: see
    [check_template_kernel_environment_criterion_sound]. *)
Theorem run_template_nested_kernel_environment_criterion_sound {gc:GuardChecker} {tgc:TemplateGuardChecker}
 {pc:PositivityCriterion} (accepts:forall cf,@accepts_production_positivity cf gc pc)
 sprop raw (certificate:direct_kernel_environment_certificate sprop) checked :
 run_template_nested_kernel_environment sprop raw ↦ Some checked ->
 ∥ ∑ (cf:checker_flags) Σ,@wf pc cf gc Σ * (trans_global_env Σ=Some checked) ∥.
Proof.
 intro computed.
 destruct(run_template_nested_kernel_environment_sound sprop raw certificate checked computed) as [[cf [Σ [wfΣ [translated]]]]].
 apply sq. exists cf,Σ. split;[exact(wf_production_transfer(accepts cf) Σ wfΣ)|exact translated].
Qed.

(** Compatibility value API for callers that already have definedness of
    this particular run. This is not the entry point for arbitrary inputs;
    erasing its proof arguments does not discharge their logical obligations. *)
Definition check_template_nested_kernel_environment {gc:GuardChecker} {tgc:TemplateGuardChecker}
 sprop raw (_:direct_kernel_environment_certificate sprop)
 (terminates:defined(run_template_nested_kernel_environment sprop raw)) : option Ast.Env.global_env :=
 value (run_template_nested_kernel_environment sprop raw) terminates.
Theorem check_template_nested_kernel_environment_sound {gc:GuardChecker} {tgc:TemplateGuardChecker}
 sprop raw certificate terminates checked :
 check_template_nested_kernel_environment sprop raw certificate terminates=Some checked ->
 ∥ ∑ (cf:checker_flags) Σ,wf Σ * Box (trans_global_env Σ=Some checked) ∥.
Proof.
 intro accepted. pose proof(computed:=proj2(hasdef_equiv _ _ terminates) accepted).
 exact(run_template_nested_kernel_environment_sound sprop raw certificate checked computed).
Qed.

(** Acceptance of the production kernel, through its base check. *)
Theorem run_template_nested_kernel_environment_acceptance {tgc:TemplateGuardChecker} sprop raw checked:
 nested_kernel_environment sprop template_recursive_guard template_nested_positivity_check raw ↦ Some checked ->
 declaration_uniform_environment_observations
   {| nested_global_constraints:=checked.(Ast.Env.universes).2;
      nested_retroknowledge:=checked.(Ast.Env.retroknowledge) |} checked.(Ast.Env.declarations) ->
 run_template_nested_kernel_environment sprop raw ↦ Some checked.
Proof. exact (nested_uniform_environment_simulation _ sprop _ raw checked). Qed.

(** * TemplateNestedKernelView *)

(** Successful nested checks have the same syntactic view as ordinary checks.
    Only the acceptance predicate for positivity changes. No termination
    hypothesis is needed to invert an accepted partial execution. *)
Import utils.
Import config BasicAst Universes.
Import TemplateKernelView TemplateNestedPositivityLinks TemplateDirectInductive TemplateDirectEnvCheck TemplateDirectArityCheck TemplateDirectCheck TemplateStaged TemplateGuardSpecification PCUICEnvUniverses.
Import Util Partial.
Import ssreflect ssrbool.
Import PCUICToTemplateVariance.
Import TemplateDeclarationUniformity.
Set Default Goal Selector "!".

Lemma nested_kernel_inductive_bodies_inv positivity ds prefix levels constraints valid_sort guard kn signature rawmd i
    bodies raws checked :
  nested_inductive_bodies positivity ds prefix levels constraints valid_sort guard kn signature rawmd i bodies raws ↦ Some checked ->
  checked = kernel_bodies_view ds (direct_instanceb levels constraints) kn
    #|signature.(signature_bodies)| #|signature.(signature_params)|
    (Instance.of_level_instance (abstract_instance signature.(signature_universes)))
    signature.(signature_params) signature.(signature_npars) signature.(signature_finite) i bodies raws.
Proof.
  induction bodies as [|body bodies ih] in i, raws, checked |- *; destruct raws as [|raw raws];
    cbn [nested_inductive_bodies kernel_bodies_view]; intros h;
    try kernel_none.
  - apply kernel_ret_inv in h. now injection h as <-.
  - apply kernel_direct_bind_inv in h as [one [hone h]].
    apply kernel_direct_bind_inv in h as [rest [hrest h]].
    apply kernel_ret_inv in h. injection h as <-. f_equal; [|exact (ih _ _ _ hrest)].
    unfold nested_inductive_body in hone.
    apply kernel_direct_bind_inv in hone as [datas [hdatas hone]].
    unfold nested_finish_constructor_checks in hone.
    apply kernel_bind_inv in hone as [positive [_ hone]].
    unfold direct_finish_constructor_metadata, direct_prepared_finish_constructor_metadata in hone.
    destruct (_ && _ && _); [|kernel_none].
    apply kernel_ret_inv in hone. injection hone as <-.
    pose proof (samectors := kernel_staged_constructors_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdatas).
    unfold direct_finished_body, kernel_body_view, direct_staged_projection_metadata.
    rw samectors.
    unfold TemplateDirectInductive.ninds, TemplateDirectInductive.params, TemplateDirectInductive.u.
    f_equal. unfold direct_projection_metadata.
    match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
Qed.

Lemma nested_kernel_inductive_inv sprop guard positivity (env : Ast.Env.global_env_ext) kn raw checked :
  nested_inductive sprop guard positivity env kn raw ↦ Some checked ->
  checked = kernel_inductive_view env.1.(Ast.Env.universes) env.1.(Ast.Env.declarations) kn raw /\
  kernel_decl_ok (Ast.Env.InductiveDecl raw).
Proof.
  unfold nested_inductive,nested_inductive_with_arities. cbv zeta.
  unfold direct_arities_worker, direct_prepared_arities_worker. rw direct_arities_with_prepared_universes. intros h.
  apply kernel_direct_bind_inv in h as [signature [hsignature h]].
  apply kernel_arities_inv in hsignature as [-> hok].
  apply kernel_direct_bind_inv in h as [bodies [hbodies h]].
  rw nested_prepared_inductive_bodies_prepare in hbodies.
  destruct (template_variance_okb _); [|kernel_none].
  apply kernel_ret_inv in h. injection h as <-.
  apply (nested_kernel_inductive_bodies_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _) in hbodies as ->. split; [reflexivity|exact hok].
Qed.

Lemma nested_kernel_global_declaration_inv sprop guard iguard positivity univs retro decls kn raw d :
  direct_global_declaration sprop guard (nested_inductive sprop iguard positivity) univs retro decls kn raw ↦ Some d ->
  d = kernel_decl_view univs retro decls kn raw /\ kernel_decl_ok raw.
Proof.
  unfold direct_global_declaration. try rw direct_declaration_universes_prepare. fold (on_udecl_dec univs). intros h.
  destruct (direct_freshb _ _); [|kernel_none].
  destruct (on_udecl_dec _ _); [|kernel_none].
  destruct raw as [c|m].
  - cbn [kernel_decl_view]. destruct (direct_registered_tags retro kn).
    + apply kernel_direct_bind_inv in h as [? [_ h]].
      apply kernel_ret_inv in h. injection h as <-. split; [rw direct_constant_view_shared_eq; reflexivity|exact I].
    + destruct forallb; [|kernel_none].
      apply kernel_ret_inv in h. injection h as <-. split; [reflexivity|exact I].
  - apply kernel_direct_bind_inv in h as [checked [hchecked h]].
    apply kernel_ret_inv in h. injection h as <-.
    apply nested_kernel_inductive_inv in hchecked as [-> hok]. split; [reflexivity|exact hok].
Qed.

Lemma nested_kernel_global_declarations_inv sprop guard iguard positivity univs retro raws ds :
  direct_global_declarations sprop guard (nested_inductive sprop iguard positivity) univs retro raws ↦ Some ds ->
  ds = kernel_decls_view univs retro raws /\ Forall (fun kd => kernel_decl_ok kd.2) raws.
Proof.
  induction raws as [|[kn raw] rest ih] in ds |- *; cbn [direct_global_declarations kernel_decls_view].
  - intros h. apply kernel_ret_inv in h. injection h as <-. split; [reflexivity|constructor].
  - intros h. apply kernel_direct_bind_inv in h as [decls [hdecls h]].
    apply ih in hdecls as [-> hok].
    apply kernel_direct_bind_inv in h as [d [hd h]].
    apply kernel_ret_inv in h. injection h as <-.
    apply nested_kernel_global_declaration_inv in hd as [-> hd]. split; [reflexivity|now constructor].
Qed.

Lemma nested_kernel_environment_inv sprop guard positivity raw Σt :
  nested_kernel_environment sprop guard positivity raw ↦ Some Σt -> Σt = kernel_env_view raw /\ kernel_env_ok raw.
Proof.
  unfold nested_kernel_environment, direct_global_environment. intros h.
  destruct (on_global_univs_dec _); [|kernel_none].
  apply kernel_direct_bind_inv in h as [ds [hds h]].
  apply kernel_ret_inv in h. injection h as <-.
  apply nested_kernel_global_declarations_inv in hds as [-> hok]. split; [reflexivity|exact hok].
Qed.


Theorem run_template_nested_kernel_environment_view {tgc : TemplateGuardChecker}
    sprop raw checked :
  run_template_nested_kernel_environment sprop raw ↦ Some checked ->
  checked = kernel_env_view raw /\ kernel_env_ok raw.
Proof.
 intro computed. exact (nested_kernel_environment_inv _ _ _ _ _ computed).
Qed.

(** * TemplateNestedKernelExecution *)

(** Completed checking of a well-formed nested environment returns its exact
    erasure. The public API also requires successful recorded-prefix validation.
    The core completeness result is retained separately. Definedness is supplied separately; all typing/normalization and guard
    resources are the existing kernel contract. *)
Import PCUICPrimitiveFree.
Import TemplateDirectKernelCompleteness.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping.
Import PCUICToTemplate.
Import TemplateGuardSpecification TemplateDirectInductiveCorrectness TemplateDirectInductive TemplateDirectEnvCheck TemplateDirectArityCheck TemplateDirectDeclarationCheck TemplateDirectCheck TemplateDirectCheckCompleteness TemplateDirectConversionModel TemplateStaged PCUICEnvUniverses TemplateEnvWalk PCUICIndProjCheck.
Import TemplateGuardSpecificationCompleteness.
Import Util Partial PFix.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import TemplateNestedInductive TemplateNestedPositivityLinks TemplateNestedPositivitySoundness TemplateNestedPositivityChecker.
Import PCUICCumulativitySpec.
Import PCUICPositivityDefault.
Import PCUICWeakeningEnvTyp.

(** Completeness of a positivity check is relative to a condition on the
    inductive blocks, checked at their own prefix ([nested_env_condition]).
    For the production check the condition is fixpoint-freedom with
    decreasing openings ([nested_env_fixfree]). *)
Definition nested_decl_condition {cf : checker_flags} (condition : nested_positivity_condition) univs retro ds kn d : Type :=
  match d with
  | InductiveDecl md =>
      match trans_global_decls ds with
      | Some decls => nested_block_condition condition
          (mk_global_env univs ds retro, universes_decl_of_decl (InductiveDecl md)) kn md
          (nested_checked_declarations decls kn md)
      | None => unit
      end
  | ConstantDecl _ => unit
  end.
Fixpoint nested_decls_condition {cf : checker_flags} condition univs retro (ds : global_declarations) : Type :=
  match ds with
  | [] => unit
  | (kn, d) :: ds => nested_decl_condition condition univs retro ds kn d * nested_decls_condition condition univs retro ds
  end.
Definition nested_env_condition {cf : checker_flags} condition (Σ : global_env) : Type :=
  nested_decls_condition condition Σ.(universes) Σ.(retroknowledge) Σ.(declarations).
Definition nested_env_fixfree {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env) : Type :=
  nested_env_condition nested_fixfree_condition Σ.

(** Well-formedness under the uniform criterion discharges the uniform part
    of the completeness condition: every constructor of a checked block has
    the recorded shape ([cstr_eq]) and a uniform type (the uniform half of
    its positivity). *)
Import TemplateNestedUniformPositivity.

Lemma nested_wf_decls_condition {cf:checker_flags}{gc:GuardChecker} condition
 univs retro ds
 (wfds:on_global_decls (pc:=uniform_comparison_positivity_criterion (convSpec0 typing))
   (lift_typing typing) univs retro ds)
 (fixfree:nested_decls_condition condition univs retro ds) :
 nested_decls_condition (nested_uniform_condition condition) univs retro ds.
Proof.
 induction ds as [|[kn d] ds ih] in wfds, fixfree |- *; [exact tt|].
 inversion wfds as [|? ? ? wftail data]; subst.
 destruct fixfree as [free frees]. split; [|exact (ih wftail frees)].
 destruct d as [c|md]; [exact tt|]. cbn [nested_decl_condition] in free |- *.
 destruct (trans_global_decls ds) as [decls|]; [|exact tt].
 intros i body member. pose proof (free i body member) as base. clear free.
 pose proof (on_global_decl_d _ _ _ _ _ _ data) as typed. cbn in typed.
 pose proof (Alli_nth_error _ _ _ _ _ _ (onInductives typed) member) as typed_body. cbn in typed_body.
 pose proof (onConstructors typed_body) as constructors.
 revert base. induction constructors as [|cd levels cds levelss head tail ih']; intro base; [constructor|].
 inversion base as [|? ? first rest]; subst. constructor; [|exact (ih' rest)].
 split; [split; [split; [exact first|constructor; reflexivity]|]|].
 - exists body.(ind_sort). exact (cstr_eq head).
 - exact (snd (on_ctype_positive head)).
Qed.

Lemma nested_wf_uniform_condition {cf:checker_flags}{gc:GuardChecker} {condition} (Σ:global_env)
 (valid:wf (positivity_criterion:=uniform_comparison_positivity_criterion (convSpec0 typing)) Σ)
 (fixfree:nested_env_condition condition Σ) :
 nested_env_condition (nested_uniform_condition condition) Σ.
Proof. exact (nested_wf_decls_condition condition _ _ _ valid.2 fixfree). Qed.

Lemma nested_ordinary_decls_condition {cf:checker_flags} univs retro ds
 (ordinary:TemplateDirectKernelCompleteness.direct_declarations_ordinary_positivity univs retro ds) :
 nested_decls_condition nested_ordinary_condition univs retro ds.
Proof.
 induction ds as [|[kn d] ds ih]; [exact tt|]. destruct ordinary as [rest current].
 split; [|exact (ih rest)]. destruct d as [c|md]; [exact tt|]. cbn [nested_decl_condition].
 destruct (trans_global_decls ds); [|exact tt].
 intros i body member. exact (Alli_nth_error _ _ _ _ _ _ current member).
Qed.

Section Complete.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard (resources : direct_inductive_resources guard)
  (complete : direct_inductive_guard_complete guard)
  positivity condition (pcomplete : nested_positivity_complete positivity condition)
  univs (retro : Retroknowledge.t) (hunivs : on_global_univs univs).

Lemma nested_kernel_declaration_execution_complete ds decls
    (wfds : on_global_decls (lift_typing typing) univs retro ds)
    (translated : trans_global_decls ds = Some decls) kn d raw
    (valid : on_global_decls_data (lift_typing typing) univs retro ds kn d)
    (fixfree : nested_decl_condition condition univs retro ds kn d)
    (erased : trans_global_decl kn d = Some raw)
    (hinv : forall tag cdecl, direct_primitive_constant retro tag = Some kn -> d = ConstantDecl cdecl ->
      primitive_invariants tag cdecl /\ cdecl.(cst_quot) = None)
    (hprefix : retroknowledge_wellformed_env (mk_global_env univs ds retro)) :
  forall result,direct_global_declaration use_sprop(direct_completed_guard guard)(nested_inductive use_sprop guard positivity)
    univs retro decls kn raw ↦ result -> result=Some raw.
Proof.
 intros result execution.
  destruct d as [cd|md].
  - pose proof (computed := direct_base_kernel_declaration_complete guard resources complete univs retro hunivs
      ds decls wfds translated kn (ConstantDecl cd) raw valid tt erased hinv hprefix).
    cbn in erased. injection erased as <-.
    eapply direct_hasdef_unique; [exact execution|exact computed].
  - rename md into d.
  destruct valid as [fresh own universesValid valid].
  assert (freshb : direct_freshb kn decls = true) by (now apply (direct_freshb_spec _ _ _ translated)).
  assert (universes : raw_universes_decl raw = universes_decl_of_decl (InductiveDecl d)).
  { cbn in erased.
    destruct (trans_minductive_body kn d) as [rawmd|] eqn:body; [|discriminate].
    injection erased as <-. exact (f_equal signature_universes (completed_mutual_signature_trans _ _ _ body)). }
  unfold direct_global_declaration in execution. try rw direct_declaration_universes_prepare in execution. fold (on_udecl_dec univs) in execution. rw freshb in execution.
  destruct (on_udecl_dec univs (raw_universes_decl raw)) as [udecl|bad].
  2: { exfalso. apply bad. now rw universes. }
  pose (Σ := (mk_global_env univs ds retro, universes_decl_of_decl (InductiveDecl d)) : global_env_ext).
  assert (wfΣ : wf Σ) by exact (box hunivs, wfds).
  cbn in erased. destruct (trans_minductive_body kn d) as [rawmd|] eqn:body; [|discriminate].
    injection erased as <-. cbn[raw_universes_decl]in execution.
    unfold direct_bind in execution. apply nested_partial_bind_inv in execution as[value[checked returned]].
    assert(value=Some rawmd).
    { eapply(nested_inductive_execution_complete guard resources complete positivity condition pcomplete (hretroW := retroknowledge_wellformed_of_env Σ hprefix) Σ decls wfΣ translated
        kn d rawmd value eq_refl fresh universesValid valid (ltac:(cbn in fixfree; rw translated in fixfree; exact fixfree)) body). exact checked. }
    subst value. symmetry. eapply direct_hasdef_unique;[apply hasdef_ret|exact returned].
Qed.

Theorem nested_kernel_declarations_execution_complete ds raws
 (valid:on_global_decls(lift_typing typing)univs retro ds)
 (erased:trans_global_decls ds=Some raws)
 (hretro : forall kn d, In (kn, d) ds -> forall tag cdecl, direct_primitive_constant retro tag = Some kn ->
   d = ConstantDecl cdecl -> primitive_invariants tag cdecl /\ cdecl.(cst_quot) = None)
 (fixfree:nested_decls_condition condition univs retro ds):
 forall result,direct_global_declarations use_sprop(direct_completed_guard guard)(nested_inductive use_sprop guard positivity)
  univs retro raws ↦ result->result=Some raws.
Proof.
 induction valid as[|ds kn d formed ih valid]in raws,erased,hretro,fixfree|-*;intros result execution.
 - cbn in erased. injection erased as <-. symmetry. eapply direct_hasdef_unique;[apply hasdef_ret|exact execution].
 - destruct fixfree as [here there].
   change(match option_map(fun d=>(kn,d))(trans_global_decl kn d),trans_global_decls ds with
     Some kd,Some ds=>Some(kd::ds)|_,_=>None end=Some raws)in erased.
   destruct(trans_global_decl kn d)as[raw|]eqn:decl,(trans_global_decls ds)as[rest|]eqn:tail;try discriminate.
   injection erased as <-. cbn[direct_global_declarations]in execution. unfold direct_bind at 1 in execution.
   apply nested_partial_bind_inv in execution as[prefix[checked_tail remaining]].
   assert(prefix=Some rest)by(exact(ih rest eq_refl (fun kn' d' hin => hretro kn' d' (or_intror hin)) there prefix checked_tail)). subst prefix.
   cbn in remaining. unfold direct_bind in remaining.
   apply nested_partial_bind_inv in remaining as[head[checked_head returned]].
   assert(head=Some raw).
   { eapply nested_kernel_declaration_execution_complete; try eassumption.
     - exact (hretro kn d (or_introl eq_refl)).
     - exact (retroknowledge_wellformed_env_of_decls _ _ _ (fun kn' d' hin => hretro kn' d' (or_intror hin))). }
   subst head.
   symmetry. eapply direct_hasdef_unique;[apply hasdef_ret|exact returned].
Qed.
End Complete.

Theorem nested_kernel_environment_execution_complete
 {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:PCUICGuardSpecification.GuardCheckerCorrect}guard
 (resources:direct_inductive_resources guard)(complete:direct_inductive_guard_complete guard)
 positivity condition (pcomplete:nested_positivity_complete positivity condition)
 Σ raw result(valid:wf Σ)(erased:trans_global_env Σ=Some raw)(hretro:retroknowledge_wellformed_env Σ)
 (fixfree:nested_env_condition condition Σ):
 nested_kernel_environment use_sprop guard positivity raw ↦ result->result=Some raw.
Proof.
 intro execution. pose proof (hdecls := retroknowledge_wellformed_decls Σ hretro). destruct Σ as[univs ds retro].
 change(option_map(fun decls=>{|Ast.Env.universes:=univs;Ast.Env.declarations:=decls;Ast.Env.retroknowledge:=retro|})
   (trans_global_decls ds)=Some raw)in erased.
 destruct(trans_global_decls ds)as[decls|]eqn:translated;[|discriminate]. cbn in erased. injection erased as <-.
 unfold nested_kernel_environment,direct_global_environment in execution. cbn in execution.
 destruct(on_global_univs_dec univs)as[universes|bad];[|exact(False_rect _(bad (unbox valid.1)))].
 unfold direct_bind in execution. apply nested_partial_bind_inv in execution as[checked[computed returned]].
 assert(checked=Some decls).
 { exact(nested_kernel_declarations_execution_complete guard resources complete positivity condition pcomplete univs retro (unbox valid.1)
     ds decls valid.2 translated hdecls fixfree checked computed). }
 subst checked. symmetry. eapply direct_hasdef_unique;[apply hasdef_ret|exact returned].
Qed.



Import TemplateDeclarationUniformity.

(** Termination: the uniform run is defined whenever the base run (the
    nested kernel with the production positivity check alone) is defined.
    The uniform check refines the base check and is total on the typed
    constructors the kernel hands it. *)
Theorem run_template_nested_kernel_environment_terminates
 {cf:checker_flags}{gc:GuardChecker}{gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {tgc:TemplateGuardChecker}{tgco:TemplateGuardCoincide}{tgob:TemplateGuardObligations}(assumptions:direct_kernel_assumptions)
 raw (terminates:defined(nested_kernel_environment use_sprop template_recursive_guard template_nested_positivity_check raw)) :
 defined(run_template_nested_kernel_environment use_sprop raw).
Proof.
 exact(nested_run_refines_defined _ _
   (nested_kernel_environment_refines template_recursive_guard (template_guard_resources assumptions)
     template_uniform_positivity_check template_nested_positivity_check
     template_uniform_positivity_refines template_nested_positivity_sound raw) terminates).
Qed.

Theorem check_template_nested_kernel_environment_complete
 {cf:checker_flags}{gc:GuardChecker}{gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {tgc:TemplateGuardChecker}{tgco:TemplateGuardCoincide}{tgob:TemplateGuardObligations}(assumptions:direct_kernel_assumptions)
 Σ raw(valid:wf (positivity_criterion:=uniform_comparison_positivity_criterion (convSpec0 typing)) Σ)(erased:trans_global_env Σ=Some raw)(hretro:retroknowledge_wellformed_env Σ)
 (fixfree:nested_env_fixfree Σ)(certificate:direct_kernel_environment_certificate use_sprop)
 (terminates:defined(run_template_nested_kernel_environment use_sprop raw)):
 check_template_nested_kernel_environment use_sprop raw certificate terminates=Some raw.
Proof.
 eapply(nested_kernel_environment_execution_complete (pc:=uniform_comparison_positivity_criterion (convSpec0 typing))
  (pst:=uniform_comparison_positivity_stable) template_recursive_guard
  (template_guard_resources (pc:=uniform_comparison_positivity_criterion (convSpec0 typing)) (pst:=uniform_comparison_positivity_stable) (gcc:=gcc) (tgco:=uniform_guard_coincide tgco) (tgob:=uniform_guard_obligations tgob) (uniform_kernel_assumptions (gcc:=gcc) assumptions))
  (fun Σ ds valid translated=>template_guard_complete (tgco:=uniform_guard_coincide tgco) Σ ds translated valid)
  template_uniform_positivity_check (nested_uniform_condition nested_fixfree_condition)
  (nested_uniform_positivity_complete _ _ template_nested_positivity_complete) Σ raw _ valid erased hretro
  (nested_wf_uniform_condition Σ valid fixfree)).
 exact(proj2(hasdef_equiv _ _ terminates)eq_refl).
Qed.

Theorem check_template_nested_kernel_environment_correct
 {cf:checker_flags}{gc:GuardChecker}{gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {tgc:TemplateGuardChecker}{tgco:TemplateGuardCoincide}{tgob:TemplateGuardObligations}(assumptions:direct_kernel_assumptions)
 raw(certificate:direct_kernel_environment_certificate use_sprop)
 (terminates:defined(run_template_nested_kernel_environment use_sprop raw)):
 (check_template_nested_kernel_environment use_sprop raw certificate terminates=Some raw ->
  ∥ ∑ Σ,ProofProduct (trans_global_env Σ = Some raw /\ retroknowledge_wellformed_env Σ)
      (wf (positivity_criterion:=uniform_comparison_positivity_criterion (convSpec0 typing)) Σ) ∥) /\
 (∥ ∑ Σ,ProofProduct (trans_global_env Σ = Some raw /\ retroknowledge_wellformed_env Σ)
      (wf (positivity_criterion:=uniform_comparison_positivity_criterion (convSpec0 typing)) Σ * nested_env_fixfree Σ) ∥ ->
  check_template_nested_kernel_environment use_sprop raw certificate terminates=Some raw).
Proof.
 split.
 - intro accepted. pose proof(proj2(hasdef_equiv _ _ _)accepted)as computed.
   destruct(nested_kernel_environment_sound (pc:=uniform_comparison_positivity_criterion (convSpec0 typing))
     (pst:=uniform_comparison_positivity_stable) template_recursive_guard
     (template_guard_resources (pc:=uniform_comparison_positivity_criterion (convSpec0 typing)) (pst:=uniform_comparison_positivity_stable) (gcc:=gcc) (tgco:=uniform_guard_coincide tgco) (tgob:=uniform_guard_obligations tgob) (uniform_kernel_assumptions (gcc:=gcc) assumptions))
     template_uniform_positivity_check template_uniform_positivity_sound raw raw computed)
     as [[Σ [[wellformed [translated]] [hretro]]]].
   apply sq. exists Σ. constructor; [now split|exact wellformed].
 - intros [[Σ [[erased hretro] [valid fixfree]]]].
   exact(check_template_nested_kernel_environment_complete assumptions Σ raw valid erased hretro fixfree certificate terminates).
Qed.

Theorem check_template_nested_kernel_environment_rejects
 {cf:checker_flags}{gc:GuardChecker}{gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {tgc:TemplateGuardChecker}{tgco:TemplateGuardCoincide}{tgob:TemplateGuardObligations}(assumptions:direct_kernel_assumptions)
 raw(certificate:direct_kernel_environment_certificate use_sprop)
 (terminates:defined(run_template_nested_kernel_environment use_sprop raw)):
 check_template_nested_kernel_environment use_sprop raw certificate terminates=None ->
 ~∥ ∑ Σ,ProofProduct (trans_global_env Σ = Some raw /\ retroknowledge_wellformed_env Σ)
      (wf (positivity_criterion:=uniform_comparison_positivity_criterion (convSpec0 typing)) Σ * nested_env_fixfree Σ) ∥.
Proof.
 intros rejected wellformed.
 pose proof(proj2(check_template_nested_kernel_environment_correct assumptions raw certificate terminates)wellformed)as accepted.
 congruence.
Qed.

(** * TemplateNestedKernelRefinement *)

(** The nested environment path preserves every successful ordinary execution,
    including its exact checked output. *)
Import PCUICPrimitiveFree.
Import TemplateNestedPositivityLinks.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICGuardSpecification.
Import PCUICToTemplate.
Import TemplateNestedInductive TemplateNestedPositivityLinks TemplateDirectInductive TemplateDirectEnvCheck TemplateDirectCheck TemplateDirectCheckCompleteness TemplateStaged PCUICEnvUniverses TemplateEnvWalk TemplateGuardSpecification TemplateDirectKernelCompleteness TemplateDirectInductiveCorrectness.
Import TemplateGuardSpecificationCompleteness.
Import TemplateDirectKernelEnvironment TemplateDeclarationUniformity.
Import Util Partial.
Import ssreflect ssrbool.
Import PCUICPositivityDefault.
Import PCUICWeakeningEnvTyp.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Section BaseDeclarations.
Context {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect} guard
 (resources:direct_inductive_resources guard) (univs:ContextSet.t) (retro:Retroknowledge.t)
 (hunivs:on_global_univs univs).
Lemma nested_declaration_preserves_direct_base_acceptance ds decls
 (wfds:on_global_decls (lift_typing typing) univs retro ds)
 (translated:trans_global_decls ds=Some decls) (hretro:retroknowledge_wellformed_env (mk_global_env univs ds retro)) kn raw checked
 (execution:direct_global_declaration use_sprop (direct_completed_guard guard) (direct_inductive use_sprop guard)
   univs retro decls kn raw ↦ Some checked) :
 direct_global_declaration use_sprop (direct_completed_guard guard) (nested_inductive use_sprop guard template_nested_positivity_check)
   univs retro decls kn raw ↦ Some checked.
Proof.
 unfold direct_global_declaration in execution |- *. try rw direct_declaration_universes_prepare in execution |- *. fold (on_udecl_dec univs) in execution |- *.
 destruct(direct_freshb kn decls).
 2:{ destruct execution as [domain impossible]. discriminate(impossible domain). }
 destruct(on_udecl_dec univs(raw_universes_decl raw)) as [udecl|bad].
 2:{ destruct execution as [domain impossible]. discriminate(impossible domain). }
 destruct raw as [rawc|rawm]; [exact execution|].
 apply nested_direct_bind_some_inv in execution as [result [computed returned]].
 pose(Σ:=(mk_global_env univs ds retro,rawm.(Ast.Env.ind_universes)):global_env_ext).
 assert(wfΣ:wf Σ) by exact(box hunivs,wfds).
 eapply direct_bind_some; [|exact returned].
 exact(nested_inductive_preserves_direct_acceptance guard resources (hretroW := retroknowledge_wellformed_of_env Σ hretro) Σ decls wfΣ translated
   kn rawm result eq_refl computed).
Qed.
Theorem nested_declarations_preserve_direct_base_acceptance raws checked
 (execution:direct_global_declarations use_sprop (direct_completed_guard guard) (direct_inductive use_sprop guard)
   univs retro raws ↦ Some checked) :
 direct_global_declarations use_sprop (direct_completed_guard guard) (nested_inductive use_sprop guard template_nested_positivity_check)
   univs retro raws ↦ Some checked.
Proof.
 induction raws as [|[kn raw] rest ih] in checked,execution |- *; [exact execution|].
 cbn[direct_global_declarations] in execution |- *.
 apply nested_direct_bind_some_inv in execution as [decls [computed remaining]].
 apply nested_direct_bind_some_inv in remaining as [head [accepted returned]].
 pose proof(ih decls computed) as nested_tail.
 destruct(nested_kernel_declarations_sound guard resources template_nested_positivity_check template_nested_positivity_sound univs retro hunivs rest decls nested_tail)
   as [[ds [[[wfds translated] hretro] _]]].
 eapply direct_bind_some; [exact nested_tail|].
 eapply direct_bind_some; [|exact returned].
 exact(nested_declaration_preserves_direct_base_acceptance ds decls wfds translated hretro kn raw head accepted).
Qed.
End BaseDeclarations.
Theorem nested_kernel_preserves_direct_base_acceptance {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect} guard
 (resources:direct_inductive_resources guard) raw checked
 (execution:direct_base_kernel_environment use_sprop guard raw ↦ Some checked) :
 nested_kernel_environment use_sprop guard template_nested_positivity_check raw ↦ Some checked.
Proof.
 unfold direct_base_kernel_environment,nested_kernel_environment,direct_global_environment in execution |- *.
 destruct(on_global_univs_dec raw.(Ast.Env.universes)) as [univs|bad].
 2:{ destruct execution as [domain impossible]. discriminate(impossible domain). }
 apply nested_direct_bind_some_inv in execution as [decls [computed returned]].
 eapply direct_bind_some; [|exact returned].
 exact(nested_declarations_preserve_direct_base_acceptance guard resources raw.(Ast.Env.universes)
   raw.(Ast.Env.retroknowledge) univs raw.(Ast.Env.declarations) decls computed).
Qed.
(** The direct kernel checks the recorded-prefix uniform parameters of each
    block right after its body checks; the nested kernel performs the same
    check inside its per-body positivity link. Each accepted direct
    declaration is therefore accepted by the production nested kernel with
    the same output. *)
Section Declarations.
Context {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect} guard
 (resources:direct_inductive_resources guard) (univs:ContextSet.t) (retro:Retroknowledge.t)
 (hunivs:on_global_univs univs).
Lemma nested_declaration_preserves_direct_acceptance ds decls
 (wfds:on_global_decls (lift_typing typing) univs retro ds)
 (translated:trans_global_decls ds=Some decls) (hretro:retroknowledge_wellformed_env (mk_global_env univs ds retro)) kn raw checked
 (execution:direct_global_declaration use_sprop (direct_completed_guard guard) (direct_uniform_inductive use_sprop guard)
   univs retro decls kn raw ↦ Some checked) :
 direct_global_declaration use_sprop (direct_completed_guard guard) (nested_inductive use_sprop guard template_uniform_positivity_check)
   univs retro decls kn raw ↦ Some checked.
Proof.
 unfold direct_global_declaration in execution |- *. try rw direct_declaration_universes_prepare in execution |- *. fold (on_udecl_dec univs) in execution |- *.
 destruct(direct_freshb kn decls) eqn:fresh.
 2:{ destruct execution as [domain impossible]. discriminate(impossible domain). }
 destruct(on_udecl_dec univs(raw_universes_decl raw)) as [udecl|bad].
 2:{ destruct execution as [domain impossible]. discriminate(impossible domain). }
 destruct raw as [rawc|rawm]; [exact execution|].
 apply nested_direct_bind_some_inv in execution as [result [computed returned]].
 unfold direct_uniform_inductive in computed.
 apply nested_direct_bind_some_inv in computed as [out [base_run block_run]].
 apply uniform_bind_observation in block_run as [accepted [block_run block_returned]].
 apply uniform_return_observation in block_returned.
 destruct accepted; [injection block_returned as <-|discriminate].
 pose(Σ:=(mk_global_env univs ds retro,rawm.(Ast.Env.ind_universes)):global_env_ext).
 assert(wfΣ:wf Σ) by exact(box hunivs,wfds).
 eapply direct_bind_some; [|exact returned].
 refine (nested_uniform_inductive_simulation template_nested_positivity_check _ _
   (direct_prefix univs retro decls, raw_universes_decl (Ast.Env.InductiveDecl rawm)) _ _ _ fresh _ block_run).
 exact(nested_inductive_preserves_direct_acceptance guard resources (hretroW := retroknowledge_wellformed_of_env Σ hretro) Σ decls wfΣ translated
   kn rawm out eq_refl base_run).
Qed.
Theorem nested_declarations_preserve_direct_acceptance raws checked
 (execution:direct_global_declarations use_sprop (direct_completed_guard guard) (direct_uniform_inductive use_sprop guard)
   univs retro raws ↦ Some checked) :
 direct_global_declarations use_sprop (direct_completed_guard guard) (nested_inductive use_sprop guard template_uniform_positivity_check)
   univs retro raws ↦ Some checked.
Proof.
 induction raws as [|[kn raw] rest ih] in checked,execution |- *; [exact execution|].
 cbn[direct_global_declarations] in execution |- *.
 apply nested_direct_bind_some_inv in execution as [decls [computed remaining]].
 apply nested_direct_bind_some_inv in remaining as [head [accepted returned]].
 destruct(direct_kernel_declarations_correct guard resources univs retro hunivs rest)
   as [result [run sound]].
 rw (direct_hasdef_unique _ _ _ run computed) in sound.
 destruct sound as [[ds [[[wfds translated] hretro] _]]].
 eapply direct_bind_some; [exact (ih decls computed)|].
 eapply direct_bind_some; [|exact returned].
 exact(nested_declaration_preserves_direct_acceptance ds decls wfds translated hretro kn raw head accepted).
Qed.
End Declarations.
Theorem nested_kernel_preserves_direct_acceptance {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect} guard
 (resources:direct_inductive_resources guard) raw checked
 (execution:direct_kernel_environment use_sprop guard raw ↦ Some checked) :
 nested_kernel_environment use_sprop guard template_uniform_positivity_check raw ↦ Some checked.
Proof.
 unfold direct_kernel_environment,nested_kernel_environment,direct_global_environment in execution |- *.
 destruct(on_global_univs_dec raw.(Ast.Env.universes)) as [univs|bad].
 2:{ destruct execution as [domain impossible]. discriminate(impossible domain). }
 apply nested_direct_bind_some_inv in execution as [decls [computed returned]].
 eapply direct_bind_some; [|exact returned].
 exact(nested_declarations_preserve_direct_acceptance guard resources raw.(Ast.Env.universes)
   raw.(Ast.Env.retroknowledge) univs raw.(Ast.Env.declarations) decls computed).
Qed.

(** Dropping the per-block uniform check keeps an accepted direct run
    accepted, with the same output. *)
Lemma direct_uniform_declarations_base sprop guard iguard univs retro raws checked
 (execution:direct_global_declarations sprop guard (direct_uniform_inductive sprop iguard) univs retro raws ↦ Some checked) :
 direct_global_declarations sprop guard (direct_inductive sprop iguard) univs retro raws ↦ Some checked.
Proof.
 induction raws as [|[kn raw] rest ih] in checked,execution |- *; [exact execution|].
 cbn[direct_global_declarations] in execution |- *.
 apply nested_direct_bind_some_inv in execution as [decls [computed remaining]].
 apply nested_direct_bind_some_inv in remaining as [head [accepted returned]].
 eapply direct_bind_some; [exact (ih decls computed)|].
 eapply direct_bind_some; [|exact returned].
 revert accepted. unfold direct_global_declaration. cbv zeta.
 destruct(direct_freshb kn decls); [|intros [domain impossible]; discriminate(impossible domain)].
 match goal with |- context[if ?test then _ else _] => destruct test end;
   [|intros [domain impossible]; discriminate(impossible domain)].
 destruct raw as [rawc|rawm]; [exact id|]. intro accepted.
 apply nested_direct_bind_some_inv in accepted as [result [computed' returned']].
 unfold direct_uniform_inductive in computed'.
 apply nested_direct_bind_some_inv in computed' as [out [base_run block_run]].
 apply uniform_bind_observation in block_run as [[|] [_ block_returned]];
   apply uniform_return_observation in block_returned; [|discriminate].
 injection block_returned as <-.
 eapply direct_bind_some; [exact base_run|exact returned'].
Qed.
Lemma direct_kernel_environment_base sprop guard raw checked
 (execution:direct_kernel_environment sprop guard raw ↦ Some checked) :
 direct_base_kernel_environment sprop guard raw ↦ Some checked.
Proof.
 unfold direct_kernel_environment,direct_base_kernel_environment,direct_global_environment in execution |- *.
 destruct(on_global_univs_dec raw.(Ast.Env.universes)) as [univs|bad]; [|exact execution].
 apply nested_direct_bind_some_inv in execution as [decls [computed returned]].
 eapply direct_bind_some; [exact (direct_uniform_declarations_base _ _ _ _ _ _ _ computed)|exact returned].
Qed.

Theorem nested_kernel_executes_on_direct_acceptance {gc:GuardChecker} {tgc:TemplateGuardChecker}
 sprop raw certificate checked :
 check_template_kernel_environment sprop raw certificate=Some checked ->
 nested_kernel_environment sprop template_recursive_guard template_nested_positivity_check raw ↦ Some checked.
Proof.
 intro accepted. pose proof(computed:=proj2(hasdef_equiv _ _ _) accepted).
 destruct certificate as [cf gcc tgco tgob -> assumptions].
 exact(nested_kernel_preserves_direct_base_acceptance template_recursive_guard (template_guard_resources assumptions)
   raw checked (direct_kernel_environment_base _ _ _ _ computed)).
Qed.
Corollary nested_kernel_defined_on_direct_acceptance {gc:GuardChecker} {tgc:TemplateGuardChecker}
 sprop raw certificate checked :
 check_template_kernel_environment sprop raw certificate=Some checked ->
 defined(nested_kernel_environment sprop template_recursive_guard template_nested_positivity_check raw).
Proof.
 intro accepted. destruct(nested_kernel_executes_on_direct_acceptance sprop raw certificate checked accepted)
   as [domain computed]. exact domain.
Qed.
Theorem run_template_nested_preserves_direct_acceptance {gc:GuardChecker} {tgc:TemplateGuardChecker}
 sprop raw certificate checked :
 check_template_kernel_environment sprop raw certificate=Some checked ->
 run_template_nested_kernel_environment sprop raw ↦ Some checked.
Proof.
 intro accepted. pose proof(computed:=proj2(hasdef_equiv _ _ _) accepted).
 destruct certificate as [cf gcc tgco tgob -> assumptions].
 exact(nested_kernel_preserves_direct_acceptance template_recursive_guard (template_guard_resources assumptions)
   raw checked computed).
Qed.
Theorem check_template_nested_preserves_direct_acceptance {gc:GuardChecker} {tgc:TemplateGuardChecker}
 sprop raw certificate terminates checked :
 check_template_kernel_environment sprop raw certificate=Some checked ->
 check_template_nested_kernel_environment sprop raw certificate terminates=Some checked.
Proof.
 intro accepted. apply(proj1(hasdef_equiv _ _ _)).
 exact(run_template_nested_preserves_direct_acceptance sprop raw certificate checked accepted).
Qed.

(** Declarative completeness and termination for the ordinary fragment follow
    from the existing checker, without a nested-inspection premise. *)
Corollary nested_kernel_environment_ordinary_complete {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect}
 guard (resources:direct_inductive_resources guard) (complete:direct_inductive_guard_complete guard)
 Σ raw (valid:wf Σ) (ordinary:direct_environment_ordinary_positivity Σ)
 (erased:trans_global_env Σ=Some raw) (hretro:retroknowledge_wellformed_env Σ) :
 nested_kernel_environment use_sprop guard template_nested_positivity_check raw ↦ Some raw.
Proof.
 apply(nested_kernel_preserves_direct_base_acceptance guard resources).
 exact(direct_base_kernel_environment_complete guard resources complete Σ raw valid ordinary erased hretro).
Qed.
Corollary nested_kernel_environment_ordinary_terminates {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect}
 guard (resources:direct_inductive_resources guard) (complete:direct_inductive_guard_complete guard)
 Σ raw (valid:wf Σ) (ordinary:direct_environment_ordinary_positivity Σ)
 (erased:trans_global_env Σ=Some raw) (hretro:retroknowledge_wellformed_env Σ) :
 defined(nested_kernel_environment use_sprop guard template_nested_positivity_check raw).
Proof.
 destruct(nested_kernel_environment_ordinary_complete guard resources complete Σ raw valid ordinary erased hretro)
   as [domain computed]. exact domain.
Qed.
Theorem check_template_nested_kernel_environment_ordinary_complete {cf:checker_flags} {gc:GuardChecker}
 {gcc:GuardCheckerCorrect} {tgc:TemplateGuardChecker} {tgco:TemplateGuardCoincide}{tgob:TemplateGuardObligations}
 (assumptions:direct_kernel_assumptions) Σ raw (valid:wf (positivity_criterion:=uniform_comparison_positivity_criterion (convSpec0 typing)) Σ)
 (ordinary:direct_environment_ordinary_positivity Σ) (erased:trans_global_env Σ=Some raw) (hretro:retroknowledge_wellformed_env Σ)
 (certificate:direct_kernel_environment_certificate use_sprop) terminates :
 check_template_nested_kernel_environment use_sprop raw certificate terminates=Some raw.
Proof.
 eapply(nested_kernel_environment_execution_complete (pc:=uniform_comparison_positivity_criterion (convSpec0 typing))
  (pst:=uniform_comparison_positivity_stable) template_recursive_guard
  (template_guard_resources (pc:=uniform_comparison_positivity_criterion (convSpec0 typing)) (pst:=uniform_comparison_positivity_stable) (gcc:=gcc) (tgco:=uniform_guard_coincide tgco) (tgob:=uniform_guard_obligations tgob) (uniform_kernel_assumptions (gcc:=gcc) assumptions))
  (fun Σ ds valid translated=>template_guard_complete (tgco:=uniform_guard_coincide tgco) Σ ds translated valid)
  template_uniform_positivity_check (nested_uniform_condition nested_ordinary_condition)
  (nested_uniform_positivity_complete _ _ template_nested_positivity_ordinary_complete) Σ raw _ valid erased hretro
  (nested_wf_uniform_condition Σ valid (nested_ordinary_decls_condition _ _ _ ordinary))).
 exact(proj2(hasdef_equiv _ _ terminates)eq_refl).
Qed.

(** The ordinary fragment also discharges termination: the base run accepts
    it, and the uniform run refines the base run. *)
Corollary run_template_nested_kernel_environment_ordinary_terminates {cf:checker_flags} {gc:GuardChecker}
 {gcc:GuardCheckerCorrect} {tgc:TemplateGuardChecker} {tgco:TemplateGuardCoincide}{tgob:TemplateGuardObligations}
 (assumptions:direct_kernel_assumptions) Σ raw (valid:wf Σ)
 (ordinary:direct_environment_ordinary_positivity Σ) (erased:trans_global_env Σ=Some raw) (hretro:retroknowledge_wellformed_env Σ) :
 defined(run_template_nested_kernel_environment use_sprop raw).
Proof.
 apply(run_template_nested_kernel_environment_terminates assumptions).
 exact(nested_kernel_environment_ordinary_terminates template_recursive_guard (template_guard_resources assumptions)
   (fun Σ ds valid translated=>template_guard_complete Σ ds translated valid) Σ raw valid ordinary erased hretro).
Qed.
