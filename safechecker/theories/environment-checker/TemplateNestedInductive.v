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
   on_constructors (lift_typing typing) Σ kn md i body body.(ind_indices) cds
     (map (fun cd=>assumption_sorts cd.(cstr_args)) cds) *
   All2 (direct_constructor_encoding kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md)) cds datas *
   All2 (constructor_readback kn #|md.(ind_bodies)| md.(ind_params) (abstract_ind_instance md)) raws cds.
Proof.
 induction evidence as [|raw data raws datas head tail [cds [[formed encoded] readback]]].
 - exists []. repeat split; constructor.
 - exists (constructor_source _ _ _ _ _ _ _ _ _ _ head :: cds). repeat split.
   + constructor; [|exact formed].
     exact (direct_evidence_on_nested_constructor Σ kn md #|md.(ind_bodies)| i body raw data wfAr head relevant).
   + constructor; [apply direct_constructor_encoding_evidence|exact encoded].
   + constructor; [exact (constructor_source_readback _ _ _ _ _ _ _ _ _ _ head)|exact readback].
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
Context {cf:checker_flags} {gc:GuardChecker} {pc:PositivityCriterion} {pst:PositivityStable}
 {gcc:GuardCheckerCorrect} (Σ:global_env_ext) kn md (wfAr:wf(arities_env Σ kn md)).

Theorem nested_finish_constructor_checks_sound i body raw datas checked
 (bodyValid:on_ind_body (lift_typing typing) Σ kn (arities_decl md) i (arities_body body))
 (evidence:All2 (direct_constructor_evidence (arities_env Σ kn md) kn #|md.(ind_bodies)| i
   (abstract_ind_instance md) md.(ind_params) body.(ind_indices) body.(ind_sort)) raw.(Ast.Env.ind_ctors) datas)
 (execution:direct_finish_constructor_metadata Σ kn (trans_mutual_signature md) i
   (trans_inductive_signature body) raw datas true ↦ Some checked) :
 ∥ ∑ completed,
   direct_same_signature body completed *
   on_ind_body (lift_typing typing) Σ kn md i completed *
   (trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) completed=Some checked) *
   All2 (constructor_readback kn #|md.(ind_bodies)| md.(ind_params) (abstract_ind_instance md))
     raw.(Ast.Env.ind_ctors) completed.(ind_ctors) ∥.
Proof.
 rename execution into finish.
 unfold direct_finish_constructor_metadata, direct_prepared_finish_constructor_metadata in finish.
 cbv beta iota zeta delta [TemplateDirectInductive.ninds TemplateDirectInductive.params
   TemplateDirectInductive.u trans_mutual_signature trans_inductive_signature signature_bodies signature_params
   signature_universes signature_finite signature_npars signature_sort signature_indices] in finish.
 rw ?length_map ?trans_local_length in finish. fold(abstract_ind_instance md) in finish.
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
 destruct (direct_nested_constructor_evidence_list Σ kn md i body _ datas wfAr
   (ind_relevance_compat bodyValid) evidence) as [cds [[constructors encoded] readback]].
 destruct (direct_finished_body_correct Σ kn md i body raw datas cds
   bodyValid encoded constructors readback sorts projections) as [[completed [[[[same formed'] erased] read] _]]].
 apply sq. exists completed. repeat split; assumption.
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
Context {cf:checker_flags} {gc:GuardChecker} {pc:PositivityCriterion} {pst:PositivityStable}
 {gcc:GuardCheckerCorrect} (Σ:global_env_ext) {hretroW:RetroknowledgeWellformed Σ}
 kn md (wfAr:wf(arities_env Σ kn md))
 (hInj:DeepTypeCtorInjStatement(arities_env Σ kn md))
 (hNorm:TypingCertificates.DeepNormalizationIn(arities_env Σ kn md))
 (hComparison:DeclarativeComparisonInjectivity(arities_env Σ kn md))
 ds (translated:staged_declarations_translation (arities_env Σ kn md).1.(declarations) ds)
 (valid_sort:sort->bool) (sorts:forall s,valid_sort s=true <-> wf_sort(arities_env Σ kn md) s)
 guard (guarded:direct_recursive_guard_spec (Σ:=arities_env Σ kn md) guard).

Theorem nested_inductive_body_sound i body raw checked
 (bodyValid:on_ind_body (lift_typing typing) Σ kn (arities_decl md) i (arities_body body))
 (declared:declared_inductive (arities_env Σ kn md) (mkInd kn i) (arities_decl md) (arities_body body))
 (consistent:consistent_instance_ext (arities_env Σ kn md) md.(ind_universes) (abstract_ind_instance md))
 (params_identity:md.(ind_params)@[abstract_ind_instance md]=md.(ind_params))
 (indices_identity:body.(ind_indices)@[abstract_ind_instance md]=body.(ind_indices))
 (sort_identity:body.(ind_sort)@[abstract_ind_instance md]=body.(ind_sort))
 (wfparams:wf_local (arities_env Σ kn md) md.(ind_params))
 (wfindices:wf_local (arities_env Σ kn md) (md.(ind_params),,,body.(ind_indices)))
 (execution:nested_inductive_body ds (nested_positivity_environment_of Σ.1) (global_ext_levels(arities_env Σ kn md)) (arities_env Σ kn md)
   valid_sort guard kn (trans_mutual_signature md) i (trans_inductive_signature body) raw ↦ Some checked) :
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
Context {cf:checker_flags} {gc:GuardChecker} {pc:PositivityCriterion} {pst:PositivityStable}
 {gcc:GuardCheckerCorrect} (Σ:global_env_ext) {hretroW:RetroknowledgeWellformed Σ} kn md
 (wfΣ:wf Σ) (wfAr:wf(arities_env Σ kn md)) (own:md.(ind_universes)=Σ.2)
 (hInj:DeepTypeCtorInjStatement(arities_env Σ kn md))
 (hNorm:TypingCertificates.DeepNormalizationIn(arities_env Σ kn md))
 (hComparison:DeclarativeComparisonInjectivity(arities_env Σ kn md))
 ds (translated:staged_declarations_translation (arities_env Σ kn md).1.(declarations) ds)
 (valid_sort:sort->bool) (sorts:forall s,valid_sort s=true <-> wf_sort(arities_env Σ kn md) s)
 guard (guarded:direct_recursive_guard_spec (Σ:=arities_env Σ kn md) guard).

Theorem nested_inductive_bodies_sound i bodies raws checked
 (selected:Alli (fun j body=>nth_error md.(ind_bodies) j=Some body) i bodies)
 (execution:nested_inductive_bodies ds (nested_positivity_environment_of Σ.1) (global_ext_levels(arities_env Σ kn md)) (arities_env Σ kn md)
   valid_sort guard kn (trans_mutual_signature md) i (map trans_inductive_signature bodies) raws ↦ Some checked) :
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
   destruct(nested_inductive_body_sound Σ kn md wfAr hInj hNorm hComparison
     ds translated valid_sort sorts guard guarded
     i body raw head valid declared consistent parameters indices sort wfparams wfindices executed)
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

Lemma nested_inductive_bodies_length ds prefix_constraints levels constraints valid_sort guard kn signature i bodies raws checked :
 nested_inductive_bodies ds prefix_constraints levels constraints valid_sort guard kn signature i bodies raws ↦ Some checked ->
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

(** The final block check receives the same constructor types that were
    typed at the temporary arity declaration. *)
Lemma nested_checked_block_inputs {cf:checker_flags} {gc:GuardChecker} Σ kn md checked
    (completed_bodies : Alli (on_ind_body (lift_typing typing) Σ kn md) 0 md.(ind_bodies))
    (erased : trans_minductive_body kn md = Some checked) :
  All2i (fun i raw body => All2 (nested_typed_constructor_input (Σ:=Σ) kn md i)
    raw.(Ast.Env.ind_ctors) body.(ind_ctors)) 0 checked.(Ast.Env.ind_bodies) md.(ind_bodies).
Proof.
 assert (collect : forall source_bodies raw_bodies start,
   All2 (fun body raw => Box (trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)|
     (abstract_ind_instance md) body = Some raw)) source_bodies raw_bodies ->
   Alli (on_ind_body (lift_typing typing) Σ kn md) start source_bodies ->
   All2i (fun i raw body => All2 (nested_typed_constructor_input (Σ:=Σ) kn md i)
     raw.(Ast.Env.ind_ctors) body.(ind_ctors)) start raw_bodies source_bodies).
 { intros source_bodies raw_bodies start bodies.
   induction bodies as [|body raw bodies raws [erasure] related ih] in start |- *;
     intro formed; [constructor|].
   inversion formed as [|? ? valid tail]; subst. constructor; [|now apply ih].
   unfold trans_one_ind_body in erasure.
   destruct body.(ind_kelim); [|discriminate].
   cbn in erasure. injection erasure as <-. cbn.
   pose proof (constructors := onConstructors valid).
   induction constructors as [|cd sorts cds sortss typed_constructor rest complete];
     cbn; constructor; [|exact complete].
   split; [split|].
   - destruct (on_ctype typed_constructor) as [_ [r [typed _]]]. now exists (tSort r).
   - apply box. reflexivity.
   - rewrite (cstr_eq typed_constructor). apply nested_constructor_telescope_products,
       nested_constructor_telescope_products, nct_conclusion. }
 exact (collect _ _ _ (direct_translated_bodies kn md checked erased) completed_bodies).
Qed.

Lemma nested_checked_block_shapes {cf:checker_flags} {gc:GuardChecker} Σ kn md :
 Alli (on_ind_body (lift_typing typing) Σ kn md) 0 md.(ind_bodies) ->
 Alli (fun i body=>All (nested_constructor_shape kn md i) body.(ind_ctors)) 0 md.(ind_bodies).
Proof.
 intro formed. eapply Alli_impl; [exact formed|].
 intros i body valid. pose proof (constructors := onConstructors valid).
 induction constructors as [|cd sorts cds sortss typed_constructor rest ih]; constructor; [|exact ih].
 now exists body.(ind_sort); exact (cstr_eq typed_constructor).
Qed.

(** Formation of the checked block before its positivity decision. *)
Lemma nested_checked_bodies_formation
    {cf:checker_flags} {gc:GuardChecker} {pc:PositivityCriterion} {pst:PositivityStable}
    {gcc:GuardCheckerCorrect} guard (resources:direct_inductive_resources guard)
    (Σ:global_env_ext) {hretroW:RetroknowledgeWellformed Σ} decls (wfΣ:wf Σ)
    (translated:trans_global_decls Σ.1.(declarations)=Some decls)
    kn raw signature bodies
    (own:raw.(Ast.Env.ind_universes)=Σ.2)
    (arity_formation : (direct_freshb kn decls = true) /\
      ∥ ∑ md, wf (arities_env Σ kn md) * (trans_mutual_signature md = signature) *
        (md.(ind_universes) = Σ.2) *
        (forall b, In b md.(ind_bodies) ->
          Forall (fun d => PCUICErasureNormalDeterminism.not_up d.(decl_type))
            (md.(ind_params) ,,, b.(ind_indices))) ∥)
    (checkedBodies:
      nested_inductive_bodies (stage_arities decls kn signature)
        (nested_positivity_environment_of Σ.1) (global_ext_levels Σ) Σ
        (direct_sortb use_sprop (global_ext_levels Σ))
        (guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) (stage_arities decls kn signature))
        kn signature 0 signature.(signature_bodies) raw.(Ast.Env.ind_bodies) ↦ Some bodies)
    (variance:template_variance_okb (direct_finished_block signature bodies)=true) :
  ∥ ∑ src, wf (arities_env Σ kn src) * (lookup_env Σ kn=None) *
    (trans_minductive_body kn src=Some (direct_finished_block signature bodies)) *
    (src.(ind_universes)=Σ.2) * (context_assumptions src.(ind_params)=src.(ind_npars)) *
    All2i (fun i raw body=>All2 (nested_typed_constructor_input (Σ:=Σ) kn src i)
      raw.(Ast.Env.ind_ctors) body.(ind_ctors)) 0 bodies src.(ind_bodies) *
    Alli (fun i body=>All (nested_constructor_shape kn src i) body.(ind_ctors)) 0 src.(ind_bodies) *
    inductive_surface src *
    (positive_inductive Σ kn src -> on_inductive (lift_typing typing) Σ kn src) ∥.
Proof.
 destruct resources as [injectivity normalization comparison guarded].
 destruct arity_formation as [rawFresh accepted].
 assert(fresh:lookup_env Σ kn=None).
 { apply fresh_global_iff_lookup_global_None. exact(proj1(direct_freshb_spec _ _ _ translated) rawFresh). }
 destruct accepted as [[md [[[wfAr erased] sameUniverses] surfaceMd]]]. subst signature.
 pose proof(pending:=stage_arities_translation Σ decls kn md translated).
 destruct(injectivity _ wfAr) as [hInjAr],(normalization _ wfAr) as [hNormAr],
   (comparison _ wfAr) as [hComparisonAr].
 pose proof (guarded _ _ wfAr pending) as guardPending.
 destruct (nested_inductive_bodies_sound Σ kn md wfΣ wfAr sameUniverses
   hInjAr hNormAr hComparisonAr _ pending
   (direct_sortb use_sprop (global_ext_levels (arities_env Σ kn md)))
   (direct_sortb_spec (arities_env Σ kn md)) _ guardPending 0 md.(ind_bodies)
   raw.(Ast.Env.ind_bodies) bodies (direct_all_bodies_selected md.(ind_bodies)) checkedBodies)
   as [[sources [[[same formed] erased] readback]]].
 pose proof (completed_erasure := direct_finished_block_erasure kn md sources bodies same erased).
 pose proof (completed_formation := Alli_impl _ formed
   (fun i body valid => direct_finished_body_transport Σ kn md sources same i body valid)).
 pose proof (inputs := nested_checked_block_inputs Σ kn _ _ completed_formation completed_erasure).
 pose proof (completed_env := direct_finished_block_environment Σ kn md sources same).
 assert (completed_wf : wf (arities_env Σ kn (direct_source_finished_block md sources)))
   by now rewrite completed_env.
 apply sq. exists (direct_source_finished_block md sources).
 refine ((((((((completed_wf, fresh), completed_erasure), sameUniverses), _), inputs), _), _), _).
 - exact (onNpars (direct_arities_formation Σ kn md sameUniverses wfAr)).
 - exact (nested_checked_block_shapes Σ kn _ completed_formation).
 - exact (direct_finished_block_surface Σ kn md sources wfAr hNormAr hInjAr surfaceMd same formed).
 - intro positive. refine (direct_finished_block_correct Σ kn md sources same
     (direct_arities_formation Σ kn md sameUniverses wfAr) formed _ positive).
   now rewrite <- (template_variance_okb_trans _ _ _ completed_erasure).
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
 unfold nested_inductive_with_arities, direct_raw_ext, direct_prefix in execution.
 cbv zeta in execution. cbn in execution.
 apply nested_direct_bind_some_inv in execution as [signature [arities rest]].
 apply nested_direct_bind_some_inv in rest as [bodies [checkedBodies returned]].
 rewrite own in checkedBodies.
 rewrite nested_prepared_inductive_bodies_prepare in checkedBodies.
 destruct (template_variance_okb (direct_finished_block signature bodies)) eqn:variance.
 2:{ destruct returned as [domain impossible]. discriminate (impossible domain). }
 apply nested_partial_bind_inv in returned as [[|] [accepted returned]];
   destruct returned as [domain finished]; specialize (finished domain);
   cbn in finished; [injection finished as <-|discriminate finished].

 destruct (nested_checked_bodies_formation guard resources Σ decls wfΣ translated kn raw
   signature bodies own (recover_arities signature arities) checkedBodies variance)
   as [[source [[[[[[[[wfAr fresh] erased] source_own] count] inputs] shapes] surface] formed]]].
 assert (kernel : direct_kernel_assumptions).
 { destruct resources as [injectivity normalization comparison guarded].
   exact {| kernel_injectivity := injectivity; kernel_normalization := normalization;
     kernel_comparison := comparison |}. }
 destruct (psound Σ wfΣ hretroW kernel kn source wfAr fresh decls translated _
   erased inputs source_own count shapes accepted) as [positive].
 apply sq. exists source. exact (((formed positive, erased), source_own), surface).
Qed.

Lemma nested_direct_prepared_arities_formation
 {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:GuardCheckerCorrect}
 guard (resources:direct_inductive_resources guard) (Σ:global_env_ext)
 {hretroW : RetroknowledgeWellformed Σ} decls
 (wfΣ:wf Σ) (translated:trans_global_decls Σ.1.(declarations)=Some decls)
 kn raw (own:raw.(Ast.Env.ind_universes)=Σ.2) signature
 (arities : direct_prepared_arities_worker decls Σ.1.(universes)
   (prepare_universes (direct_ext_constraints Σ.1.(universes) raw.(Ast.Env.ind_universes)))
   Σ.1.(retroknowledge) (direct_sortb use_sprop (direct_ext_levels Σ.1.(universes) raw.(Ast.Env.ind_universes)))
   (guard Σ.1.(universes) raw.(Ast.Env.ind_universes) Σ.1.(retroknowledge) (stage_completed decls))
   kn raw ↦ Some signature) :
 (direct_freshb kn decls = true) /\
 ∥ ∑ md, wf (arities_env Σ kn md) * (trans_mutual_signature md = signature) *
   (md.(ind_universes) = Σ.2) *
   (forall b, In b md.(ind_bodies) ->
     Forall (fun d => PCUICErasureNormalDeterminism.not_up d.(decl_type))
       (md.(ind_params) ,,, b.(ind_indices))) ∥.
Proof.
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
 exact (nested_direct_prepared_arities_formation guard resources Σ decls wfΣ translated kn raw own).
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
Context (valid_sort : sort -> bool)
  (sorts : forall s, valid_sort s = true <-> wf_sort (arities_env Σ kn md) s)
  guard (guarded : direct_recursive_guard_spec (Σ := arities_env Σ kn md) guard)
  (complete_guard : direct_recursive_guard_complete (Σ := arities_env Σ kn md) guard).
Local Definition settings := TemplateStagedDirectCheckCompleteness.staged_direct_settings wfAr hInj (comparison_neutral_injectivity hComparison) hNorm hComparison ds translated valid_sort sorts guard guarded complete_guard.

Theorem nested_inductive_body_execution_complete i body raw result
    (selected : nth_error md.(ind_bodies) i = Some body)
    (valid : on_ind_body (lift_typing typing) Σ kn md i body)
    (erased : trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) body = Some raw) :
  nested_inductive_body ds (nested_positivity_environment_of Σ.1) (global_ext_levels (arities_env Σ kn md)) (arities_env Σ kn md)
    valid_sort guard kn (trans_mutual_signature md) i (trans_inductive_signature body) raw ↦ result -> result=Some raw.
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
  symmetry. eapply direct_hasdef_unique.
  - exact (direct_finish_constructor_metadata_complete Σ kn md i body raw datas valid erased same).
  - exact finished.
Qed.

Theorem nested_inductive_bodies_execution_complete i bodies raws
 (selected:Alli(fun i body=>nth_error md.(ind_bodies)i=Some body)i bodies)
 (valid:Alli(on_ind_body(lift_typing typing)Σ kn md)i bodies)
 (erased:All2(fun body raw=>Box (trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)|
    (abstract_ind_instance md)body=Some raw))bodies raws):
 forall result,nested_inductive_bodies ds (nested_positivity_environment_of Σ.1)(global_ext_levels(arities_env Σ kn md))(arities_env Σ kn md)
  valid_sort guard kn(trans_mutual_signature md)i(map trans_inductive_signature bodies)raws ↦ result ->result=Some raws.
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
    (fixfree : condition Σ (nested_checked_declarations decls kn md) kn md)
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
      _ pending
      (direct_sortb use_sprop(global_ext_levels(arities_env Σ kn md)))(direct_sortb_spec(arities_env Σ kn md))
      _ guardPending completePending 0 md.(ind_bodies)raw.(Ast.Env.ind_bodies)
      (direct_all_bodies_selected md.(ind_bodies))(onInductives valid)(direct_translated_bodies kn md raw erased));
      exact checked. }
  subst bodies. cbn in returned. rw -signature in returned.
  have finished : direct_finished_block (completed_mutual_signature raw) raw.(Ast.Env.ind_bodies) = raw
    by destruct raw.
  rw finished (template_variance_okb_trans _ _ _ erased)
    (onVariance valid : pcuic_inductive_variance_ok kn md = true) in returned.
  apply nested_partial_bind_inv in returned as [positive [decision returned]].
  assert (positive = true).
  { eapply (pcomplete Σ wfΣ hretroW kernel kn md wfAr missing decls translated raw erased
      (nested_checked_block_inputs Σ kn md raw (onInductives valid) erased) own);
      try eassumption.
    unfold nested_checked_declarations in fixfree.
    rewrite (nested_staged_completed_prefix decls kn _
      ltac:(now apply (direct_freshb_spec _ _ _ translated))) in fixfree.
    exact fixfree. }
  subst positive. symmetry. eapply direct_hasdef_unique; [apply hasdef_ret|exact returned].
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
 direct_finish_constructor_metadata Σ kn (trans_mutual_signature md) i
   (trans_inductive_signature body) raw datas true ↦ Some checked /\
 nested_typed_exhaustive_check_constructors (staged_completed_view ds)
   (nested_positivity_environment_of Σ.1) kn rawmd (map ind_realargs md.(ind_bodies)) i
   checked.(Ast.Env.ind_ctors) ↦ true.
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
   (ind_relevance_compat bodyValid) evidence) as [cds [[[inputs encoded] _] _]].
 destruct(direct_block_positivity_correct wfAr hInj hHeads hNorm hComparison view kn md #|md.(ind_bodies)|
   #|md.(ind_params)| i cds datas inputs) as [result [computed sound]].
 pose proof(direct_hasdef_unique _ _ _ computed accepted) as same. subst result.
 destruct(sound eq_refl) as [positive].
 split; [exact finish|].
 assert (checked_ctors : checked.(Ast.Env.ind_ctors) = map direct_constructor_checked datas).
 { unfold direct_finish_constructor_metadata, direct_prepared_finish_constructor_metadata in finish.
   destruct (_ && _ && _); destruct finish as [domain result]; specialize (result domain);
     [injection result as <-; reflexivity|discriminate]. }
 rewrite checked_ctors.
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
 nested_inductive_body ds (nested_positivity_environment_of Σ.1)
   (global_ext_levels (arities_env Σ kn md)) (arities_env Σ kn md)
   valid_sort guard kn (trans_mutual_signature md) i (trans_inductive_signature body) raw ↦ Some checked /\
 nested_typed_exhaustive_check_constructors (staged_completed_view ds)
   (nested_positivity_environment_of Σ.1) kn rawmd (map ind_realargs md.(ind_bodies)) i
   checked.(Ast.Env.ind_ctors) ↦ true.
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
 assert (repaired_evidence : All2
   (direct_constructor_evidence (arities_env Σ kn md) kn #|md.(ind_bodies)| i
    (abstract_ind_instance md) md.(ind_params) body.(ind_indices) body.(ind_sort))
   (direct_staged_projection_metadata ds (direct_instanceb (global_ext_levels (arities_env Σ kn md))
    (arities_env Σ kn md)) kn (trans_mutual_signature md) i (trans_inductive_signature body) raw datas).(Ast.Env.ind_ctors)
   datas) by (rewrite direct_staged_projection_metadata_ctors; exact evidence).
 destruct (nested_finish_preserves_direct_acceptance Σ kn md wfAr hInj
   (comparison_neutral_injectivity hComparison) hNorm hComparison ds
   (@direct_environment_view _ _ _ _ contract) formed rawmd i body _ datas checked
   instance bodycount bodyValid repaired_evidence finished) as [metadata positive].
 split; [|exact positive]. unfold nested_inductive_body.
 eapply direct_bind_some; [exact original_typed|exact metadata].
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
 nested_inductive_bodies ds (nested_positivity_environment_of Σ.1)
   (global_ext_levels (arities_env Σ kn md)) (arities_env Σ kn md)
   valid_sort guard kn (trans_mutual_signature md) i (map trans_inductive_signature bodies) raws ↦ Some checked /\
 nested_typed_exhaustive_check_bodies (staged_completed_view ds)
   (nested_positivity_environment_of Σ.1) kn rawmd (map ind_realargs md.(ind_bodies)) i checked ↦ true.
Proof.
 induction selected as [i|i body bodies found selected ih] in raws,checked,execution |- *;
   destruct raws as [|raw raws]; cbn [map direct_inductive_bodies direct_prepared_inductive_bodies] in execution.
 - destruct execution as [domain finished]. specialize(finished domain). cbn in finished.
   injection finished as <-. split; apply hasdef_ret.
 - destruct execution as [domain impossible]. discriminate(impossible domain).
 - destruct execution as [domain impossible]. discriminate(impossible domain).
 - apply nested_direct_bind_some_inv in execution as [head [executed remaining]].
   apply nested_direct_bind_some_inv in remaining as [tail [executed_tail returned]].
   destruct returned as [domain finished]. specialize(finished domain). cbn in finished.
   injection finished as <-.
   destruct(direct_pending_metadata Σ kn md wfΣ wfAr own i body found)
     as [[valid declared consistent parameters indices sort wfparams wfindices]].
   destruct (nested_body_preserves_direct_acceptance Σ kn md wfAr hInj hNorm hComparison
     ds translated valid_sort sorts guard guarded (direct_arities_formation Σ kn md own wfAr)
     rawmd i body raw head instance bodycount valid declared consistent parameters indices sort
     wfparams wfindices executed) as [completed positive].
   destruct (ih raws tail executed_tail) as [completed_tail positive_tail].
   split.
   + cbn [map nested_inductive_bodies]. eapply direct_bind_some; [exact completed|].
     eapply direct_bind_some; [exact completed_tail|apply hasdef_ret].
   + cbn [nested_typed_exhaustive_check_bodies]. eapply hasdef_bind; eassumption.
Qed.
End Bodies.

Lemma direct_inductive_bodies_length ds levels constraints retro valid_sort guard kn signature i bodies raws checked :
 direct_inductive_bodies ds levels constraints retro valid_sort guard kn signature i bodies raws ↦ Some checked ->
 #|checked|=#|bodies|.
Proof.
 induction bodies as [|body bodies ih] in i,raws,checked |- *; destruct raws as [|raw raws];
   cbn[direct_inductive_bodies direct_prepared_inductive_bodies]; intro execution.
 - destruct execution as [domain result]. specialize (result domain). now injection result as <-.
 - destruct execution as [domain impossible]. discriminate(impossible domain).
 - destruct execution as [domain impossible]. discriminate(impossible domain).
 - apply nested_direct_bind_some_inv in execution as [head [first rest]].
   apply nested_direct_bind_some_inv in rest as [tail [executed returned]].
   destruct returned as [domain result]. specialize (result domain). injection result as <-.
   cbn. f_equal. exact(ih (S i) raws tail executed).
Qed.

(** Finishing the bodies preserves the staged signature. *)
Lemma nested_inductive_bodies_signatures ds prefix_constraints levels constraints valid_sort guard kn signature i bodies raws checked :
 nested_inductive_bodies ds prefix_constraints levels constraints valid_sort guard kn signature i bodies raws ↦ Some checked ->
 map completed_inductive_signature checked = bodies.
Proof.
 induction bodies as [|body bodies ih] in i, raws, checked |- *; destruct raws as [|raw raws];
   cbn [nested_inductive_bodies]; intro execution.
 - destruct execution as [domain result]. now specialize (result domain); injection result as <-.
 - destruct execution as [domain impossible]. discriminate (impossible domain).
 - destruct execution as [domain impossible]. discriminate (impossible domain).
 - apply nested_direct_bind_some_inv in execution as [out [head tail]].
   apply nested_direct_bind_some_inv in tail as [rest [tail returned]].
   destruct returned as [domain result]. specialize (result domain). injection result as <-.
   cbn. rewrite (ih _ _ _ tail). f_equal.
   unfold nested_inductive_body in head.
   apply nested_direct_bind_some_inv in head as [datas [_ finished]].
   unfold direct_finish_constructor_metadata, direct_prepared_finish_constructor_metadata in finished.
   destruct (_ && _ && _); destruct finished as [finish_domain finish_result]; specialize (finish_result finish_domain);
     [injection finish_result as <-; now destruct body|discriminate].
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
 pose (completed := direct_finished_block (trans_mutual_signature md) bodies).
 assert (instance : nested_template_instance completed = abstract_ind_instance md) by reflexivity.
 assert (bodycount : #|completed.(Ast.Env.ind_bodies)| = #|md.(ind_bodies)|).
 { change (#|bodies| = #|md.(ind_bodies)|).
   pose proof (direct_inductive_bodies_length _ _ _ _ _ _ _ _ _ _ _ _ checkedBodies) as size.
   now rewrite length_map in size. }
 destruct (nested_bodies_preserves_direct_acceptance Σ kn md wfΣ wfAr sameUniverses
   hInjAr hNormAr hComparisonAr _ pending
   (direct_sortb use_sprop (global_ext_levels (arities_env Σ kn md)))
   (direct_sortb_spec (arities_env Σ kn md)) _ guardPending completed 0 md.(ind_bodies)
   raw.(Ast.Env.ind_bodies) bodies instance bodycount
   (direct_all_bodies_selected md.(ind_bodies)) checkedBodies) as [checked_nested positive].
 assert (fresh : direct_freshb kn decls = true).
 { unfold direct_arities, direct_arities_with_universe_check in arities.
   destruct (direct_freshb kn decls); [reflexivity|].
   destruct arities as [fresh_domain impossible]. discriminate (impossible fresh_domain). }
 rewrite (nested_staged_completed_prefix _ _ _ fresh) in positive.
 pose proof (nested_inductive_bodies_signatures _ _ _ _ _ _ _ _ _ _ _ _ checked_nested) as signature.
 assert (counts : map (fun body => (completed.(Ast.Env.ind_npars) +
     template_assumptions body.(Ast.Env.ind_indices))%nat) completed.(Ast.Env.ind_bodies) =
     map ind_realargs md.(ind_bodies)).
 { rewrite <- (direct_arities_signature_counts Σ kn md (direct_arities_formation Σ kn md sameUniverses wfAr)).
   rewrite <- signature, map_map.
   apply map_ext. intros body.
   unfold direct_signature_realargs. cbn.
   rewrite direct_context_assumptions_trans.
   exact (f_equal (fun count => count + template_assumptions body.(Ast.Env.ind_indices))%nat
     (eq_sym (onNpars (direct_arities_formation Σ kn md sameUniverses wfAr)))). }
 unfold nested_inductive, nested_inductive_with_arities, direct_raw_ext, direct_prefix.
 cbv zeta. cbn.
 unfold direct_arities_worker, direct_prepared_arities_worker. rewrite direct_arities_with_prepared_universes own.
 rewrite (TemplateConversionFoundations.TemplateConversionEnvironment.template_summary_translated _ _ translated).
 eapply direct_bind_some; [exact arities|].
 rewrite nested_prepared_inductive_bodies_prepare.
 eapply direct_bind_some; [exact checked_nested|].
 cbv beta. rewrite variance.
 eapply hasdef_bind with (w := true); [|apply hasdef_ret].
 unfold template_nested_positivity_check, template_nested_typed_positive_block.
 rewrite counts. exact positive.
Qed.
