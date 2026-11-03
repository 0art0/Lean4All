From MetaRocq.SafeChecker Require Import TemplateNestedPositivityTypedExhaustive.
(* Distributed under the terms of the MIT license. *)
(** Exact completed results on well-formed nested declarations. Existing typing,
    comparison and guard-completeness resources discharge all other checks;
    execution-result positivity completeness rules out rejection. No ordinary
    positivity or recursive-inspection accessibility premise is needed. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree PCUICAst PCUICTyping PCUICCumulativitySpec PCUICCtxInst.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateVariance.
From MetaRocq.SafeChecker Require Import TemplateDirectInductiveAssembly TemplateDirectInductiveCheck
  TemplateDirectInductiveMetadata TemplateDirectInductiveTyping TemplateDirectInductiveCorrectness
  TemplateDirectArityCheck TemplateDirectEnvCheck TemplateEnvUniverses TemplateStagedEnvironment
  TemplateDirectConstructorSortCompleteness TemplateDirectInductiveSortTransport
  TemplateDirectInductiveSorts TemplateDirectProjectionFields TemplateDirectBlockPositivity
  TemplateDirectConstructorCheck TemplateDirectBlockConstructors TemplateDirectCheck
  TemplateDirectCheckRecursive TemplateDirectCheckAcceptanceHelpers TemplateDirectCheckCompleteness TemplateStagedDirectCheck TemplateDirectConversionModel
  TemplateConversionFoundations TemplateConversionEnvironmentModel
  TemplateConstructorCompleteness TemplateConstructorSortCompleteness TemplateIndCheck PCUICTelescopeType PCUICConstructorType.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool Program.Equality.
Set Default Goal Selector "!".
Local Open Scope type_scope.

From MetaRocq.SafeChecker Require Import TemplateDirectInductiveCompleteness
 TemplateStagedBlockConstructors TemplateNestedInductiveCheck TemplateNestedInductiveTyping TemplateNestedInductiveCorrectness
 TemplateNestedPositivity TemplateNestedPositivityRawSoundness TemplateNestedPositivityTypedCorrectness
 TemplateNestedPositivityTypedExecutionCompleteness TemplateNestedPositivityFixfree TemplateDirectKernelEnvironment PCUICNestedPositivityConstructorShape
 TemplateNestedInductiveCheck TemplateNestedPositivityLinks.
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
  (hInj : Property1 (arities_env Σ kn md))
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
    (free : All (fun cd => condition Σ (staged_completed_view ds) kn md i cd.(cstr_type)) body.(ind_ctors))
    (valid : on_ind_body (lift_typing typing) Σ kn md i body)
    (erased : trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) body = Some raw)
    (same : Forall2 (fun cd data => trans_constructor_body kn #|md.(ind_bodies)| #|md.(ind_params)|
        (abstract_ind_instance md) cd = data.(direct_constructor_checked) /\
      Forall2 (eq_sort (arities_env Σ kn md)) (map decl_sort cd.(cstr_args)) data.(direct_constructor_sorts)) body.(ind_ctors) datas) :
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
   destruct(TemplateDirectBlockPositivity.All_hd formed)as[[typed shape]positive].
   destruct(ih(TemplateDirectBlockPositivity.All_tl formed))as[tail].
   apply sq. constructor;[split;[split|];assumption|exact tail]. }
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
Local Definition settings := TemplateStagedDirectCheck.staged_direct_settings wfAr hInj (comparison_neutral_injectivity hComparison) hNorm hComparison ds translated valid_sort sorts guard guarded complete_guard.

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
    rw (staged_quot_names_translated _ _ translated). exact checked. }
  pose proof(nested_direct_bind_known_some _ _ datas result first execution)as finished.
  pose proof (fixfree i body selected) as free.
  eapply nested_finish_constructor_execution_complete; eassumption.
Qed.

Theorem nested_inductive_bodies_execution_complete i bodies raws
 (selected:Alli(fun i body=>nth_error md.(ind_bodies)i=Some body)i bodies)
 (valid:Alli(on_ind_body(lift_typing typing)Σ kn md)i bodies)
 (erased:All2(fun body raw=>trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)|
    (abstract_ind_instance md)body=Some raw)bodies raws):
 forall result,nested_inductive_bodies positivity ds (nested_positivity_environment_of Σ.1)(global_ext_levels(arities_env Σ kn md))(arities_env Σ kn md)
  valid_sort guard kn(trans_mutual_signature md)rawmd i(map trans_inductive_signature bodies)raws ↦ result ->result=Some raws.
Proof.
 induction erased as[|body raw bodies raws erased rest ih]in i,selected,valid|-*;intros result execution.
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
  destruct (guarded Σ _ wfΣ prefix) as [guardPrefix], (guards_complete Σ _ wfΣ prefix) as [completePrefix].
  pose (settings := TemplateDirectCheckCompleteness.public_direct_settings wfΣ hInj (comparison_neutral_injectivity hComparison) hNorm hComparison translated
    (direct_sortb use_sprop (global_ext_levels Σ)) (direct_sortb_spec Σ) _ guardPrefix completePrefix).
  pose proof (arity := direct_arities_complete settings translated kn md raw valid fresh ltac:(now rw rawown -own) signature).
  pose proof (pending := stage_arities_translation Σ decls kn md translated).
  destruct (injectivity _ wfAr) as [hInjAr], (normalization _ wfAr) as [hNormAr], (comparison _ wfAr) as [hComparisonAr],
    (guarded _ _ wfAr pending) as [guardPending], (guards_complete _ _ wfAr pending) as [completePending].
  assert(missing:lookup_env Σ kn=None)by(now apply fresh_global_iff_lookup_global_None).
  assert(prefixCompleted:trans_global_decls Σ.1.(declarations)=
    Some(staged_completed_view(stage_arities decls kn(trans_mutual_signature md)))).
  { rw(nested_staged_completed_prefix decls kn _ ltac:(now apply(direct_freshb_spec _ _ _ translated))).
    exact translated. }
  assert(instance:nested_template_instance raw=abstract_ind_instance md).
  { unfold nested_template_instance,abstract_ind_instance. now rw rawown own. }
  pose proof(template_translated_block_length kn md raw erased)as bodycount.
  unfold nested_inductive,direct_raw_ext,direct_prefix in execution.
  cbv zeta in execution.
 cbn in execution.
  unfold direct_arities_worker, direct_prepared_arities_worker in execution. rw direct_arities_with_prepared_universes in execution. rw rawown in execution.
  rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated) in execution.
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
