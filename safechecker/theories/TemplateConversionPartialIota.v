(* Distributed under the terms of the MIT license. *)
(** Relevant iota follows translated constructor and branch metadata. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCases
 PCUICGlobalEnv PCUICAnnotatedSpine PCUICAlphaAdmissible PCUICEquality PCUICCtxInst
 PCUICUnivSubst PCUICBranchInstantiation.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICComputationalNormalSound
 PCUICNormalSound.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionCase
 TemplateConversionContexts TemplateConversionEnvironment TemplateConversionPartial
 TemplateConversionPartialGraph TemplateConversionPartialReduction TemplateConversionPartialSimulation
 TemplateConversionTranslation TemplateMetadataCompleteness PartialFixpointGraph TemplateConversionLocalModel.
From Partial Require Import Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Iota.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).
Context `{model : template_local_model declarations universes}.

Lemma template_partial_iota Γ ci p c brs md id cd br k inst args result
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (relevant : id.(ind_relevance) = Relevant)
 (constructor : nth_error id.(ind_ctors) k = Some cd)
 (branch : nth_error brs k = Some br)
 (shape : eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd))
 (consistent : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
 (parameters : ctx_inst (typing Σ) Γ p.(pparams) (List.rev (subst_instance p.(puinst) md.(ind_params))))
 (arity : #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat)
 (instances : universes.(template_instance_compare) inst p.(puinst) = Some true)
 (exposed : template_local_call (request_whnf (trans_local Γ) (trans c))
   (Some (trans (tConstruct ci.(ci_ind) k inst args))))
 (reduced : template_local_call (request_whnf (trans_local Γ) (trans (iota_red ci.(ci_npar) p args br))) result) :
 template_local_call (request_whnf (trans_local Γ) (trans (tCase ci p c brs))) result.
Proof.
 destruct (template_declared_inductive wfΣ translated declared) as [rawmd [rawid [[block raw] lookup]]].
 apply template_generic_whnf_case.
 unfold TemplatePartial.p_case_step.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw lookup (template_translated_relevance _ _ _ _ _ _ raw) relevant.
 eapply template_generic_bind; [apply template_generic_head; exact exposed|].
 cbn [trans]. rw (AstUtils.decompose_app_mkApps (Ast.tConstruct _ _ _) _ eq_refl).
 cbn [template_erased_predicate]. rw ReflectEq.eqb_refl.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw instances nth_error_map branch /=.
 rw (template_translated_inductive_constructors _ _ _ _ _ _ raw) nth_error_map constructor /=.
 rw (template_fields_context_branch _ _ _ _ _ _ block consistent parameters shape) -map_skipn.
 destruct (template_iota_substitution ci.(ci_npar) p br args arity) as [values [computed reduct]].
 rw computed /= reduct. apply template_generic_head. exact reduced.
Qed.

Theorem template_partial_typed_iota
 {Γ ci p brs md id br k inst args T} result
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (relevant : id.(ind_relevance) = Relevant)
 (branch : nth_error brs k = Some br)
 (arity : #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat)
 (typed : typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k inst args) brs) T)
 (instances : universes.(template_instance_compare) inst p.(puinst) = Some true)
 (reduced : template_local_call (request_whnf (trans_local Γ) (trans (iota_red ci.(ci_npar) p args br))) result) :
 template_local_call (request_whnf (trans_local Γ)
   (trans (tCase ci p (tConstruct ci.(ci_ind) k inst args) brs))) result.
Proof.
 destruct (ComputationalSoundness.annotated_case_parts typed)
   as [ps [md0 [id0 [actual [returned [scrutinee [side branches]]]]]]].
 assert (same : md0 = md /\ id0 = id).
 { pose proof actual as left. pose proof declared as right.
   unshelve eapply declared_inductive_to_gen in left; tea.
   unshelve eapply declared_inductive_to_gen in right; tea.
   exact (declared_inductive_inj right left). }
 destruct same as [-> ->].
 destruct (inversion_tConstruct_decl scrutinee) as [md0 [id0 [cd [constructor consistent0]]]].
 assert (same : md0 = md /\ id0 = id).
 { pose proof (proj1 constructor) as left. pose proof declared as right.
   unshelve eapply declared_inductive_to_gen in left; tea.
   unshelve eapply declared_inductive_to_gen in right; tea.
   exact (declared_inductive_inj right left). }
 destruct same as [-> ->].
 pose proof (parameters := template_case_parameters wfΣ declared side).
 assert (consistent : consistent_instance_ext Σ md.(ind_universes) p.(puinst)).
 { destruct side. assumption. }
 destruct branches as [size branches].
 pose proof (shape := (All2i_nth_error branches (proj2 constructor) branch).1).
 eapply template_partial_iota; [exact declared|exact relevant|exact (proj2 constructor)|exact branch|
   exact shape|exact consistent|exact parameters|exact arity|exact instances| |exact reduced].
 apply template_partial_simulate_constructor.
Qed.
End Iota.
