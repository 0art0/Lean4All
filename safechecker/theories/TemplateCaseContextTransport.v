(* Distributed under the terms of the MIT license. *)
From MetaRocq.SafeChecker Require Import PCUICEqualityDec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
(** * Predicate and branch context transport shared by direct checkers *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCases PCUICEquality
  PCUICAnnotatedCumulTyping PCUICAnnotatedSpine PCUICAnnotatedBeta PCUICWfUniverses PCUICCtxInst
  PCUICConversionBoundary PCUICGlobalEnv PCUICContextSubst PCUICAnnotatedTypingBoundary PCUICLiftSubst PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComplete
  PCUICComputationalNormalSound PCUICAlphaCase PCUICNormalSound.
From MetaRocq.PCUIC.Typing Require Import PCUICRenameTyp PCUICContextConversionTyp PCUICWeakeningTyp PCUICSubstCongr PCUICClosedTyp.
From MetaRocq.PCUIC Require Import PCUICCaseInstantiation PCUICSubslet PCUICSubstitution.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SafeChecker Require Import PCUICCaseParameters PCUICSafeConversionView TemplateBidirectional TemplateAnnotationSearch
  TemplateCaseTyping TemplateAnnotationCompleteness TemplateMetadataCompleteness TemplateElaborationCompleteness
   TemplateGlobalApplicationCompleteness.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Template Require Ast.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool Logic.Eqdep_dec.
Set Default Goal Selector "!".
Local Open Scope type_scope.


From MetaRocq.SafeChecker Require Export TemplateCaseCompleteness.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.


Lemma predicate_context_conversion_from_spines {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Γ ci md id p p'}
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (pred : wf_predicate md id p) (pred' : wf_predicate md id p')
    (cu : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
    (cu' : consistent_instance_ext Σ md.(ind_universes) p'.(puinst))
    (hw : wf_local Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p))
    (hw' : wf_local Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p'))
    (cache : eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) md id))
    (cache' : eq_context_upto_names p'.(pcontext) (ind_predicate_context ci.(ci_ind) md id))
    (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
    (arguments : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
      (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
      (List.rev (ind_telescope md id p.(puinst)))) :
  conv_ctx Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
    (Γ ,,, case_predicate_context ci.(ci_ind) md id p').
Proof.
  pose proof (hwΓ := (All_local_env_app_inv hw).1).
  assert (count : context_assumptions md.(ind_params) = #|p.(pparams)|).
  { rw -(declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 declared)).
    symmetry. exact (proj1 pred). }
  assert (count' : context_assumptions md.(ind_params) = #|p'.(pparams)|).
  { rw -(declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 declared)).
    symmetry. exact (proj1 pred'). }
  destruct (alpha_case_params_conv_subslet (wfΣ := wfΣ) hwΓ declared cu cu' instances
    count count' arguments) as [sp [sp' [sub [sub' compared]]]].
  pose proof (parts := cumul_ctx_inst_All2 arguments).
  pose proof (prefix := All2_firstn _ _ _ _ _ #|p.(pparams)| parts).
  rw (firstn_app_left _ _ _ eq_refl) in prefix.
  assert (same_count : #|p.(pparams)| = #|p'.(pparams)|) by lia.
  rw same_count (firstn_app_left _ _ _ eq_refl) in prefix.
  assert (parameters : All2 (fun a a' => ∑ A, typing Σ Γ a A *
      cumulSpec0 typing Σ Γ Conv a a' A) p.(pparams) p'.(pparams)).
  { eapply All2_impl; [exact prefix|]. intros a a' [A [conv [ha ha']]].
    exists A. exact (ha, conv). }
  rw (case_predicate_context_eq cache) (case_predicate_context_eq cache') in hw, hw' |- *.
  exact (alpha_predicate_ctx_cc_names (wfΣ := wfΣ) hwΓ declared cu cu' instances
    count count' sub sub' compared parameters cache cache' hw hw').
Qed.
Section PredicateTransport.
Context {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).


(** Branch-context transport needs only the constructor declaration and the
    checked parameter walks. Its well-formedness certificates are derived,
    rather than supplied by metadata validation. *)
Lemma reconstructed_branch_context_conversion {Γ ind k md id cd p p' br br'}
    (hwΓ : wf_local Σ Γ) (declared : declared_constructor Σ (ind, k) md id cd)
    (instance : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
    (instance' : consistent_instance_ext Σ md.(ind_universes) p'.(puinst))
    (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
    (parameters : ctx_inst (typing Σ) Γ p.(pparams)
      (List.rev (subst_instance p.(puinst) md.(ind_params))))
    (parameters' : ctx_inst (typing Σ) Γ p'.(pparams)
      (List.rev (subst_instance p'.(puinst) md.(ind_params))))
    (arguments : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
      (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
      (List.rev (ind_telescope md id p.(puinst))))
    (cache : eq_context_upto_names br.(bcontext) (cstr_branch_context ind md cd))
    (cache' : eq_context_upto_names br'.(bcontext) (cstr_branch_context ind md cd)) :
  conv_ctx Σ (Γ ,,, case_branch_context ind md p (forget_types br.(bcontext)) cd)
    (Γ ,,, case_branch_context ind md p' (forget_types br'.(bcontext)) cd).
Proof.
  assert (count : context_assumptions md.(ind_params) = #|p.(pparams)|).
  { pose proof (bound := ctx_inst_length parameters).
    now rw context_assumptions_rev context_assumptions_subst_instance in bound. }
  assert (count' : context_assumptions md.(ind_params) = #|p'.(pparams)|).
  { pose proof (bound := ctx_inst_length parameters').
    now rw context_assumptions_rev context_assumptions_subst_instance in bound. }
  destruct (alpha_case_params_conv_subslet (wfΣ := wfΣ) hwΓ (proj1 declared)
    instance instance' instances count count' arguments) as [sp [sp' [sub [sub' compared]]]].
  pose proof (hw := recovered_constructor_context_wf wfΣ (p := p) hwΓ declared instance parameters cache).
  pose proof (hw' := recovered_constructor_context_wf wfΣ (p := p') hwΓ declared instance' parameters' cache').
  rw (case_branch_context_eq cache) (case_branch_context_eq cache') in hw, hw' |- *.
  exact (alpha_branch_ctx_cc_names (wfΣ := wfΣ) hwΓ declared instance instance' instances
    count count' sub sub' compared cache cache' hw hw').
Qed.
End PredicateTransport.
