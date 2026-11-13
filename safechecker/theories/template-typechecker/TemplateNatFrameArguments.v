(* Distributed under the terms of the MIT license. *)
(** Independently check the dependent arguments of a certified decision frame.
    Neither observing a frame nor supplying raw arguments establishes typing.
    Proof-map arguments are passed to ordinary checking without evaluation. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree
 PCUICNatLiteralSyntax PCUICNatBooleanFrame PCUICSubslet PCUICSubstCongr
 PCUICCtxInst PCUICContextSubst PCUICClosedTyp PCUICSubstitution PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
 PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts
 TemplateDirectCheck TemplateDirectCheckApplication TemplateDirectConversionModel
 TemplateConversionEnvironmentModel TemplateConversionFoundations TemplateConversionSplitInferred
 TemplateNatBooleanFrameValidation.
From Partial Require Import Util Partial.
Local Open Scope type_scope.

Definition arithmetic_frame_argument_inputs declarations universes valid_sort valid_instance context arguments :=
 map (fun argument => (argument, fun expected =>
  direct_check declarations universes context
   (arithmetic_frame_infer declarations universes valid_sort valid_instance argument context) expected)) arguments.

Definition arithmetic_frame_arguments_check declarations universes valid_sort valid_instance
 nind bind negate positive negative context arguments :=
 direct_arguments declarations universes context
  (List.rev (arithmetic_raw_frame_context nind bind negate positive negative)) []
  (arithmetic_frame_argument_inputs declarations universes valid_sort valid_instance context arguments).

Lemma arithmetic_context_subst_assumptions Δ args sigma :
 context_subst Δ args sigma -> is_assumption_context Δ -> sigma = List.rev args.
Proof.
 intros relation;induction relation;intros assumptions.
 - reflexivity.
 - rewrite List.rev_app_distr;cbn. f_equal. apply IHrelation.
   exact assumptions.
 - discriminate assumptions.
Qed.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations} (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 valid_sort valid_instance
 (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u)
 {key boolean : kername}.

Theorem arithmetic_frame_arguments_check_correct raw_negate raw_positive raw_negative raw_body
 (certificate : arithmetic_frame_body_certificate (Σ := Σ) (key := key) (boolean := boolean)
  raw_negate raw_positive raw_negative raw_body) Γ arguments :
 wf_local Σ Γ ->
 exists result,
 arithmetic_frame_arguments_check declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) (mkInd boolean 0) raw_negate raw_positive raw_negative (trans_local Γ) arguments ↦ result /\
 match result with None => True | Some _ =>
 ∥ ∑ source_arguments,
  subslet Σ Γ (List.rev source_arguments)
   (arithmetic_boolean_frame_context key boolean
    (checked_frame_negate _ _ _ _ certificate) (checked_frame_positive _ _ _ _ certificate)
    (checked_frame_negative _ _ _ _ certificate)) *
  (map trans source_arguments = arguments) ∥ end.
Proof.
 intros local.
 destruct (checked_frame_erasures _ _ _ _ certificate) as [negate_erased [positive_erased [negative_erased body_erased]]].
 pose proof (completed_direct_environment_contract wfΣ declarations translated) as environment.
 pose proof (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated)
  as comparison.
 let source := constr:(arithmetic_boolean_frame_context key boolean
   (checked_frame_negate _ _ _ _ certificate) (checked_frame_positive _ _ _ _ certificate)
   (checked_frame_negative _ _ _ _ certificate)) in
 set (source_context := source).
 assert (extended : wf_local Σ (Γ ,,, source_context)).
 { apply (wf_local_weaken (wfΣ := wfΣ));[exact local|].
   exact (typing_wf_local (checked_frame_body_typed _ _ _ _ certificate)). }
 assert (contracts : All (fun input => direct_check_contract (Σ := Σ) Γ input.1 input.2)
  (arithmetic_frame_argument_inputs declarations (template_universes Σ)
   valid_sort valid_instance (trans_local Γ) arguments)).
 { induction arguments as [|argument arguments ih];constructor;[|exact ih].
   intros A s sorted. eapply (direct_check_correct wfΣ hInj hNorm hComparison environment comparison);
    [exact sorted|].
   exact (arithmetic_frame_infer_correct wfΣ hInj hHeads hNorm hComparison
    translated valid_sort valid_instance sorts instances Γ argument local). }
 assert (walk_context : wf_local Σ (Γ ,,, List.rev
    (subst_telescope [] 0 (List.rev source_context)))).
 { rewrite subst_telescope_empty, List.rev_involutive. exact extended. }
 destruct (direct_arguments_correct (declarations := declarations) wfΣ Γ (List.rev source_context) []
  (arithmetic_frame_argument_inputs declarations (template_universes Σ)
   valid_sort valid_instance (trans_local Γ) arguments) walk_context contracts)
  as [result [computed accepted]].
 exists result. split.
 - unfold arithmetic_frame_arguments_check.
   unfold trans_local in computed. rewrite List.map_rev in computed.
   unfold source_context in computed.
   rewrite arithmetic_boolean_frame_context_erasure in computed.
   rewrite negate_erased, positive_erased, negative_erased in computed.
   exact computed.
 - destruct result as [answer|];[|exact I]. destruct accepted as [[source_arguments [walk erased]]].
   rewrite subst_telescope_empty in walk.
   pose proof (ctx_inst_subslet (wfΣ := wfΣ) extended walk) as substituted.
   pose proof (arithmetic_context_subst_assumptions _ _ _
    (ctx_inst_context_subst walk)) as reverse_arguments.
   assert (assumptions : is_assumption_context source_context) by reflexivity.
   rewrite (reverse_arguments assumptions) in substituted.
   apply sq. exists source_arguments. split;[exact substituted|].
   unfold arithmetic_frame_argument_inputs in erased.
   rewrite map_map in erased. cbn beta iota in erased.
   rewrite map_id in erased. exact erased.
Qed.
(** Successful argument checking also yields a typed instance of the one
    checked Source frame body, with exactly the raw substitution supplied. *)
Corollary arithmetic_frame_arguments_body_instance raw_negate raw_positive raw_negative raw_body
 (certificate : arithmetic_frame_body_certificate (Σ := Σ) (key := key) (boolean := boolean)
  raw_negate raw_positive raw_negative raw_body) Γ arguments result :
 wf_local Σ Γ ->
 arithmetic_frame_arguments_check declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) (mkInd boolean 0) raw_negate raw_positive raw_negative (trans_local Γ) arguments
  ↦ Some result ->
 ∥ ∑ body, (Σ ;;; Γ |- body : literal_nat_type key) *
  (trans body = Ast.subst (List.rev arguments) 0 raw_body) ∥.
Proof.
 intros local observed.
 destruct (arithmetic_frame_arguments_check_correct raw_negate raw_positive raw_negative raw_body
  certificate Γ arguments local) as [answer [computed accepted]].
 pose proof (direct_hasdef_unique _ _ _ computed observed) as same.
 subst answer.
 destruct accepted as [[source_arguments [arguments_typed erased]]].
 set (source_context := arithmetic_boolean_frame_context key boolean
  (checked_frame_negate _ _ _ _ certificate) (checked_frame_positive _ _ _ _ certificate)
  (checked_frame_negative _ _ _ _ certificate)).
 pose proof (weaken_ctx (wfΣ := wfΣ) Γ local
  (checked_frame_body_typed _ _ _ _ certificate)) as body_typed.
 apply sq. exists (subst0 (List.rev source_arguments) (checked_frame_body _ _ _ _ certificate)).
 split.
 - pose proof (substitution (wfΣ := wfΣ) (Γ := Γ) (Γ' := source_context) (Δ := [])
    (s := List.rev source_arguments) (t := checked_frame_body _ _ _ _ certificate)
    (T := literal_nat_type key) arguments_typed body_typed) as instantiated.
   cbn [subst_context app_context subst0 subst literal_nat_type List.map] in instantiated.
   exact instantiated.
 - unfold subst0. rewrite TemplateConversionTranslation.trans_subst, List.map_rev, erased.
   now rewrite (proj2 (proj2 (proj2 (checked_frame_erasures _ _ _ _ certificate)))).
Qed.

End Correctness.
