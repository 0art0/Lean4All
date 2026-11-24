From MetaRocq.SafeChecker Require Import TemplateNatZeroHead.
From MetaRocq.SafeChecker Require Import TemplateNatClosedCertificate.
From MetaRocq.SafeChecker Require Import TemplateNatCharacterBooleanHeadProposal.
From MetaRocq.SafeChecker Require Import TemplateNatBooleanHeadProposal TemplateNatLocalBooleanHeadProposal.
(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils PartialFixpoint CertifiedShortcut.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.Common Require NatLit.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
 PCUICPrimitiveFree PCUICNatLiteralShape PCUICNatLiteralSyntax PCUICNatLiteralTyping
 PCUICNatLiteralInversion PCUICNatLiteralInjectivity PCUICAnnotatedCumulTyping PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateConversionOrigins TemplateConversionSplitNeutrals TemplateConversionSplitTotality
 TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectDeclarationCheck
 TemplateDirectConversionModel TemplateConversionEnvironmentModel TemplateNatArithmeticValidation
 TemplateNatArithmeticEvaluator TemplateNatArithmeticBackend TemplateCertifiedStrategy
 TemplateNatArithmeticBackendProofs TemplateNatBooleanBackend TemplateNatBooleanBackendProofs TemplateNatWorkerEvaluator TemplateNatWorkerBackend.
From Partial Require Import Partial Util PFix.
Local Open Scope type_scope.

Section Refinement.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 declarations (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 valid_sort valid_instance
 (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u).

Lemma arithmetic_worker_evaluated_comparison Γ context ind lhs rhs a b :
 wf_local Σ Γ -> trans_local Γ = context ->
 arithmetic_worker_value_correct (Σ := Σ) lhs ind a ->
 arithmetic_worker_value_correct (Σ := Σ) rhs ind b ->
 graph (TemplateSplit.step declarations (template_universes Σ))
   (split_compare context (Ast.tInd ind []) Sort.type1 context (Ast.tInd ind []) Sort.type1
      (arithmetic_worker_expression_raw lhs) (arithmetic_worker_expression_raw rhs)) (Some (NatLit.eqb a b)).
Proof.
 intros local erased_context left_value right_value.
 destruct (arithmetic_worker_value_in_context wfΣ _ _ _ left_value Γ local)
   as [[left [[typed_left erased_left] converted_left]]].
 destruct (arithmetic_worker_value_in_context wfΣ _ _ _ right_value Γ local)
   as [[right [[typed_right erased_right] converted_right]]].
 pose proof (conv_typing wfΣ _ _ _ _ converted_left).2 as typed_native.
 destruct (literal_typed_metadata Σ Γ (tNat ind a) (tInd ind [] []) typed_native)
   as [md [[view found] member]].
 destruct ind as [key index]; cbn in member; subst index.
 pose proof (literal_rule_type_typing Γ key md view local found) as sorted.
 pose (problem := {| PCUICSafeConversionView.problem_context := Γ; PCUICSafeConversionView.problem_left := left; PCUICSafeConversionView.problem_right := right;
   PCUICSafeConversionView.problem_type := tInd (mkInd key 0) [] []; PCUICSafeConversionView.problem_sort := Sort.type1;
   PCUICSafeConversionView.problem_kind := CompareValue; PCUICSafeConversionView.problem_left_typed := sq typed_left;
   PCUICSafeConversionView.problem_right_typed := sq typed_right; PCUICSafeConversionView.problem_type_sorted := sq sorted |}).
 destruct (template_split_value_total wfΣ hInj hHeads hNorm hComparison translated
    (origin_own_request problem) eq_refl) as [answer [execution agreement]].
 change (answer = true <-> ∥ convSpec0 typing Σ Γ left right (literal_nat_type key) ∥) in agreement.
 assert (numeric : (∥ convSpec0 typing Σ Γ left right (literal_nat_type key) ∥) <-> a = b).
 { split.
   - intros [converted]. eapply (literal_conversion_injective wfΣ hNorm hInj hHeads).
     eapply conv_Trans; [exact (typing_closed_context typed_left)| |].
     + now apply conv_Sym.
     + eapply conv_Trans; [exact (typing_closed_context typed_left)|exact converted|exact converted_right].
   - intros same; subst b. apply sq.
     eapply conv_Trans; [exact (typing_closed_context typed_left)|exact converted_left|].
     now apply conv_Sym. }
 assert (answer_equal : answer = NatLit.eqb a b).
 { apply Bool.eq_true_iff_eq. rewrite agreement, numeric. symmetry. apply NatLit.eqb_eq. }
 change (graph (TemplateSplit.step declarations (template_universes Σ))
  (split_compare (trans_local Γ) (trans (tInd (mkInd key 0) [] [])) Sort.type1
   (trans_local Γ) (trans (tInd (mkInd key 0) [] [])) Sort.type1 (trans left) (trans right)) (Some answer)) in execution.
 rewrite answer_equal in execution.
 rewrite erased_context, erased_left, erased_right in execution. exact execution.
Qed.

Lemma arithmetic_worker_compare_proposal_sound :
 proposal_sound (TemplateSplit.step declarations (template_universes Σ))
  (arithmetic_worker_compare_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intros q result observed. destruct q as [request|context A s context' B r lhs rhs|context context' lhs rhs];
  cbn [arithmetic_worker_compare_proposal] in observed;
  try (apply arithmetic_validation_return_inv in observed; discriminate observed).
 destruct (eqb_template_term lhs rhs) eqn:identical.
 - apply arithmetic_validation_return_inv in observed. injection observed as <-.
   destruct (eqb_template_term_spec lhs rhs) as [same|different]; [subst rhs|discriminate identical].
   apply (orec_returns_graph (TemplateSplit.step declarations (template_universes Σ))
     (split_compare context A s context' B r lhs lhs)).
   change (orec_returns (TemplateSplit.step declarations (template_universes Σ))
     (TemplateSplit.compare_step declarations (template_universes Σ) context A s context' B r lhs lhs)
     (Some true)).
   unfold TemplateSplit.compare_step. rewrite template_partial_shortcut_reflexive. constructor.
 - destruct (arithmetic_context_same context context' && negb (Sort.is_sprop s) && negb (Sort.is_sprop r) &&
       eqb_template_term A B) eqn:eligible;
     [|apply arithmetic_validation_return_inv in observed; discriminate observed].
   apply andb_true_iff in eligible as [eligible same_type].
   apply andb_true_iff in eligible as [eligible right_sort].
   apply andb_true_iff in eligible as [same_context left_sort].
   apply arithmetic_context_same_sound in same_context. subst context'.
   apply negb_true_iff in left_sort; apply negb_true_iff in right_sort.
   destruct (eqb_template_term_spec A B) as [types|different]; [subst B|discriminate same_type].
   destruct A; try (apply arithmetic_validation_return_inv in observed; discriminate observed).
   destruct u as [|level rest]; [|apply arithmetic_validation_return_inv in observed; discriminate observed].
   destruct (arithmetic_worker_reify_with declarations lhs) as [left_expression|] eqn:parsed_left;
    [|apply arithmetic_validation_return_inv in observed; discriminate observed].
   destruct (arithmetic_worker_reify_with declarations rhs) as [right_expression|] eqn:parsed_right;
    [|apply arithmetic_validation_return_inv in observed; discriminate observed].
   destruct (arithmetic_worker_is_call left_expression || arithmetic_worker_is_call right_expression);
    [|apply arithmetic_validation_return_inv in observed; discriminate observed].
   apply arithmetic_validation_bind_inv in observed.
   destruct observed as [[checked|] [context_checked observed]];
    [destruct checked|apply arithmetic_validation_return_inv in observed; discriminate observed].
   apply arithmetic_validation_bind_inv in observed.
   destruct observed as [[[i a]|] [left_checked observed]];
    [|apply arithmetic_validation_return_inv in observed; discriminate observed].
   apply arithmetic_validation_bind_inv in observed.
   destruct observed as [[[j b]|] [right_checked observed]];
    [|apply arithmetic_validation_return_inv in observed; discriminate observed].
   cbn in observed. destruct (eqb i ind && eqb j ind) eqn:family;
    [|apply arithmetic_validation_return_inv in observed; discriminate observed].
   apply andb_true_iff in family as [left_family right_family].
   apply eqb_eq in left_family; apply eqb_eq in right_family. subst i j.
   apply arithmetic_validation_return_inv in observed. injection observed as <-.
   destruct (arithmetic_context_validated wfΣ hInj hHeads hNorm hComparison declarations translated valid_sort valid_instance sorts instances context context_checked) as [[Γ [local erased_context]]].
   pose proof (arithmetic_worker_evaluate_sound wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances left_expression ind a left_checked) as left_value.
   pose proof (arithmetic_worker_evaluate_sound wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances right_expression ind b right_checked) as right_value.
   rewrite <- (arithmetic_worker_reify_with_exact declarations lhs left_expression parsed_left),
     <- (arithmetic_worker_reify_with_exact declarations rhs right_expression parsed_right).
   eapply (TemplateConversionTwoContextsRelevance.template_split_compare_relevance
     declarations (template_universes Σ) (backend := template_completed_backend declarations (template_universes Σ)))
       with (s := Sort.type1) (r := Sort.type1).
   + cbn. now rewrite left_sort.
   + cbn. now rewrite right_sort.
   + exact (arithmetic_worker_evaluated_comparison Γ context ind left_expression right_expression a b
       local erased_context left_value right_value).
Qed.

Lemma arithmetic_worker_compare_proposal_total :
 proposal_total (arithmetic_worker_compare_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intros q. assert (runs : exists result,
   arithmetic_worker_compare_proposal declarations (template_universes Σ) valid_sort valid_instance q ↦ result).
 { destruct q as [request|context A s context' B r lhs rhs|context context' lhs rhs];
   cbn [arithmetic_worker_compare_proposal]; try (eexists; apply hasdef_ret).
   destruct (eqb_template_term lhs rhs); [eexists; apply hasdef_ret|].
   destruct (arithmetic_context_same context context' && negb (Sort.is_sprop s) && negb (Sort.is_sprop r) && eqb_template_term A B);
    [|eexists; apply hasdef_ret].
   destruct A; try (eexists; apply hasdef_ret).
   destruct u as [|level rest]; [|eexists; apply hasdef_ret].
   destruct (arithmetic_worker_reify_with declarations lhs) as [left_expression|]; [|eexists; apply hasdef_ret].
   destruct (arithmetic_worker_reify_with declarations rhs) as [right_expression|]; [|eexists; apply hasdef_ret].
   destruct (arithmetic_worker_is_call left_expression || arithmetic_worker_is_call right_expression);
    [|eexists; apply hasdef_ret].
   destruct (arithmetic_context_validate_correct wfΣ hInj hHeads hNorm hComparison declarations translated valid_sort valid_instance sorts instances context) as [[[]|] [run_context sound_context]].
   - destruct (arithmetic_worker_evaluate_total wfΣ hInj hHeads hNorm hComparison declarations translated
      valid_sort valid_instance sorts instances left_expression) as [[[i a]|] run_left].
     2: { exists None. eapply direct_bind_some; [exact run_context|]. now apply direct_bind_none. }
     destruct (arithmetic_worker_evaluate_total wfΣ hInj hHeads hNorm hComparison declarations translated
      valid_sort valid_instance sorts instances right_expression) as [[[j b]|] run_right].
     + exists (if eqb i ind && eqb j ind then Some (Some (NatLit.eqb a b)) else None).
       eapply direct_bind_some; [exact run_context|].
       eapply direct_bind_some; [exact run_left|]. eapply direct_bind_some; [exact run_right|].
       cbv beta iota zeta. destruct (eqb i ind && eqb j ind); apply hasdef_ret.
     + exists None. eapply direct_bind_some; [exact run_context|].
       eapply direct_bind_some; [exact run_left|]. now apply direct_bind_none.
   - exists None. now apply direct_bind_none.
 }
 destruct runs as [result [defined result_value]]. exact defined.
Qed.

Lemma arithmetic_numeric_worker_proposal_sound :
 proposal_sound (TemplateSplit.step declarations (template_universes Σ))
  (arithmetic_numeric_worker_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intros q result observed;unfold arithmetic_numeric_worker_proposal in observed.
 destruct (arithmetic_validation_bind_inv _ _ _ observed) as [[answer|] [first rest]].
 - apply arithmetic_validation_return_inv in rest;injection rest as <-.
   exact (arithmetic_combined_proposal_sound wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances q answer first).
 - exact (arithmetic_worker_compare_proposal_sound q result rest).
Qed.
Lemma arithmetic_numeric_worker_proposal_total :
 proposal_total (arithmetic_numeric_worker_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intros q.
 pose proof (arithmetic_combined_proposal_total wfΣ hInj hHeads hNorm hComparison declarations translated
   valid_sort valid_instance sorts instances q) as first.
 assert (run_first : arithmetic_combined_proposal declarations (template_universes Σ)
   valid_sort valid_instance q ↦ value _ first)
   by (split;[exact first|intros other;apply unique_value]).
 assert (runs : exists result,arithmetic_numeric_worker_proposal declarations (template_universes Σ)
   valid_sort valid_instance q ↦ result).
 { unfold arithmetic_numeric_worker_proposal;destruct (value _ first) as [answer|].
   - exists (Some answer);eapply hasdef_bind;[exact run_first|apply hasdef_ret].
   - pose proof (arithmetic_worker_compare_proposal_total q) as second.
     exists (value _ second);eapply hasdef_bind;[exact run_first|].
     split;[exact second|intros other;apply unique_value]. }
 destruct runs as [result [defined get]];exact defined.
Qed.
Lemma arithmetic_remaining_proposal_sound :
 proposal_sound (TemplateSplit.step declarations (template_universes Σ))
  (arithmetic_remaining_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intros q result observed. unfold arithmetic_remaining_proposal in observed.
 apply arithmetic_validation_bind_inv in observed as [[answer|] [first rest]].
 - apply arithmetic_validation_return_inv in rest. injection rest as <-.
   exact (arithmetic_boolean_head_proposal_sound wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances q answer first).
 - exact (arithmetic_numeric_worker_proposal_sound q result rest).
Qed.
Lemma arithmetic_remaining_proposal_total :
 proposal_total (arithmetic_remaining_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intro q.
 pose proof (arithmetic_boolean_head_proposal_total wfΣ hInj hHeads hNorm hComparison declarations translated
   valid_sort valid_instance sorts instances q) as ready.
 assert (first : arithmetic_boolean_head_proposal declarations (template_universes Σ) valid_sort valid_instance q ↦ value _ ready)
   by (split;[exact ready|intros other;apply unique_value]).
 assert (runs : exists result, arithmetic_remaining_proposal declarations (template_universes Σ) valid_sort valid_instance q ↦ result).
 { unfold arithmetic_remaining_proposal. destruct (value _ ready) as [answer|].
   - exists (Some answer). eapply hasdef_bind;[exact first|apply hasdef_ret].
   - pose proof (arithmetic_numeric_worker_proposal_total q) as second.
     exists (value _ second). eapply hasdef_bind;[exact first|].
     split;[exact second|intros other;apply unique_value]. }
 destruct runs as [result [defined observed]]. exact defined.
Qed.
Lemma arithmetic_global_proposal_sound :
 proposal_sound (TemplateSplit.step declarations (template_universes Σ))
  (arithmetic_global_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intros q result observed. unfold arithmetic_global_proposal in observed.
 apply arithmetic_validation_bind_inv in observed as [[answer|] [first rest]].
 - apply arithmetic_validation_return_inv in rest. injection rest as <-.
   exact (arithmetic_character_boolean_head_proposal_sound wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances q answer first).
 - exact (arithmetic_remaining_proposal_sound q result rest).
Qed.
Lemma arithmetic_global_proposal_total :
 proposal_total (arithmetic_global_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intro q.
 pose proof (arithmetic_character_boolean_head_proposal_total wfΣ hInj hHeads hNorm hComparison declarations translated
   valid_sort valid_instance sorts instances q) as ready.
 assert (first : arithmetic_character_boolean_head_proposal declarations (template_universes Σ) valid_sort valid_instance q ↦ value _ ready)
   by (split;[exact ready|intros other;apply unique_value]).
 assert (runs : exists result, arithmetic_global_proposal declarations (template_universes Σ) valid_sort valid_instance q ↦ result).
 { unfold arithmetic_global_proposal. destruct (value _ ready) as [answer|].
   - exists (Some answer). eapply hasdef_bind;[exact first|apply hasdef_ret].
   - pose proof (arithmetic_remaining_proposal_total q) as second.
     exists (value _ second). eapply hasdef_bind;[exact first|].
     split;[exact second|intros other;apply unique_value]. }
 destruct runs as [result [defined observed]]. exact defined.
Qed.

Lemma arithmetic_nonzero_proposal_sound :
 proposal_sound (TemplateSplit.step declarations (template_universes Σ))
  (arithmetic_nonzero_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intros q result observed. unfold arithmetic_nonzero_proposal in observed.
 destruct (arithmetic_local_boolean_request q);
 [|exact (arithmetic_global_proposal_sound q result observed)].
 apply arithmetic_validation_bind_inv in observed as [[answer|] [first rest]].
 - apply arithmetic_validation_return_inv in rest. injection rest as <-.
   exact (arithmetic_global_proposal_sound q answer first).
 - exact (arithmetic_local_boolean_head_proposal_sound wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances q result rest).
Qed.
Lemma arithmetic_nonzero_proposal_total :
 proposal_total (arithmetic_nonzero_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intro q. unfold arithmetic_nonzero_proposal.
 destruct (arithmetic_local_boolean_request q) eqn:eligible;
 [|apply arithmetic_global_proposal_total].
 pose proof (arithmetic_global_proposal_total q) as ready.
 assert (first : arithmetic_global_proposal declarations (template_universes Σ) valid_sort valid_instance q ↦ value _ ready)
   by (split;[exact ready|intros other;apply unique_value]).
 assert (runs : exists result, arithmetic_nonzero_proposal declarations (template_universes Σ) valid_sort valid_instance q ↦ result).
 { unfold arithmetic_nonzero_proposal. rewrite eligible. destruct (value _ ready) as [answer|].
   - exists (Some answer). eapply hasdef_bind;[exact first|apply hasdef_ret].
   - pose proof (arithmetic_local_boolean_head_proposal_total wfΣ hInj hHeads hNorm hComparison declarations translated
       valid_sort valid_instance sorts instances q) as second.
     exists (value _ second). eapply hasdef_bind;[exact first|]. split;[exact second|intros other;apply unique_value]. }
 destruct runs as [result [defined observed]].
 unfold arithmetic_nonzero_proposal in defined. rewrite eligible in defined. exact defined.
Qed.

Lemma arithmetic_all_proposal_sound :
 proposal_sound (TemplateSplit.step declarations (template_universes Σ))
  (arithmetic_all_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intros q result observed. unfold arithmetic_all_proposal in observed.
 destruct arithmetic_zero_head_selected; [|exact (arithmetic_nonzero_proposal_sound q result observed)].
 apply arithmetic_validation_bind_inv in observed as [[answer|] [first rest]].
 - apply arithmetic_validation_return_inv in rest. injection rest as <-.
   exact (arithmetic_zero_head_proposal_sound wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances q answer first).
 - exact (arithmetic_nonzero_proposal_sound q result rest).
Qed.
Lemma arithmetic_all_proposal_total :
 proposal_total (arithmetic_all_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intro q; unfold arithmetic_all_proposal.
 destruct arithmetic_zero_head_selected; [|apply arithmetic_nonzero_proposal_total].
 pose proof (arithmetic_zero_head_proposal_total wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances q) as ready.
 assert (first : arithmetic_zero_head_proposal declarations (template_universes Σ) valid_sort valid_instance q ↦ value _ ready)
  by (split;[exact ready|intros other;apply unique_value]).
 assert (runs : exists result,
  p_bind (arithmetic_zero_head_proposal declarations (template_universes Σ) valid_sort valid_instance q)
   (fun result => match result with Some answer => p_ret (Some answer)
    | None => arithmetic_nonzero_proposal declarations (template_universes Σ) valid_sort valid_instance q end) ↦ result).
 { destruct (value _ ready) as [answer|].
   - exists (Some answer). eapply hasdef_bind;[exact first|apply hasdef_ret].
   - pose proof (arithmetic_nonzero_proposal_total q) as second.
     exists (value _ second). eapply hasdef_bind;[exact first|].
     split;[exact second|intros other;apply unique_value]. }
 destruct runs as [result [defined observed]]. exact defined.
Qed.
Definition arithmetic_worker_frozen_backend : template_split_backend declarations (template_universes Σ) :=
 template_reselect_backend declarations (template_universes Σ)
 (template_shortcut_backend declarations (template_universes Σ)
  (template_completed_backend declarations (template_universes Σ))
  (arithmetic_all_proposal declarations (template_universes Σ) valid_sort valid_instance)
   (arithmetic_all_selected declarations) (arithmetic_all_terms_selected declarations)
   arithmetic_all_proposal_sound arithmetic_all_proposal_total)
 (arithmetic_execution_selected (arithmetic_all_selected declarations)).

Lemma arithmetic_checked_proposal_sound :
 proposal_sound (TemplateSplit.step declarations (template_universes Σ))
  (arithmetic_checked_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intros q result observed. unfold arithmetic_checked_proposal in observed.
 destruct arithmetic_certificate_request;[|now eapply arithmetic_all_proposal_sound].
 apply arithmetic_validation_bind_inv in observed as [[answer|] [run rest]].
 - apply arithmetic_validation_return_inv in rest;injection rest as <-.
   now eapply arithmetic_all_proposal_sound.
 - eapply (arithmetic_closed_certificate_sound wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances arithmetic_worker_frozen_backend eq_refl).
   exact rest.
Qed.
Lemma arithmetic_checked_proposal_total :
 proposal_total (arithmetic_checked_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intro q;unfold arithmetic_checked_proposal.
 destruct arithmetic_certificate_request;[|now apply arithmetic_all_proposal_total].
 pose proof (arithmetic_all_proposal_total q) as ready.
 assert (first : arithmetic_all_proposal declarations (template_universes Σ) valid_sort valid_instance q ↦ value _ ready)
  by (split;[exact ready|intros other;apply unique_value]).
 assert (runs : exists result,
   p_bind (arithmetic_all_proposal declarations (template_universes Σ) valid_sort valid_instance q)
    (fun result => match result with Some _ => p_ret result | None =>
      arithmetic_closed_certificate declarations (template_universes Σ) valid_sort valid_instance
       (arithmetic_worker_frozen_driver declarations (template_universes Σ) valid_sort valid_instance) q end) ↦ result).
 { destruct (value _ ready) as [answer|].
   - exists (Some answer);eapply hasdef_bind;[exact first|apply hasdef_ret].
   - pose proof (arithmetic_closed_certificate_total wfΣ hInj hHeads hNorm hComparison declarations translated
       valid_sort valid_instance sorts instances arithmetic_worker_frozen_backend eq_refl q) as second.
     exists (value _ second);eapply hasdef_bind;[exact first|].
     split;[exact second|intros other;apply unique_value]. }
 destruct runs as [result [defined observed]];exact defined.
Qed.
Definition arithmetic_worker_certified_backend :
 template_split_backend declarations (template_universes Σ) :=
 template_reselect_backend declarations (template_universes Σ)
 (@template_shortcut_backend declarations (template_universes Σ)
  (template_completed_backend declarations (template_universes Σ))
  (arithmetic_checked_proposal declarations (template_universes Σ) valid_sort valid_instance)
  (arithmetic_checked_selected declarations) (arithmetic_all_terms_selected declarations)
  arithmetic_checked_proposal_sound arithmetic_checked_proposal_total)
 (arithmetic_execution_selected (arithmetic_checked_selected declarations)).
End Refinement.
