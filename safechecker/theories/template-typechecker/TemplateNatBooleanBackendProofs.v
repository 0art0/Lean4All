(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils CertifiedShortcut.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICPrimitiveFree
 PCUICNatBoolean PCUICNatBooleanInjectivity PCUICNatLiteralShape PCUICNatLiteralSyntax
 PCUICAnnotatedCumulTyping PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateSyntaxEquality TemplateNatBooleanType.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView TemplateConversion TemplateConversionTwoContexts
 TemplateConversionSplitNeutrals TemplateConversionSplitTotality TemplateDirectCheck
 TemplateNatArithmeticValidation TemplateNatArithmeticBackend TemplateNatArithmeticBackendProofs
 TemplateNatBooleanEvaluator TemplateNatBooleanBackend TemplateCertifiedStrategy.
From Partial Require Import Partial Util PFix.
Local Open Scope type_scope.
Section Refinement.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 {retro : RetroknowledgeWellformed Σ} (hInj : DeepTypeCtorInjStatement Σ)
 (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 declarations (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 valid_sort valid_instance (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u).

Lemma arithmetic_boolean_evaluated_comparison {boolean bmd}
 (bview : literal_block_view LiteralBool boolean bmd)
 (bfound : lookup_env Σ.1 boolean = Some (InductiveDecl bmd)) Γ context lhs rhs a b :
 wf_local Σ Γ -> trans_local Γ = context ->
 arithmetic_boolean_value_correct (Σ := Σ) (boolean := boolean) lhs a ->
 arithmetic_boolean_value_correct (Σ := Σ) (boolean := boolean) rhs b ->
 graph (TemplateSplit.step declarations (template_universes Σ))
  (split_compare context (Ast.tInd (mkInd boolean 0) []) Sort.type1
   context (Ast.tInd (mkInd boolean 0) []) Sort.type1
   (arithmetic_boolean_expression_raw lhs) (arithmetic_boolean_expression_raw rhs)) (Some (Bool.eqb a b)).
Proof.
 intros local erased_context left_value right_value.
 destruct (@arithmetic_boolean_value_in_context cf gc pc gcc Σ wfΣ boolean lhs a left_value Γ local)
  as [[l [[typed_left erased_left] converted_left]]].
 destruct (@arithmetic_boolean_value_in_context cf gc pc gcc Σ wfΣ boolean rhs b right_value Γ local)
  as [[r [[typed_right erased_right] converted_right]]].
 pose proof (arithmetic_boolean_type_typing bview bfound Γ local) as sorted.
 pose (problem := {| PCUICSafeConversionView.problem_context := Γ;
  PCUICSafeConversionView.problem_left := l;PCUICSafeConversionView.problem_right := r;
  PCUICSafeConversionView.problem_type := literal_nat_type boolean;PCUICSafeConversionView.problem_sort := Sort.type1;
  PCUICSafeConversionView.problem_kind := CompareValue;PCUICSafeConversionView.problem_left_typed := sq typed_left;
  PCUICSafeConversionView.problem_right_typed := sq typed_right;PCUICSafeConversionView.problem_type_sorted := sq sorted |}).
 destruct (template_split_value_total wfΣ hInj hHeads hNorm hComparison translated
  (origin_own_request problem) eq_refl) as [answer [execution agreement]].
 change (answer = true <-> ∥ convSpec0 typing Σ Γ l r (literal_nat_type boolean) ∥) in agreement.
 assert (numeric : (∥ convSpec0 typing Σ Γ l r (literal_nat_type boolean) ∥) <-> a = b).
 { split.
   - intros [converted];eapply (arithmetic_boolean_injective wfΣ hNorm hInj bview bfound).
     eapply conv_Trans;[exact (typing_closed_context typed_left)| |].
     + now apply conv_Sym.
     + eapply conv_Trans;[exact (typing_closed_context typed_left)|exact converted|exact converted_right].
   - intros same;subst b;apply sq.
     eapply conv_Trans;[exact (typing_closed_context typed_left)|exact converted_left|now apply conv_Sym]. }
 assert (answer_equal : answer = Bool.eqb a b).
 { apply Bool.eq_true_iff_eq;rewrite agreement,numeric;symmetry;apply Bool.eqb_true_iff. }
 change (graph (TemplateSplit.step declarations (template_universes Σ))
  (split_compare (trans_local Γ) (trans (literal_nat_type boolean)) Sort.type1
   (trans_local Γ) (trans (literal_nat_type boolean)) Sort.type1 (trans l) (trans r)) (Some answer)) in execution.
 rewrite answer_equal,erased_context,erased_left,erased_right in execution;exact execution.
Qed.

Lemma arithmetic_boolean_proposal_sound :
 proposal_sound (TemplateSplit.step declarations (template_universes Σ))
  (arithmetic_boolean_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intros q result observed;destruct q as [request|context A s context' B r lhs rhs|context context' lhs rhs];
  cbn [arithmetic_boolean_proposal] in observed;
  try (apply arithmetic_validation_return_inv in observed;discriminate observed).
 destruct (arithmetic_context_same context context' && negb (Sort.is_sprop s) && negb (Sort.is_sprop r) &&
   eqb_template_term A B) eqn:eligible;[|apply arithmetic_validation_return_inv in observed;discriminate].
 apply andb_true_iff in eligible as [eligible same_type];apply andb_true_iff in eligible as [eligible right_sort];
 apply andb_true_iff in eligible as [same_context left_sort].
 apply arithmetic_context_same_sound in same_context;subst context'.
 apply negb_true_iff in left_sort;apply negb_true_iff in right_sort.
 destruct (eqb_template_term_spec A B) as [same|different];[subst B|discriminate same_type].
 destruct A;try (apply arithmetic_validation_return_inv in observed;discriminate).
 destruct ind as [boolean [|member]];[|apply arithmetic_validation_return_inv in observed;discriminate].
 destruct u as [|level rest];[|apply arithmetic_validation_return_inv in observed;discriminate].
 destruct (template_boolean_literal_type declarations (mkInd boolean 0)) as [ty|] eqn:checked;
  [|apply arithmetic_validation_return_inv in observed;discriminate].
 destruct (arithmetic_boolean_reify lhs) as [left_expression|] eqn:parsed_left;
  [|apply arithmetic_validation_return_inv in observed;discriminate].
 destruct (arithmetic_boolean_reify rhs) as [right_expression|] eqn:parsed_right;
  [|apply arithmetic_validation_return_inv in observed;discriminate].
 destruct (arithmetic_boolean_is_call left_expression || arithmetic_boolean_is_call right_expression);
  [|apply arithmetic_validation_return_inv in observed;discriminate].
 unfold direct_bind in observed.
 destruct (arithmetic_validation_bind_inv _ _ _ observed) as [[unit|] [context_checked middle]];
  [destruct unit|apply arithmetic_validation_return_inv in middle;discriminate].
 destruct (arithmetic_validation_bind_inv _ _ _ middle) as [[a|] [left_checked remaining]];
  [|apply arithmetic_validation_return_inv in remaining;discriminate].
 destruct (arithmetic_validation_bind_inv _ _ _ remaining) as [[b|] [right_checked returned]];
  [|apply arithmetic_validation_return_inv in returned;discriminate].
 apply arithmetic_validation_return_inv in returned;injection returned as <-.
 destruct (template_boolean_literal_type_metadata _ _ _ translated checked) as [[bmd [bfound bview]]].
 destruct (arithmetic_context_validated wfΣ hInj hHeads hNorm hComparison declarations translated
  valid_sort valid_instance sorts instances context context_checked) as [[Γ [local erased_context]]].
 pose proof (arithmetic_boolean_evaluate_sound wfΣ hInj hHeads hNorm hComparison declarations translated
  valid_sort valid_instance sorts instances bview bfound left_expression a left_checked) as left_value.
 pose proof (arithmetic_boolean_evaluate_sound wfΣ hInj hHeads hNorm hComparison declarations translated
  valid_sort valid_instance sorts instances bview bfound right_expression b right_checked) as right_value.
 rewrite <- (arithmetic_boolean_reify_exact lhs left_expression parsed_left),
   <- (arithmetic_boolean_reify_exact rhs right_expression parsed_right).
 eapply (TemplateConversionTwoContextsRelevance.template_split_compare_relevance declarations
  (template_universes Σ) (backend := template_completed_backend declarations (template_universes Σ)))
   with (s := Sort.type1) (r := Sort.type1).
 - cbn;now rewrite left_sort.
 - cbn;now rewrite right_sort.
 - exact (arithmetic_boolean_evaluated_comparison bview bfound Γ context left_expression right_expression a b
    local erased_context left_value right_value).
Qed.
Lemma arithmetic_boolean_proposal_total :
 proposal_total (arithmetic_boolean_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intros q;assert (runs : exists result,
  arithmetic_boolean_proposal declarations (template_universes Σ) valid_sort valid_instance q ↦ result).
 { destruct q as [request|context A s context' B r lhs rhs|context context' lhs rhs];
    cbn [arithmetic_boolean_proposal];try (eexists;apply hasdef_ret).
   destruct (arithmetic_context_same context context' && negb (Sort.is_sprop s) && negb (Sort.is_sprop r) &&
    eqb_template_term A B);[|eexists;apply hasdef_ret].
   destruct A;try (eexists;apply hasdef_ret).
   destruct ind as [boolean [|member]];[|eexists;apply hasdef_ret].
   destruct u as [|level rest];[|eexists;apply hasdef_ret].
   destruct (template_boolean_literal_type declarations (mkInd boolean 0)) as [ty|] eqn:checked;
    [|eexists;apply hasdef_ret].
   destruct (arithmetic_boolean_reify lhs) as [left_expression|];[|eexists;apply hasdef_ret].
   destruct (arithmetic_boolean_reify rhs) as [right_expression|];[|eexists;apply hasdef_ret].
   destruct (arithmetic_boolean_is_call left_expression || arithmetic_boolean_is_call right_expression);
    [|eexists;apply hasdef_ret].
   destruct (template_boolean_literal_type_metadata _ _ _ translated checked) as [[bmd [bfound bview]]].
   destruct (arithmetic_context_validate_correct wfΣ hInj hHeads hNorm hComparison declarations translated
    valid_sort valid_instance sorts instances context) as [[[]|] [run_context sound_context]].
   - destruct (arithmetic_boolean_evaluate_total wfΣ hInj hHeads hNorm hComparison declarations translated
      valid_sort valid_instance sorts instances bview bfound left_expression) as [[a|] run_left].
     2: { exists None;eapply direct_bind_some;[exact run_context|now apply direct_bind_none]. }
     destruct (arithmetic_boolean_evaluate_total wfΣ hInj hHeads hNorm hComparison declarations translated
      valid_sort valid_instance sorts instances bview bfound right_expression) as [[b|] run_right].
     + exists (Some (Some (Bool.eqb a b)));eapply direct_bind_some;[exact run_context|].
       eapply direct_bind_some;[exact run_left|];eapply direct_bind_some;[exact run_right|apply hasdef_ret].
     + exists None;eapply direct_bind_some;[exact run_context|].
       eapply direct_bind_some;[exact run_left|now apply direct_bind_none].
   - exists None;now apply direct_bind_none. }
 destruct runs as [result [defined get]];exact defined.
Qed.

Lemma arithmetic_combined_proposal_sound :
 proposal_sound (TemplateSplit.step declarations (template_universes Σ))
  (arithmetic_combined_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intros q result observed;unfold arithmetic_combined_proposal in observed.
 destruct (arithmetic_validation_bind_inv _ _ _ observed) as [[answer|] [first remaining]].
 - apply arithmetic_validation_return_inv in remaining;injection remaining as <-.
   exact (arithmetic_compare_proposal_sound wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances q answer first).
 - exact (arithmetic_boolean_proposal_sound q result remaining).
Qed.
Lemma arithmetic_combined_proposal_total :
 proposal_total (arithmetic_combined_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intro q.
 pose proof (arithmetic_compare_proposal_total wfΣ hInj hHeads hNorm hComparison declarations translated
  valid_sort valid_instance sorts instances q) as defined_first.
 assert (first_run : arithmetic_compare_proposal declarations (template_universes Σ) valid_sort valid_instance q ↦
  value _ defined_first) by (split;[exact defined_first|intro other;apply unique_value]).
 assert (runs : exists result,
  arithmetic_combined_proposal declarations (template_universes Σ) valid_sort valid_instance q ↦ result).
 { unfold arithmetic_combined_proposal.
   destruct (value _ defined_first) as [answer|].
   - exists (Some answer);eapply hasdef_bind;[exact first_run|apply hasdef_ret].
   - pose proof (arithmetic_boolean_proposal_total q) as defined_second.
     exists (value _ defined_second);eapply hasdef_bind;[exact first_run|].
     split;[exact defined_second|intro other;apply unique_value]. }
 destruct runs as [result [defined get]];exact defined.
Qed.
Definition arithmetic_boolean_certified_backend : template_split_backend declarations (template_universes Σ) :=
 template_shortcut_backend declarations (template_universes Σ)
  (template_completed_backend declarations (template_universes Σ))
  (arithmetic_combined_proposal declarations (template_universes Σ) valid_sort valid_instance)
  (arithmetic_combined_request_selected declarations) (arithmetic_combined_terms_selected declarations)
  arithmetic_combined_proposal_sound arithmetic_combined_proposal_total.
End Refinement.
