From MetaRocq.SafeChecker Require Import TemplateNatClosedCertificate.
From MetaRocq.SafeChecker Require Import TemplateNatCharacterBooleanHeadProposal.
From MetaRocq.SafeChecker Require Import TemplateNatBooleanHeadProposal TemplateNatLocalBooleanHeadProposal.
(* Distributed under the terms of the MIT license. *)
(** Source contracts for equation-validated arithmetic entry proposals.
    Actual declaration checks provide typed witnesses in a validated context.
    The proposal agrees with the original reference worker, whose body never
    consults this entry proposal; a decline retains ordinary lazy comparison. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
 PCUICPrimitiveFree PCUICAnnotatedCumulTyping PCUICClosedTyp PCUICNatLiteralShape
 PCUICNatLiteralSyntax PCUICNatLiteralTyping PCUICNatLiteralInversion
 PCUICNatLiteralInjectivity PCUICNatBoolean PCUICNatBooleanInjectivity.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateSyntaxEquality TemplateNatBooleanType.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts TemplateConversionBackend
 TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectDeclarationCheck
 TemplateDirectConversionModel TemplateConversionCumul TemplateConversionEnvironmentModel
 TemplateConversionSplitInferred TemplateConversionSplitTotality TemplateConversionPartialProofs
 TemplateConversionFoundations TemplateConversionSplitTypes TemplateConversionOrigins
 TemplateConversionSplitNeutrals PCUICSafeConversionView TemplateNatArithmeticValidation
 TemplateNatArithmeticEvaluator TemplateNatBooleanEvaluator TemplateNatWorkerEvaluator TemplateNatArithmeticBackend
 TemplateNatArithmeticBackendProofs TemplateNatBooleanBackend TemplateNatBooleanBackendProofs TemplateNatWorkerBackend TemplateNatWorkerBackendProofs TemplateNatZeroHead TemplateDirectCheckCompleteness TemplateDirectDeclarationCheckCompleteness TemplateCertifiedConversionProbe.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph UntypedSource UntypedGlobalCompleteness UntypedRecursiveCompleteness.
From Partial Require Import Partial Util PFix.
Import TemplateConversionTwoContextsInferredTotal TemplateConversionTwoContextsLocalModel.
Local Open Scope type_scope.

Definition arithmetic_without_conversion_probe declarations universes
 (backend : template_split_backend declarations universes) : template_split_backend declarations universes.
Proof.
 refine {| template_backend_driver :=
   {| template_backend_completed := @template_backend_completed _ _ backend;
      template_backend_prefer_split := @template_backend_prefer_split _ _ backend;
      template_backend_execute_selected := @template_backend_execute_selected _ _ backend;
      template_backend_conversion_probe := fun _ _ _ => p_ret None;
      template_split_body := @template_split_body _ _ backend;
      template_split_execute := @template_split_execute _ _ backend |} |}.
 - exact (@template_split_body_step _ _ backend).
 - exact (@template_split_execute_graph _ _ backend).
 - exact (@template_split_graph_execute _ _ backend).
Defined.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 declarations (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 valid_sort valid_instance
 (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u)
.

Local Instance certified_backend : template_split_backend declarations (template_universes Σ) :=
 arithmetic_worker_certified_backend wfΣ hInj hHeads hNorm hComparison
   declarations translated valid_sort valid_instance sorts instances.
Local Instance certified_source_reader : template_split_source_reader Σ declarations
 (template_universes Σ) certified_backend.
Proof.
 constructor. intros Γ ind inst md id declared.
 exact (@template_view_inductive_reader cf Σ declarations (template_universes Σ)
   (template_completed_backend declarations (template_universes Σ))
   (template_completed_source_reader wfΣ declarations translated (template_universes Σ))
   Γ ind inst md id declared).
Defined.
Let environment := template_completed_environment_view wfΣ declarations translated.
Let head_rule := TemplateConversionPartialProofs.TemplateConversionPartialHeadProgress.template_partial_head_body
 wfΣ hInj hHeads hNorm hComparison translated
 (model := template_split_local_model declarations (template_universes Σ) (backend := certified_backend))
 (TemplateConversionFoundations.TemplateConversionEnvironment.template_universes_quot_complete Σ declarations translated).
Let leaves := template_split_completed_leaves wfΣ translated.

Lemma arithmetic_backend_values Γ t u A s
 (left : ∥ Σ ⨾ Γ ⊢ t : A ∥) (right : ∥ Σ ⨾ Γ ⊢ u : A ∥)
 (sorted : ∥ Σ ⨾ Γ ⊢ A : tSort s ∥) :
 exists answer, @template_backend_run declarations (template_universes Σ) certified_backend
  (split_compare (trans_local Γ) (trans A) s (trans_local Γ) (trans A) s (trans t) (trans u)) ↦ Some answer /\
 (answer = true <-> ∥ Σ ⨾ Γ ⊢ t ≡ u : A ∥).
Proof.
 pose (problem := {| problem_context := Γ; problem_left := t; problem_right := u;
    problem_type := A; problem_sort := s; problem_kind := CompareValue;
    problem_left_typed := left; problem_right_typed := right; problem_type_sorted := sorted |}).
 destruct (template_split_value_total wfΣ hInj hHeads hNorm hComparison translated
   (origin_own_request problem) eq_refl) as [answer [computed agreement]].
 exists answer. split; [|exact agreement].
 exact (@template_split_graph_execute _ _ certified_backend _ _ computed).
Qed.

(** Disable only ordinary conversion probing while retaining the same refined
    local executor. The retained reference worker does not inspect that probe. *)
Let arithmetic_reference_backend := arithmetic_without_conversion_probe declarations
 (template_universes Σ) certified_backend.
Local Instance arithmetic_reference_reader : template_split_source_reader Σ declarations
 (template_universes Σ) arithmetic_reference_backend.
Proof.
 constructor. intros Γ ind inst md id declared.
 exact (@template_view_inductive_reader cf Σ declarations (template_universes Σ)
   (template_completed_backend declarations (template_universes Σ))
   (template_completed_source_reader wfΣ declarations translated (template_universes Σ))
   Γ ind inst md id declared).
Defined.
Definition arithmetic_reference_source : untyped_source_contract Σ declarations arithmetic_reference_backend.
Proof.
 constructor.
 - exact environment.
 - exact arithmetic_reference_reader.
 - exact (template_constants_of_translation wfΣ translated).
 - exact (template_split_head_task_total wfΣ hInj hHeads hNorm hComparison translated).
 - exact (template_split_type_head_total wfΣ hInj hHeads hNorm hComparison translated).
 - exact (template_split_value_head_total wfΣ hInj hHeads hNorm hComparison translated).
 - exact (template_split_reader_total wfΣ hInj hHeads hNorm hComparison translated).
 - intros Γ A s typed.
   exact (template_split_sort_total wfΣ hInj hHeads hNorm hComparison translated typed).
 - intros Γ t u A s left right sorted.
   exact (infer_template_conversion_backend_total wfΣ hInj hHeads hNorm hComparison
     environment head_rule leaves arithmetic_backend_values (sq left) (sq right) (sq sorted)).
 - intros Γ X Y a b left right.
   exact (infer_template_conversion_backend_types wfΣ hInj hHeads hNorm hComparison
     environment head_rule leaves arithmetic_backend_values left right).
 - intros Γ t u answer impossible.
   apply arithmetic_validation_return_inv in impossible. discriminate.
 - intros. exists None. apply hasdef_ret.
 - intros. exists None. apply hasdef_ret.
Defined.
Let retained := @untyped_reference_conversion declarations (template_universes Σ)
 certified_backend.

Lemma arithmetic_reference_reflexive Γ t : retained Γ t t ↦ Some true.
Proof.
 unfold retained, untyped_reference_conversion, untyped_run.
 apply (proj1 (@computational_pfix_graph_iff untyped_request untyped_response
   (Untyped.step declarations (template_universes Σ)) (untyped_conv Γ t t) (Some true))).
 apply (@orec_returns_graph untyped_request untyped_response _ (untyped_conv Γ t t)).
 change (orec_returns (Untyped.step declarations (template_universes Σ))
  (Untyped.conv_step declarations (template_universes Σ) Γ t t) (Some true)).
 unfold Untyped.conv_step. rewrite template_partial_shortcut_reflexive. constructor.
Qed.

Lemma arithmetic_reference_of_split Γ t u A s answer :
 Σ ⨾ Γ ⊢ t : A -> Σ ⨾ Γ ⊢ u : A -> Σ ⨾ Γ ⊢ A : tSort s ->
 graph (TemplateSplit.step declarations (template_universes Σ))
  (split_compare (trans_local Γ) (trans A) s (trans_local Γ) (trans A) s (trans t) (trans u))
  (Some answer) -> retained (trans_local Γ) (trans t) (trans u) ↦ Some answer.
Proof.
 intros left right sorted observed.
 destruct (untyped_reference_complete
   (backend := arithmetic_reference_backend)
   wfΣ hInj hHeads hNorm hComparison arithmetic_reference_source
   Γ t u A s left right sorted) as [actual [computed correct]].
 pose (problem := {| problem_context := Γ; problem_left := t; problem_right := u;
   problem_type := A; problem_sort := s; problem_kind := CompareValue;
   problem_left_typed := sq left; problem_right_typed := sq right;
   problem_type_sorted := sq sorted |}).
 destruct (template_split_value_total wfΣ hInj hHeads hNorm hComparison translated
   (origin_own_request problem) eq_refl) as [expected [executed agrees]].
 assert (same : Some expected = Some answer).
 { exact (@graph_functional template_split_request template_split_response
     (TemplateSplit.step declarations (template_universes Σ))
     (split_compare (trans_local Γ) (trans A) s (trans_local Γ) (trans A) s
       (trans t) (trans u)) _ _ executed observed). }
 injection same as <-.
 assert (actual = expected) by (apply Bool.eq_true_iff_eq; now rewrite correct, agrees).
 subst actual. exact computed.
Qed.

Lemma arithmetic_worker_reference Γ context ind lhs rhs a b :
 wf_local Σ Γ -> trans_local Γ = context ->
 arithmetic_worker_value_correct (Σ := Σ) lhs ind a ->
 arithmetic_worker_value_correct (Σ := Σ) rhs ind b ->
 retained context (arithmetic_worker_expression_raw lhs) (arithmetic_worker_expression_raw rhs)
  ↦ Some (NatLit.eqb a b).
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
 rewrite <- erased_context, <- erased_left, <- erased_right.
 eapply arithmetic_reference_of_split; [exact typed_left|exact typed_right|exact sorted|].
 rewrite erased_context, erased_left, erased_right.
 eapply arithmetic_worker_evaluated_comparison; eassumption.
Qed.

Lemma arithmetic_numeric_reference Γ context ind lhs rhs a b :
 wf_local Σ Γ -> trans_local Γ = context ->
 arithmetic_value_correct (Σ := Σ) lhs ind a ->
 arithmetic_value_correct (Σ := Σ) rhs ind b ->
 retained context (arithmetic_expression_raw lhs) (arithmetic_expression_raw rhs)
  ↦ Some (NatLit.eqb a b).
Proof.
 intros local erased_context left_value right_value.
 destruct (arithmetic_value_in_context wfΣ _ _ _ _ left_value local)
   as [[left [[typed_left erased_left] converted_left]]].
 destruct (arithmetic_value_in_context wfΣ _ _ _ _ right_value local)
   as [[right [[typed_right erased_right] converted_right]]].
 pose proof (conv_typing wfΣ _ _ _ _ converted_left).2 as typed_native.
 destruct (literal_typed_metadata Σ Γ (tNat ind a) (tInd ind [] []) typed_native)
   as [md [[view found] member]].
 destruct ind as [key index]; cbn in member; subst index.
 pose proof (literal_rule_type_typing Γ key md view local found) as sorted.
 rewrite <- erased_context, <- erased_left, <- erased_right.
 eapply arithmetic_reference_of_split; [exact typed_left|exact typed_right|exact sorted|].
 rewrite erased_context, erased_left, erased_right.
 eapply arithmetic_evaluated_comparison; eassumption.
Qed.

Lemma arithmetic_boolean_reference {boolean bmd}
 (bview : literal_block_view LiteralBool boolean bmd)
 (bfound : lookup_env Σ.1 boolean = Some (InductiveDecl bmd)) Γ context lhs rhs a b :
 wf_local Σ Γ -> trans_local Γ = context ->
 arithmetic_boolean_value_correct (Σ := Σ) (boolean := boolean) lhs a ->
 arithmetic_boolean_value_correct (Σ := Σ) (boolean := boolean) rhs b ->
 retained context (arithmetic_boolean_expression_raw lhs) (arithmetic_boolean_expression_raw rhs)
  ↦ Some (Bool.eqb a b).
Proof.
 intros local erased_context left_value right_value.
 destruct (@arithmetic_boolean_value_in_context cf gc pc gcc Σ wfΣ boolean lhs a left_value Γ local)
   as [[left [[typed_left erased_left] converted_left]]].
 destruct (@arithmetic_boolean_value_in_context cf gc pc gcc Σ wfΣ boolean rhs b right_value Γ local)
   as [[right [[typed_right erased_right] converted_right]]].
 pose proof (arithmetic_boolean_type_typing bview bfound Γ local) as sorted.
 rewrite <- erased_context, <- erased_left, <- erased_right.
 eapply arithmetic_reference_of_split; [exact typed_left|exact typed_right|exact sorted|].
 rewrite erased_context, erased_left, erased_right.
 eapply arithmetic_boolean_evaluated_comparison; eassumption.
Qed.

Definition arithmetic_reference_response q (result : template_split_response q) :=
 match q as q' return template_split_response q' -> Prop with
 | split_compare Γ _ _ _ _ _ t u => fun result => retained Γ t u ↦ result
 | split_local q => fun result => graph (TemplateSplit.step declarations (template_universes Σ)) (split_local q) result
 | _ => fun _ => False
 end result.

Lemma arithmetic_numeric_proposal_reference q result :
 arithmetic_compare_proposal declarations (template_universes Σ) valid_sort valid_instance q ↦ Some result ->
 arithmetic_reference_response q result.
Proof.
 intros observed. destruct q as [request|context A s context' B r lhs rhs|context context' lhs rhs];
  cbn [arithmetic_compare_proposal] in observed;
  try (apply arithmetic_validation_return_inv in observed; discriminate observed).
 destruct (eqb_template_term lhs rhs) eqn:identical.
 - apply arithmetic_validation_return_inv in observed. injection observed as <-.
   destruct (eqb_template_term_spec lhs rhs) as [same|different]; [subst rhs|discriminate identical].
   apply arithmetic_reference_reflexive.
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
   destruct (arithmetic_reify lhs) as [left_expression|] eqn:parsed_left;
    [|apply arithmetic_validation_return_inv in observed; discriminate observed].
   destruct (arithmetic_reify rhs) as [right_expression|] eqn:parsed_right;
    [|apply arithmetic_validation_return_inv in observed; discriminate observed].
   destruct (arithmetic_is_call left_expression || arithmetic_is_call right_expression);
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
   destruct (arithmetic_context_validated wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances context context_checked)
     as [[Γ [local erased_context]]].
   pose proof (arithmetic_evaluate_sound wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances left_expression ind a left_checked) as left_value.
   pose proof (arithmetic_evaluate_sound wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances right_expression ind b right_checked) as right_value.
   rewrite <- (arithmetic_reify_exact lhs left_expression parsed_left),
     <- (arithmetic_reify_exact rhs right_expression parsed_right).
   eapply arithmetic_numeric_reference; eassumption.
Qed.

Lemma arithmetic_boolean_proposal_reference q result :
 arithmetic_boolean_proposal declarations (template_universes Σ) valid_sort valid_instance q ↦ Some result ->
 arithmetic_reference_response q result.
Proof.
 intros observed;destruct q as [request|context A s context' B r lhs rhs|context context' lhs rhs];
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
 eapply arithmetic_boolean_reference; eassumption.
Qed.

Lemma arithmetic_worker_proposal_reference q result :
 arithmetic_worker_compare_proposal declarations (template_universes Σ) valid_sort valid_instance q ↦ Some result ->
 arithmetic_reference_response q result.
Proof.
 intros observed. destruct q as [request|context A s context' B r lhs rhs|context context' lhs rhs];
  cbn [arithmetic_worker_compare_proposal] in observed;
  try (apply arithmetic_validation_return_inv in observed; discriminate observed).
 destruct (eqb_template_term lhs rhs) eqn:identical.
 - apply arithmetic_validation_return_inv in observed. injection observed as <-.
   destruct (eqb_template_term_spec lhs rhs) as [same|different]; [subst rhs|discriminate identical].
   apply arithmetic_reference_reflexive.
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
   eapply arithmetic_worker_reference; eassumption.
Qed.

Lemma arithmetic_combined_proposal_reference q result :
 arithmetic_combined_proposal declarations (template_universes Σ) valid_sort valid_instance q
  ↦ Some result -> arithmetic_reference_response q result.
Proof.
 unfold arithmetic_combined_proposal. intros observed.
 apply arithmetic_validation_bind_inv in observed as [[answer|] [first rest]].
 - apply arithmetic_validation_return_inv in rest. injection rest as <-.
   now apply arithmetic_numeric_proposal_reference.
 - now apply arithmetic_boolean_proposal_reference.
Qed.
Lemma arithmetic_numeric_worker_proposal_reference q result :
 arithmetic_numeric_worker_proposal declarations (template_universes Σ) valid_sort valid_instance q
  ↦ Some result -> arithmetic_reference_response q result.
Proof.
 unfold arithmetic_numeric_worker_proposal. intros observed.
 apply arithmetic_validation_bind_inv in observed as [[answer|] [first rest]].
 - apply arithmetic_validation_return_inv in rest. injection rest as <-.
   now apply arithmetic_combined_proposal_reference.
 - now apply arithmetic_worker_proposal_reference.
Qed.

Lemma arithmetic_remaining_proposal_reference q result :
 arithmetic_remaining_proposal declarations (template_universes Σ) valid_sort valid_instance q
  ↦ Some result -> arithmetic_reference_response q result.
Proof.
 unfold arithmetic_remaining_proposal. intros observed.
 apply arithmetic_validation_bind_inv in observed as [[answer|] [first rest]].
 - apply arithmetic_validation_return_inv in rest. injection rest as <-.
   pose proof (arithmetic_boolean_head_proposal_sound wfΣ hInj hHeads hNorm hComparison declarations translated
      valid_sort valid_instance sorts instances q answer first) as run.
   destruct q as [request| | ]; [exact run| | ];
   cbn [arithmetic_boolean_head_proposal] in first;
   apply arithmetic_validation_return_inv in first; discriminate.
 - now apply arithmetic_numeric_worker_proposal_reference.
Qed.
Lemma arithmetic_global_proposal_reference q result :
 arithmetic_global_proposal declarations (template_universes Σ) valid_sort valid_instance q
  ↦ Some result -> arithmetic_reference_response q result.
Proof.
 unfold arithmetic_global_proposal. intros observed.
 apply arithmetic_validation_bind_inv in observed as [[answer|] [first rest]].
 - apply arithmetic_validation_return_inv in rest. injection rest as <-.
   pose proof (arithmetic_character_boolean_head_proposal_sound wfΣ hInj hHeads hNorm hComparison declarations translated
      valid_sort valid_instance sorts instances q answer first) as run.
   destruct q as [request| | ]; [exact run| | ];
   cbn [arithmetic_character_boolean_head_proposal] in first;
   apply arithmetic_validation_return_inv in first; discriminate.
 - now apply arithmetic_remaining_proposal_reference.
Qed.
Lemma arithmetic_nonzero_proposal_reference q result :
 arithmetic_nonzero_proposal declarations (template_universes Σ) valid_sort valid_instance q
  ↦ Some result -> arithmetic_reference_response q result.
Proof.
 unfold arithmetic_nonzero_proposal. intros observed.
 destruct (arithmetic_local_boolean_request q);
 [|now apply arithmetic_global_proposal_reference].
 apply arithmetic_validation_bind_inv in observed as [[answer|] [first rest]].
 - apply arithmetic_validation_return_inv in rest. injection rest as <-.
   now apply arithmetic_global_proposal_reference.
 - pose proof (arithmetic_local_boolean_head_proposal_sound wfΣ hInj hHeads hNorm hComparison declarations translated
      valid_sort valid_instance sorts instances q result rest) as run.
   destruct q as [request| | ]; [exact run| | ];
   cbn [arithmetic_local_boolean_head_proposal] in rest;
   apply arithmetic_validation_return_inv in rest; discriminate.
Qed.
Lemma arithmetic_all_proposal_reference q result :
 arithmetic_all_proposal declarations (template_universes Σ) valid_sort valid_instance q
  ↦ Some result -> arithmetic_reference_response q result.
Proof.
 unfold arithmetic_all_proposal. intros observed.
 destruct arithmetic_zero_head_selected; [|now apply arithmetic_nonzero_proposal_reference].
 apply arithmetic_validation_bind_inv in observed as [[answer|] [first rest]].
 - apply arithmetic_validation_return_inv in rest. injection rest as <-.
   pose proof (arithmetic_zero_head_proposal_sound wfΣ hInj hHeads hNorm hComparison declarations translated
      valid_sort valid_instance sorts instances q answer first) as run.
   destruct q as [request| | ]; [exact run| | ];
   cbn [arithmetic_zero_head_proposal] in first;
   apply arithmetic_validation_return_inv in first; discriminate.
 - now apply arithmetic_nonzero_proposal_reference.
Qed.
Lemma arithmetic_checked_proposal_reference q result :
 arithmetic_checked_proposal declarations (template_universes Σ) valid_sort valid_instance q
   ↦ Some result -> arithmetic_reference_response q result.
Proof.
 unfold arithmetic_checked_proposal;intro observed.
 destruct arithmetic_certificate_request;[|now apply arithmetic_all_proposal_reference].
 apply arithmetic_validation_bind_inv in observed as [[answer|] [first rest]].
 - apply arithmetic_validation_return_inv in rest;injection rest as <-.
   now apply arithmetic_all_proposal_reference.
 - pose proof (arithmetic_closed_certificate_sound wfΣ hInj hHeads hNorm hComparison declarations translated
    valid_sort valid_instance sorts instances
    (arithmetic_worker_frozen_backend wfΣ hInj hHeads hNorm hComparison declarations translated
      valid_sort valid_instance sorts instances) eq_refl q result rest) as run.
   destruct q as [request| | ];[exact run| | ];
   cbn [arithmetic_closed_certificate] in rest;
   apply arithmetic_validation_return_inv in rest;discriminate.
Qed.

Lemma arithmetic_probe_reference Γ t u answer :
 @template_backend_conversion_probe declarations (template_universes Σ) certified_backend Γ t u
  ↦ Some answer -> retained Γ t u ↦ Some answer.
Proof.
 change ((if arithmetic_all_terms_selected declarations t u then
  template_conversion_proposal_with
   (@template_split_execute declarations (template_universes Σ)
    (template_completed_backend declarations (template_universes Σ)))
   (arithmetic_checked_proposal declarations (template_universes Σ) valid_sort valid_instance) Γ t u
  else p_ret None) ↦ Some answer -> retained Γ t u ↦ Some answer).
 destruct (arithmetic_all_terms_selected declarations t u); [|intro impossible;apply template_probe_return_inv in impossible;discriminate].
 unfold template_conversion_proposal_with. intro observed.
 apply template_probe_bind_inv in observed as [[A|] [left rest]].
 2: { apply template_probe_return_inv in rest. discriminate. }
 apply template_probe_bind_inv in rest as [[B|] [right rest]].
 2: { apply template_probe_return_inv in rest. discriminate. }
 apply template_probe_bind_inv in rest as [[[J|]|] [joined rest]].
 2,3: apply template_probe_return_inv in rest; discriminate.
 apply template_probe_bind_inv in rest as [[s|] [sorted rest]].
 2: { apply template_probe_return_inv in rest. discriminate. }
 apply template_probe_bind_inv in rest as [[[b|]|] [proposed rest]].
 2,3: apply template_probe_return_inv in rest; discriminate.
 apply template_probe_return_inv in rest. injection rest as <-.
 exact (arithmetic_checked_proposal_reference _ _ proposed).
Qed.

Lemma arithmetic_probe_from_reference Γ t u result :
 infer_template_conversion_split declarations (template_universes Σ) Γ t u ↦ result ->
 exists proposed, @template_backend_conversion_probe declarations (template_universes Σ)
  certified_backend Γ t u ↦ proposed.
Proof.
 intro computed.
 change (exists proposed, (if arithmetic_all_terms_selected declarations t u then
  template_conversion_proposal_with
   (@template_split_execute declarations (template_universes Σ)
    (template_completed_backend declarations (template_universes Σ)))
   (arithmetic_checked_proposal declarations (template_universes Σ) valid_sort valid_instance) Γ t u
  else p_ret None) ↦ proposed).
 destruct (arithmetic_all_terms_selected declarations t u).
 - eapply template_conversion_proposal_total; [|exact computed].
   eapply arithmetic_checked_proposal_total; eassumption.
 - exists None. apply hasdef_ret.
Qed.

Definition arithmetic_untyped_source : untyped_source_contract Σ declarations certified_backend.
Proof.
 constructor.
 - exact environment.
 - exact certified_source_reader.
 - exact (template_constants_of_translation wfΣ translated).
 - exact (template_split_head_task_total wfΣ hInj hHeads hNorm hComparison translated).
 - exact (template_split_type_head_total wfΣ hInj hHeads hNorm hComparison translated).
 - exact (template_split_value_head_total wfΣ hInj hHeads hNorm hComparison translated).
 - exact (template_split_reader_total wfΣ hInj hHeads hNorm hComparison translated).
 - intros Γ A s typed.
   exact (template_split_sort_total wfΣ hInj hHeads hNorm hComparison translated typed).
 - intros Γ t u A s left right sorted.
   exact (infer_template_conversion_backend_total wfΣ hInj hHeads hNorm hComparison
     environment head_rule leaves arithmetic_backend_values (sq left) (sq right) (sq sorted)).
 - intros Γ X Y a b left right.
   exact (infer_template_conversion_backend_types wfΣ hInj hHeads hNorm hComparison
     environment head_rule leaves arithmetic_backend_values left right).
 - exact arithmetic_probe_reference.
 - intros Γ t u A s left right sorted.
   destruct (infer_template_conversion_split_total wfΣ hInj hHeads hNorm hComparison
     translated (sq left) (sq right) (sq sorted)) as [answer [computed correct]].
   exact (arithmetic_probe_from_reference _ _ _ _ computed).
 - intros Γ X Y a b left right.
   destruct (infer_template_conversion_split_types wfΣ hInj hHeads hNorm hComparison
     translated left right) as [answer [computed correct]].
   exact (arithmetic_probe_from_reference _ _ _ _ computed).
Defined.
End Correctness.
