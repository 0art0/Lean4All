(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils PartialFixpoint CertifiedShortcut.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.Common Require NatLit.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
 PCUICPrimitiveFree PCUICNatLiteralShape PCUICNatLiteralSyntax PCUICNatLiteralTyping
 PCUICNatLiteralInversion PCUICNatLiteralInjectivity PCUICAnnotatedCumulTyping PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateSyntaxEquality
 TemplateNatBooleanType TemplateNatLiteralInference TemplateNatLiteralComparison.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations PCUICSafeConversionView TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateConversionOrigins TemplateConversionSplitNeutrals TemplateConversionSplitTotality
 TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectConversionModel TemplateNatBooleanFrameValidation TemplateNatArithmeticValidation TemplateNatArithmeticBackend
 TemplateNatCheckedNumeral TemplateNatArithmeticEvaluator TemplateCertifiedStrategy TemplateNatOracleRegistry
 TemplateNatLocalBooleanHeadProposal.
From MetaRocq.PCUIC Require Import PCUICNatBoolean PCUICNatBooleanInjectivity.
From MetaRocq.UntypedSafeChecker Require Import OracleWhnfStatement OracleWhnfAtoms OracleWhnfEvaluator OracleNatSpine OracleNatRule.
From Partial Require Import Partial Util PFix.
Local Open Scope type_scope.

From MetaRocq.SafeChecker Require Import TemplateNatOracleProposal TemplateNatBooleanHead TemplateNatZeroHead TemplateConversionHeadRanks.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComplete.

From MetaRocq.PCUIC.Conversion Require Import PCUICConstructorObserver PCUICNormalComparisonSteps PCUICNormalSound.
From Equations.Prop Require Import DepElim.
From MetaRocq.SafeChecker Require Import TemplateNatZeroNumeral.
From MetaRocq.SafeChecker Require Import TemplateConversionVerdicts.

(** A candidate is independently checked at [S value] and its exact reference
    head must be the original field under a successor.  Injectivity, not
    numeric guesswork, justifies recovering the field. *)

From MetaRocq.SafeChecker Require Import TemplateNatSuccessorNumeral TemplateNatSuccessorSum TemplateNatCheckedIslandAtom TemplateNatArithmeticBackendProofs.
Definition origin_candidates declarations ind value : list Ast.term :=
 let zero := Ast.tNat ind (NatLit.of_N 0) in
 let one := Ast.tApp (Ast.tConstruct ind 1 []) [zero] in
 let literal := Ast.tNat ind value in
 (match arithmetic_addition_dependency declarations with Some f => [Ast.tApp f [literal;zero]] | None => [] end) ++
 (match arithmetic_multiplication_dependency declarations with Some f => [Ast.tApp f [one;literal]] | None => [] end).
Definition origin_eligible ind raw other : option NatLit.natlit :=
 match raw with
 | Ast.tApp _ _ =>
   match fst (AstUtils.decompose_app raw), arithmetic_scalar_numeral other with
   | Ast.tConst _ _, _ => None
   | _, Some (family,value) =>
     if Ast.closedn 0 raw && eqb family ind && NatLit.leb (NatLit.of_N 65536) value &&
       NatLit.leb value (NatLit.of_N 340282366920938463463374607431768211455)
     then Some value else None
   | _,_ => None end
 | _ => None end.
Definition origin_reference_numeral declarations universes valid_sort valid_instance guard ind raw value candidates :=
 p_bind (checked_origin_numeral declarations universes valid_sort valid_instance guard ind raw value candidates)
  (fun result => match result with Some tt => p_ret (Some tt)
   | None => successor_sum_origin declarations universes valid_sort valid_instance guard ind raw value candidates end).
Definition origin_side (validate : Ast.Env.context -> partial (option unit)) guard declarations universes valid_sort valid_instance context ind raw other : partial (option unit) :=
 match origin_eligible ind raw other with
 | None => p_ret None
 | Some value => direct_bind (validate context) (fun _ =>
   direct_bind (island_atom_arithmetic declarations universes valid_sort valid_instance other) (fun actual =>
    let '(family,number) := actual in
    if eqb family ind && NatLit.eqb number value then
      origin_reference_numeral declarations universes valid_sort valid_instance guard ind raw value
       (origin_candidates declarations ind value)
    else p_ret None)) end.
(** Exact source recovery is a fallback for machine-word certificates.  Do not
    retry it on every predecessor while comparing ordinary large naturals.  The
    context hint only schedules the independently checked proposal below. *)
Definition origin_machine_context (context : Ast.Env.context) : bool :=
 existsb (fun declaration => match fst (AstUtils.decompose_app declaration.(TemplateBasicAst.decl_type)) with
 | Ast.tInd ind [] => String.eqb (snd ind.(inductive_mind)) "[""USize""]@0"%bs
 | _ => false end) context.
Definition origin_request_selected q : bool :=
 match q with split_compare context (Ast.tInd ind []) s _ _ r lhs rhs =>
 if Sort.is_sprop s || Sort.is_sprop r then false else
 if origin_machine_context context then
 match origin_eligible ind lhs rhs, origin_eligible ind rhs lhs with None,None => false | _,_ => true end
 else false
 | _ => false end.
Definition origin_proposal (validate : Ast.Env.context -> partial (option unit)) guard declarations universes valid_sort valid_instance q : partial (option (template_split_response q)) :=
 match q with
 | split_compare context A s context' B r lhs rhs =>
   if arithmetic_context_same context context' && negb (Sort.is_sprop s) && negb (Sort.is_sprop r) && eqb_template_term A B then
    match A with Ast.tInd ind [] =>
      p_bind (origin_side validate guard declarations universes valid_sort valid_instance context ind lhs rhs)
       (fun result => match result with Some tt => p_ret (Some (Some true))
        | None => p_bind (origin_side validate guard declarations universes valid_sort valid_instance context ind rhs lhs)
          (fun reverse => match reverse with Some tt => p_ret (Some (Some true)) | None => p_ret None end) end)
     | _ => p_ret None end
   else p_ret None
 | _ => p_ret None end.
Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  (declarations : Ast.Env.global_declarations)
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
  (valid_sort : Sort.t -> bool) (valid_instance : _ -> _ -> bool)
  (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
  (instances : forall uctx u, valid_instance uctx u = true <->
    consistent_instance_ext Σ uctx u)
  (validate : Ast.Env.context -> partial (option unit))
  (validated : forall raw, validate raw ↦ Some tt ->
    ∥ ∑ Γ, wf_local Σ Γ * (trans_local Γ = raw) ∥)
  (validate_total : forall raw, exists result, validate raw ↦ result)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
  (guard_valid : direct_recursive_guard_spec (Σ := Σ) guard).


Definition origin_values context ind lhs rhs : Prop :=
 ∥ ∑ Γ value, wf_local Σ Γ × (trans_local Γ = context) ×
   arithmetic_value_correct (Σ := Σ) (arithmetic_size_literal lhs) ind value ×
   arithmetic_value_correct (Σ := Σ) (arithmetic_size_literal rhs) ind value ∥.
Lemma origin_reference_numeral_correct key raw value candidates :
 exists result, origin_reference_numeral declarations (template_universes Σ) valid_sort valid_instance guard
  (mkInd key 0) raw value candidates ↦ result /\
 (result = Some tt -> arithmetic_value_correct (Σ:=Σ) (arithmetic_size_literal raw) (mkInd key 0) value).
Proof.
 unfold origin_reference_numeral.
 destruct (checked_origin_numeral_correct wfΣ hInj hHeads hNorm hComparison declarations translated
  valid_sort valid_instance sorts instances guard guard_valid key raw value candidates) as [[[]|] [computed correct]].
 - exists (Some tt). split;[eapply hasdef_bind;[exact computed|apply hasdef_ret]|exact correct].
 - destruct (successor_sum_origin_correct wfΣ hInj hHeads hNorm hComparison declarations translated
    valid_sort valid_instance sorts instances guard guard_valid key raw value candidates) as [result [run sound]].
   exists result. split;[eapply hasdef_bind;[exact computed|exact run]|exact sound].
Qed.
Lemma origin_side_correct context ind raw other :
 exists result, origin_side validate guard declarations (template_universes Σ) valid_sort valid_instance context ind raw other ↦ result /\
 (result = Some tt -> origin_values context ind raw other).
Proof.
 unfold origin_side. destruct (origin_eligible ind raw other) as [value|] eqn:eligible.
 2: { exists None. split; [apply hasdef_ret|discriminate]. }
 destruct (validate_total context) as [[[]|] checked].
 2: { exists None. split; [now apply direct_bind_none|discriminate]. }
 destruct (island_atom_arithmetic_correct wfΣ hInj hHeads hNorm hComparison declarations translated
  valid_sort valid_instance sorts instances other) as [[[family number]|] [computed correct]].
 2: { exists None. split; [eapply direct_bind_some; [exact checked|now apply direct_bind_none]|discriminate]. }
 cbn [island_atom_ok] in correct.
 destruct (eqb family ind && NatLit.eqb number value) eqn:same.
 2: { exists None. split; [eapply direct_bind_some; [exact checked|];eapply direct_bind_some; [exact computed|]; cbn beta iota zeta;rewrite same;apply hasdef_ret|discriminate]. }
 apply andb_true_iff in same as [families numbers]. apply eqb_eq in families. apply NatLit.eqb_eq in numbers. subst family number.
 pose proof correct as metadata. destruct metadata as [[source [[typed erased] converted]]].
 pose proof (typed_literal := (conv_typing wfΣ _ _ _ _ converted).2).
 destruct (literal_typed_metadata Σ [] (tNat ind value) (tInd ind [] []) typed_literal)
   as [md [[view found] member]].
 destruct ind as [key index]; cbn in member; subst index.
 destruct (origin_reference_numeral_correct key raw value (origin_candidates declarations (mkInd key 0) value)) as [result [run sound]].
 exists result. split.
 - eapply direct_bind_some; [exact checked|]. eapply direct_bind_some; [exact computed|].
   cbn beta iota zeta. rewrite eqb_refl. assert (eq : NatLit.eqb value value = true) by (apply NatLit.eqb_eq;reflexivity). now rewrite eq.
 - intro accepted. destruct (validated context checked) as [[Γ [local erased_context]]].
   apply sq. exists Γ,value. exact (local,(erased_context,(sound accepted,correct))).
Qed.
Lemma origin_side_sound context ind raw other :
 origin_side validate guard declarations (template_universes Σ) valid_sort valid_instance context ind raw other ↦ Some tt ->
 origin_values context ind raw other.
Proof. intro observed. destruct (origin_side_correct context ind raw other) as [result [run sound]].
 assert (result=Some tt) by (eapply direct_hasdef_unique; eassumption). now apply sound. Qed.
Lemma origin_values_symmetric context ind lhs rhs : origin_values context ind rhs lhs -> origin_values context ind lhs rhs.
Proof. intros [[Γ [value [local [erased [left right]]]]]]. apply sq. exists Γ,value. exact (local,(erased,(right,left))). Qed.
Lemma origin_values_graph context ind lhs rhs : origin_values context ind lhs rhs ->
 graph (TemplateSplit.step declarations (template_universes Σ))
  (split_compare context (Ast.tInd ind []) Sort.type1 context (Ast.tInd ind []) Sort.type1 lhs rhs) (Some true).
Proof.
 intros [[Γ [value [local [erased [left right]]]]]].
 pose proof (arithmetic_evaluated_comparison wfΣ hInj hHeads hNorm hComparison declarations translated
  Γ context ind (arithmetic_size_literal lhs) (arithmetic_size_literal rhs) value value local erased left right) as run.
 assert (same : NatLit.eqb value value=true) by (apply NatLit.eqb_eq;reflexivity).
 rewrite same in run. exact run.
Qed.
Definition origin_answer_evidence context (family : Ast.term) lhs rhs (result : option bool) : Prop :=
 exists Γ T left right answer,
  ∥ wf_local Σ Γ × (Σ ⨾ Γ ⊢ left : T) × (Σ ⨾ Γ ⊢ right : T) × (Σ ⨾ Γ ⊢ T : tSort Sort.type1) ∥ /\
  graph (TemplateSplit.step declarations (template_universes Σ))
   (split_compare (trans_local Γ) (trans T) Sort.type1 (trans_local Γ) (trans T) Sort.type1
      (trans left) (trans right)) (Some answer) /\
  (context = trans_local Γ) /\ (family = trans T) /\
  (lhs = trans left) /\ (rhs = trans right) /\ result = Some answer.
Lemma origin_values_evidence context ind lhs rhs : origin_values context ind lhs rhs ->
 origin_answer_evidence context (Ast.tInd ind []) lhs rhs (Some true).
Proof.
 intro values. pose proof (origin_values_graph context ind lhs rhs values) as execution.
 destruct values as [[Γ [value [local [erased_context [lv rv]]]]]]. subst context.
 destruct (arithmetic_value_in_context wfΣ _ _ _ Γ lv local) as [[left [[typed_left erased_left] converted_left]]].
 destruct (arithmetic_value_in_context wfΣ _ _ _ Γ rv local) as [[right [[typed_right erased_right] converted_right]]].
 cbn [arithmetic_expression_raw] in erased_left,erased_right. subst lhs rhs.
 pose proof (typed_literal := (conv_typing wfΣ _ _ _ _ converted_left).2).
 destruct (literal_typed_metadata Σ Γ (tNat ind value) (tInd ind [] []) typed_literal)
  as [md [[view found] member]]. destruct ind as [key index]; cbn in member;subst index.
 exists Γ,(literal_nat_type key),left,right,true. split.
 - apply sq. exact (local,(typed_left,(typed_right,literal_rule_type_typing Γ key md view local found))).
 - split; [exact execution|]. repeat split;reflexivity.
Qed.
Lemma origin_proposal_inv context A s context' B r lhs rhs result :
 origin_proposal validate guard declarations (template_universes Σ) valid_sort valid_instance
  (split_compare context A s context' B r lhs rhs) ↦ Some result ->
 origin_answer_evidence context A lhs rhs result /\ context' = context /\ B = A /\
 Sort.is_sprop s=false /\ Sort.is_sprop r=false.
Proof.
 intro observed. cbn [origin_proposal] in observed.
 destruct (arithmetic_context_same context context' && negb (Sort.is_sprop s) && negb (Sort.is_sprop r) && eqb_template_term A B) eqn:eligible;
  [|apply arithmetic_validation_return_inv in observed;discriminate observed].
 apply andb_true_iff in eligible as [eligible same_type]. apply andb_true_iff in eligible as [eligible right_sort].
 apply andb_true_iff in eligible as [same_context left_sort]. apply arithmetic_context_same_sound in same_context. subst context'.
 apply negb_true_iff in left_sort. apply negb_true_iff in right_sort.
 destruct (eqb_template_term_spec A B) as [types|different]; [subst B|discriminate same_type].
 destruct A; try (apply arithmetic_validation_return_inv in observed;discriminate observed).
 destruct u as [|level rest]; [|apply arithmetic_validation_return_inv in observed;discriminate observed].
 apply arithmetic_validation_bind_inv in observed as [[[]|] [first observed]].
 - apply arithmetic_validation_return_inv in observed. injection observed as <-. split.
   + apply origin_values_evidence. now apply origin_side_sound.
   + repeat split;try reflexivity;assumption.
 - apply arithmetic_validation_bind_inv in observed as [[[]|] [second observed]];
    [|apply arithmetic_validation_return_inv in observed;discriminate observed].
   apply arithmetic_validation_return_inv in observed. injection observed as <-. split.
   + apply origin_values_evidence,origin_values_symmetric. now apply origin_side_sound.
   + repeat split;try reflexivity;assumption.
Qed.
Lemma origin_proposal_sound : proposal_sound (TemplateSplit.step declarations (template_universes Σ))
 (origin_proposal validate guard declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intros q result observed. destruct q as [request|context A s context' B r lhs rhs|context context' lhs rhs];
  cbn [origin_proposal] in observed; try (apply arithmetic_validation_return_inv in observed;discriminate observed).
 destruct (arithmetic_context_same context context' && negb (Sort.is_sprop s) && negb (Sort.is_sprop r) && eqb_template_term A B) eqn:eligible;
  [|apply arithmetic_validation_return_inv in observed;discriminate observed].
 apply andb_true_iff in eligible as [eligible same_type]. apply andb_true_iff in eligible as [eligible right_sort].
 apply andb_true_iff in eligible as [same_context left_sort]. apply arithmetic_context_same_sound in same_context. subst context'.
 apply negb_true_iff in left_sort. apply negb_true_iff in right_sort.
 destruct (eqb_template_term_spec A B) as [types|different]; [subst B|discriminate same_type].
 destruct A; try (apply arithmetic_validation_return_inv in observed;discriminate observed).
 destruct u as [|level rest]; [|apply arithmetic_validation_return_inv in observed;discriminate observed].
 apply arithmetic_validation_bind_inv in observed as [[[]|] [first observed]].
 - apply arithmetic_validation_return_inv in observed. injection observed as <-.
   eapply (TemplateConversionTwoContextsRelevance.template_split_compare_relevance declarations (template_universes Σ)
    (backend := template_completed_backend declarations (template_universes Σ))) with (s:=Sort.type1)(r:=Sort.type1).
   + cbn. now rewrite left_sort.
   + cbn. now rewrite right_sort.
   + apply origin_values_graph. now apply origin_side_sound.
 - apply arithmetic_validation_bind_inv in observed as [[[]|] [second observed]];
    [|apply arithmetic_validation_return_inv in observed;discriminate observed].
   apply arithmetic_validation_return_inv in observed. injection observed as <-.
   eapply (TemplateConversionTwoContextsRelevance.template_split_compare_relevance declarations (template_universes Σ)
    (backend := template_completed_backend declarations (template_universes Σ))) with (s:=Sort.type1)(r:=Sort.type1).
   + cbn. now rewrite left_sort.
   + cbn. now rewrite right_sort.
   + apply origin_values_graph, origin_values_symmetric. now apply origin_side_sound.
Qed.
Lemma origin_proposal_total q : exists result,
 origin_proposal validate guard declarations (template_universes Σ) valid_sort valid_instance q ↦ result.
Proof.
 destruct q as [request|context A s context' B r lhs rhs|context context' lhs rhs];
  cbn [origin_proposal]; try (eexists; apply hasdef_ret).
 destruct (arithmetic_context_same context context' && negb (Sort.is_sprop s) && negb (Sort.is_sprop r) && eqb_template_term A B);
  [|eexists;apply hasdef_ret].
 destruct A; try (eexists;apply hasdef_ret). destruct u as [|level rest]; [|eexists;apply hasdef_ret].
 match goal with family : inductive |- _ => rename family into origin_ind end.
 destruct (origin_side_correct context origin_ind lhs rhs) as [[[]|] [run correct]].
 - exists (Some (Some true)). eapply hasdef_bind; [exact run|apply hasdef_ret].
 - destruct (origin_side_correct context origin_ind rhs lhs) as [[[]|] [other correct']].
   + exists (Some (Some true)). eapply hasdef_bind; [exact run|]. eapply hasdef_bind; [exact other|apply hasdef_ret].
   + exists None. eapply hasdef_bind; [exact run|]. eapply hasdef_bind; [exact other|apply hasdef_ret].
Qed.
End Correctness.
