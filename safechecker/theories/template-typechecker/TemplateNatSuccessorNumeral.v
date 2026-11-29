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

Definition checked_candidate_numeral declarations universes valid_sort valid_instance ind candidate value : partial (option unit) :=
 match arithmetic_reify candidate with
 | None => p_ret None
 | Some expression => direct_bind (arithmetic_evaluate declarations universes valid_sort valid_instance expression)
   (fun result => let '(family,number) := result in
    p_ret (if eqb family ind && NatLit.eqb number value then Some tt else None)) end.
Definition checked_candidate_reference_head declarations universes valid_sort valid_instance ind candidate raw value :
 partial (option unit) :=
 direct_bind (checked_candidate_numeral declarations universes valid_sort valid_instance ind candidate value)
 (fun _ => direct_bind (template_split_run declarations universes (split_local (request_whnf [] candidate)))
   (fun head => p_ret (if eqb_template_term head raw then Some tt else None))).
Definition checked_successor_numeral declarations universes valid_sort valid_instance guard
 ind candidate raw value : partial (option unit) :=
 direct_bind (checked_candidate_reference_head declarations universes valid_sort valid_instance ind candidate
   (Ast.tApp (Ast.tConstruct ind 1 []) [raw]) (NatLit.succ value))
 (fun _ => arithmetic_guarded_term_check declarations universes valid_sort valid_instance guard ind [] raw).

Definition checked_reference_numeral declarations universes valid_sort valid_instance guard ind raw :
 partial (option NatLit.natlit) :=
 match template_nat_literal_type declarations ind with
 | None => p_ret None
 | Some _ => direct_bind
   (arithmetic_guarded_term_check declarations universes valid_sort valid_instance guard ind [] raw)
   (fun _ => p_bind (template_split_run declarations universes (split_local (request_whnf [] raw)))
     (fun result => p_ret (match result with Some head => read_literal ind head | None => None end)))
 end.

(** Recover a partly unfolded closed numeral from a checked source with the
    identical original reference head. Candidate names and values are hints. *)
Fixpoint checked_origin_search declarations universes valid_sort valid_instance ind raw value
 (candidates : list Ast.term) : partial (option unit) :=
 match candidates with
 | [] => p_ret None
 | candidate :: rest => p_bind
   (checked_candidate_reference_head declarations universes valid_sort valid_instance ind candidate raw value)
   (fun result => match result with Some tt => p_ret (Some tt)
    | None => checked_origin_search declarations universes valid_sort valid_instance ind raw value rest end)
 end.
Definition checked_origin_numeral declarations universes valid_sort valid_instance guard ind raw value candidates : partial (option unit) :=
 match template_nat_literal_type declarations ind with
 | None => p_ret None
 | Some _ => direct_bind
   (arithmetic_guarded_term_check declarations universes valid_sort valid_instance guard ind [] raw)
   (fun _ => direct_bind (template_split_run declarations universes (split_local (request_whnf [] raw)))
     (fun head => checked_origin_search declarations universes valid_sort valid_instance ind head value candidates))
 end.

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

Lemma checked_successor_injective Γ key md (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md)) left right :
 Σ ⨾ Γ ⊢ left : literal_nat_type key ->
 Σ ⨾ Γ ⊢ literal_nat_next key left ≡ literal_nat_next key right : literal_nat_type key ->
 Σ ⨾ Γ ⊢ left ≡ right : literal_nat_type key.
Proof.
 intros typed converted.
 pose proof (literal_rule_declared_next _ _ view found) as next.
 destruct (literal_rule_header _ _ view)
   as (finite & pars & params & free & variance & indices & sort & relevant & complete & projections).
 assert (fin : isCoFinite md.(ind_finite) = false).
 { destruct md.(ind_finite); cbn; congruence. }
 assert (eta : eta_record (literal_rule_body _ _ view) = false).
 { unfold eta_record. now rewrite (literal_rule_constructors _ _ view). }
 assert (plain : ind_var (mkInd key 0) md (literal_rule_body _ _ view) = None).
 { unfold ind_var. rewrite variance. destruct ind_movable; reflexivity. }
 assert (allowed : is_allowed_ind_elimination
   (literal_rule_body _ _ view).(ind_kelim) (Sort.super observer_tag_sort)).
 { pose proof (declared_type_constructor_elimination wfΣ next
    ltac:(now rewrite sort)) as elim. now rewrite elim. }
 unfold literal_nat_next in converted.
 pose proof (parameterized_constructor_arguments_convert_with_lets
   wfΣ hNorm hInj hHeads next relevant fin eta plain allowed converted) as arguments.
 depelim arguments.
 match goal with compared : sigT _ |- _ =>
  destruct compared as [U compared]; exact (conversion_retype wfΣ compared typed)
 end.
Qed.


Lemma checked_candidate_numeral_correct ind candidate value :
 exists result, checked_candidate_numeral declarations (template_universes Σ) valid_sort valid_instance
  ind candidate value ↦ result /\
 (result = Some tt -> arithmetic_value_correct (Σ := Σ) (arithmetic_size_literal candidate) ind value).
Proof.
 unfold checked_candidate_numeral.
 destruct (arithmetic_reify candidate) as [expression|] eqn:reified.
 2: { exists None. split; [apply hasdef_ret|discriminate]. }
 destruct (arithmetic_evaluate_total wfΣ hInj hHeads hNorm hComparison declarations translated
   valid_sort valid_instance sorts instances expression) as [[[family number]|] computed].
 2: { exists None. split; [now apply direct_bind_none|discriminate]. }
 exists (if eqb family ind && NatLit.eqb number value then Some tt else None). split.
 - eapply direct_bind_some; [exact computed|apply hasdef_ret].
 - destruct (eqb family ind && NatLit.eqb number value) eqn:equal; [|discriminate]. intro accepted.
   apply Bool.andb_true_iff in equal as [same_family same_number].
   apply eqb_eq in same_family. apply NatLit.eqb_eq in same_number. subst family number.
   destruct (arithmetic_evaluate_sound wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances expression ind value computed)
     as [[source [[typed erased] converted]]].
   apply sq. exists source. split; [split; [exact typed|]|exact converted].
   cbn [arithmetic_expression_raw]. now rewrite <- (arithmetic_reify_exact _ _ reified).
Qed.
Lemma checked_candidate_reference_value key candidate value :
 arithmetic_value_correct (Σ := Σ) (arithmetic_size_literal candidate) (mkInd key 0) value ->
 ∥ ∑ head, (Σ ⨾ [] ⊢ head : literal_nat_type key) *
   (Σ ⨾ [] ⊢ head ≡ tNat (mkInd key 0) value : literal_nat_type key) *
   (template_split_run declarations (template_universes Σ) (split_local (request_whnf [] candidate)) ↦ Some (trans head)) ∥.
Proof.
 intros [[source [[typed erased] converted]]].
 pose proof (typed_literal := (conv_typing wfΣ _ _ _ _ converted).2).
 destruct (literal_typed_metadata Σ [] (tNat (mkInd key 0) value) (literal_nat_type key) typed_literal)
   as [md [[view found] member]].
 pose proof (sorted := literal_rule_type_typing [] key md view localenv_nil found).
 destruct (template_split_value_head_total wfΣ hInj hHeads hNorm hComparison translated
   [] source (literal_nat_type key) Sort.type1 typed sorted eq_refl) as [H [[reduced stable] graph]].
 apply computational_pfix_graph_iff in graph.
 change (template_split_run declarations (template_universes Σ)
   (split_local (request_whnf [] (trans source))) ↦ Some (trans H)) in graph.
 change (trans source = candidate) in erased. rewrite erased in graph.
 apply sq. exists H. split; [split|exact graph].
 - exact (conv_typing wfΣ _ _ _ _ reduced).2.
 - eapply conv_Trans; [reflexivity|now apply conv_Sym|exact converted].
Qed.
Lemma checked_candidate_reference_head_correct key candidate raw value :
 exists result, checked_candidate_reference_head declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) candidate raw value ↦ result /\
 (result = Some tt -> arithmetic_value_correct (Σ := Σ) (arithmetic_size_literal raw) (mkInd key 0) value).
Proof.
 unfold checked_candidate_reference_head.
 destruct (checked_candidate_numeral_correct (mkInd key 0) candidate value) as [[[]|] [computed correct]].
 2: { exists None. split; [now apply direct_bind_none|discriminate]. }
 destruct (checked_candidate_reference_value key candidate value (correct eq_refl))
   as [[H [[typed converted] reference]]].
 exists (if eqb_template_term (trans H) raw then Some tt else None). split.
 - eapply direct_bind_some; [exact computed|]. eapply direct_bind_some; [exact reference|apply hasdef_ret].
 - destruct (eqb_template_term_spec (trans H) raw) as [same|different]; [|discriminate].
   intro accepted. apply sq. exists H. split; [split; [exact typed|exact same]|exact converted].
Qed.
Lemma checked_candidate_reference_head_sound key candidate raw value :
 checked_candidate_reference_head declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) candidate raw value ↦ Some tt ->
 arithmetic_value_correct (Σ := Σ) (arithmetic_size_literal raw) (mkInd key 0) value.
Proof.
 intro checked. destruct (checked_candidate_reference_head_correct key candidate raw value) as [result [computed correct]].
 pose proof (direct_hasdef_unique _ _ _ computed checked) as same. subst result. now apply correct.
Qed.
Lemma checked_candidate_reference_head_total key candidate raw value :
 exists result, checked_candidate_reference_head declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) candidate raw value ↦ result.
Proof. destruct (checked_candidate_reference_head_correct key candidate raw value) as [result [computed correct]]. now exists result. Qed.
Lemma checked_successor_numeral_sound key candidate raw value :
 checked_successor_numeral declarations (template_universes Σ) valid_sort valid_instance guard
   (mkInd key 0) candidate raw value ↦ Some tt ->
 arithmetic_value_correct (Σ := Σ) (arithmetic_size_literal raw) (mkInd key 0) value.
Proof.
 unfold checked_successor_numeral, direct_bind. intro observed.
 destruct (arithmetic_validation_bind_inv _ _ _ observed) as [[[]|] [head_checked raw_checked]];
  [|apply arithmetic_validation_return_inv in raw_checked; discriminate].
 destruct (checked_candidate_reference_head_sound key candidate _ _ head_checked)
   as [[whole [[typed_whole erased_whole] converted_whole]]].
 pose proof (typed_literal := (conv_typing wfΣ _ _ _ _ converted_whole).2).
 destruct (literal_typed_metadata Σ [] (tNat (mkInd key 0) (NatLit.succ value))
   (literal_nat_type key) typed_literal) as [md [[view found] member]].
 destruct (arithmetic_guarded_term_accepted wfΣ hInj hHeads hNorm hComparison translated
   valid_sort valid_instance sorts instances view found guard guard_valid [] raw tt localenv_nil raw_checked)
   as [[field [typed_field erased_field]]].
 pose proof (next_typed := literal_rule_next_typing wfΣ [] key md view field localenv_nil found typed_field).
 assert (same_erasure : trans whole = trans (literal_nat_next key field)).
 { change (trans whole = Ast.tApp (Ast.tConstruct (mkInd key 0) 1 []) [trans field]).
   now rewrite erased_whole, erased_field. }
 destruct (TemplateConversionErasureCoherence.template_erasure_structural_coherence wfΣ hInj hHeads hNorm hComparison
   same_erasure typed_whole next_typed (PCUICConversionChain.chain_nil _ _ _)) as [bridge].
 pose proof (native_view := literal_rule_conversion wfΣ [] key md view (NatLit.succ value) localenv_nil found).
 unfold nat_literal_view in native_view. rewrite NatLit.pred_view_succ in native_view.
 change (Σ ⨾ [] ⊢ tNat (mkInd key 0) (NatLit.succ value) ≡
   literal_nat_next key (tNat (mkInd key 0) value) : literal_nat_type key) in native_view.
 assert (next_converted : Σ ⨾ [] ⊢ literal_nat_next key field ≡
   literal_nat_next key (tNat (mkInd key 0) value) : literal_nat_type key).
 { eapply conv_Trans; [reflexivity|now apply conv_Sym|].
   eapply conv_Trans; [reflexivity|exact converted_whole|exact native_view]. }
 pose proof (converted := checked_successor_injective [] key md view found field
   (tNat (mkInd key 0) value) typed_field next_converted).
 apply sq. exists field. split; [split; [exact typed_field|exact erased_field]|exact converted].
Qed.
Lemma checked_successor_numeral_total key candidate raw value :
 exists result, checked_successor_numeral declarations (template_universes Σ) valid_sort valid_instance guard
   (mkInd key 0) candidate raw value ↦ result.
Proof.
 destruct (checked_candidate_reference_head_total key candidate
   (Ast.tApp (Ast.tConstruct (mkInd key 0) 1 []) [raw]) (NatLit.succ value))
   as [[[]|] checked].
 2: { exists None. unfold checked_successor_numeral. now apply direct_bind_none. }
 destruct (checked_candidate_reference_head_sound key candidate _ _ checked)
   as [[whole [[typed_whole erased_whole] converted_whole]]].
 pose proof (typed_literal := (conv_typing wfΣ _ _ _ _ converted_whole).2).
 destruct (literal_typed_metadata Σ [] (tNat (mkInd key 0) (NatLit.succ value))
   (literal_nat_type key) typed_literal) as [md [[view found] member]].
 destruct (arithmetic_guarded_term_check_correct wfΣ hInj hHeads hNorm hComparison translated
   valid_sort valid_instance sorts instances view found guard guard_valid [] raw localenv_nil)
   as [result [run correct]].
 exists result. unfold checked_successor_numeral. eapply direct_bind_some; eassumption.
Qed.

Lemma checked_reference_numeral_correct key raw :
 exists result, checked_reference_numeral declarations (template_universes Σ) valid_sort valid_instance guard
   (mkInd key 0) raw ↦ result /\
 match result with Some value => arithmetic_value_correct (Σ := Σ) (arithmetic_size_literal raw) (mkInd key 0) value
 | None => True end.
Proof.
 unfold checked_reference_numeral.
 destruct (template_nat_literal_type declarations (mkInd key 0)) as [A|] eqn:native.
 2: { exists None. split; [apply hasdef_ret|exact I]. }
 destruct (template_nat_literal_type_sound Σ wfΣ hNorm hInj declarations [] (mkInd key 0)
  (NatLit.of_N 0) A translated localenv_nil native) as [[literal erased_literal]].
 destruct (literal_typed_metadata Σ [] (tNat (mkInd key 0) (NatLit.of_N 0))
  (literal_nat_type key) literal) as [md [[view found] member]].
 destruct (arithmetic_guarded_term_check_correct wfΣ hInj hHeads hNorm hComparison translated
   valid_sort valid_instance sorts instances view found guard guard_valid [] raw localenv_nil)
   as [[[]|] [computed correct]].
 2: { exists None. split; [now apply direct_bind_none|exact I]. }
 destruct correct as [[source [typed erased]]].
 pose proof (sorted := literal_rule_type_typing [] key md view localenv_nil found).
 destruct (template_split_value_head_total wfΣ hInj hHeads hNorm hComparison translated
    [] source (literal_nat_type key) Sort.type1 typed sorted eq_refl)
   as [H [[converted stable] reference]].
 apply computational_pfix_graph_iff in reference.
 change (template_split_run declarations (template_universes Σ)
   (split_local (request_whnf [] (trans source))) ↦ Some (trans H)) in reference.
 rewrite erased in reference.
 exists (read_literal (mkInd key 0) (trans H)). split.
 - eapply direct_bind_some; [exact computed|]. eapply hasdef_bind; [exact reference|apply hasdef_ret].
 - destruct (read_literal (mkInd key 0) (trans H)) as [value|] eqn:read; [|exact I].
   pose proof (typed_head := (conv_typing wfΣ _ _ _ _ converted).2).
   pose proof (canonical := literal_rule_conversion wfΣ [] key md view value localenv_nil found).
   destruct (conv_typing wfΣ _ _ _ _ canonical) as [typed_value typed_view].
   destruct (read_literal_inv _ _ _ read) as [shape|shape].
   + assert (shape' : trans H = trans (tNat (mkInd key 0) value)) by exact shape.
     destruct (TemplateConversionErasureCoherence.template_erasure_structural_coherence wfΣ hInj hHeads hNorm hComparison
      shape' typed_head typed_value (PCUICConversionChain.chain_nil _ _ _)) as [same].
     apply sq. exists source. split; [now split|].
     eapply conv_Trans; [reflexivity|exact converted|exact same].
   + assert (shape' : trans H = trans (nat_literal_view (mkInd key 0) value)).
     { rewrite trans_nat_literal_view. exact shape. }
     destruct (TemplateConversionErasureCoherence.template_erasure_structural_coherence wfΣ hInj hHeads hNorm hComparison
       shape' typed_head typed_view (PCUICConversionChain.chain_nil _ _ _)) as [same].
     apply sq. exists source. split; [now split|].
     eapply conv_Trans; [reflexivity|exact converted|].
     eapply conv_Trans; [reflexivity|exact same|now apply conv_Sym].
Qed.
Lemma checked_origin_search_correct key raw value candidates :
 exists result, checked_origin_search declarations (template_universes Σ) valid_sort valid_instance
   (mkInd key 0) raw value candidates ↦ result /\
 (result = Some tt -> arithmetic_value_correct (Σ := Σ) (arithmetic_size_literal raw) (mkInd key 0) value).
Proof.
 induction candidates as [|candidate rest IH]; cbn [checked_origin_search].
 - exists None. split; [apply hasdef_ret|discriminate].
 - destruct (checked_candidate_reference_head_correct key candidate raw value) as [[[]|] [computed correct]].
   + exists (Some tt). split; [eapply hasdef_bind; [exact computed|apply hasdef_ret]|exact correct].
   + destruct IH as [result [run sound]]. exists result. split;
       [eapply hasdef_bind; [exact computed|exact run]|exact sound].
Qed.
Lemma checked_origin_numeral_correct key raw value candidates :
 exists result, checked_origin_numeral declarations (template_universes Σ) valid_sort valid_instance guard
   (mkInd key 0) raw value candidates ↦ result /\
 (result = Some tt -> arithmetic_value_correct (Σ := Σ) (arithmetic_size_literal raw) (mkInd key 0) value).
Proof.
 unfold checked_origin_numeral.
 destruct (template_nat_literal_type declarations (mkInd key 0)) as [A|] eqn:native.
 2: { exists None. split; [apply hasdef_ret|discriminate]. }
 destruct (template_nat_literal_type_sound Σ wfΣ hNorm hInj declarations [] (mkInd key 0)
  (NatLit.of_N 0) A translated localenv_nil native) as [[literal erased_literal]].
 destruct (literal_typed_metadata Σ [] (tNat (mkInd key 0) (NatLit.of_N 0))
  (literal_nat_type key) literal) as [md [[view found] member]].
 destruct (arithmetic_guarded_term_check_correct wfΣ hInj hHeads hNorm hComparison translated
   valid_sort valid_instance sorts instances view found guard guard_valid [] raw localenv_nil)
   as [[[]|] [computed correct]].
 2: { exists None. split; [now apply direct_bind_none|discriminate]. }
 destruct correct as [[source [typed erased]]].
 pose proof (sorted := literal_rule_type_typing [] key md view localenv_nil found).
 destruct (template_split_value_head_total wfΣ hInj hHeads hNorm hComparison translated
    [] source (literal_nat_type key) Sort.type1 typed sorted eq_refl)
   as [H [[converted stable] reference]].
 apply computational_pfix_graph_iff in reference.
 change (template_split_run declarations (template_universes Σ)
   (split_local (request_whnf [] (trans source))) ↦ Some (trans H)) in reference.
 rewrite erased in reference.
 destruct (checked_origin_search_correct key (trans H) value candidates) as [result [run sound]].
 exists result. split.
 - eapply direct_bind_some; [exact computed|]. eapply direct_bind_some; eassumption.
 - intro accepted. destruct (sound accepted) as [[head [[typed_head erased_head] value_head]]].
   assert (same_erasure : trans H = trans head) by now rewrite erased_head.
   destruct (TemplateConversionErasureCoherence.template_erasure_structural_coherence wfΣ hInj hHeads hNorm hComparison
     same_erasure (conv_typing wfΣ _ _ _ _ converted).2 typed_head
     (PCUICConversionChain.chain_nil _ _ _)) as [bridge].
   apply sq. exists source. split; [now split|].
   eapply conv_Trans; [reflexivity|exact converted|].
   eapply conv_Trans; [reflexivity|exact bridge|exact value_head].
Qed.
End Correctness.
