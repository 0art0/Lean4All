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
From MetaRocq.SafeChecker Require Import TemplateNatZeroNumeral TemplateNatSuccessorNumeral.
From MetaRocq.SafeChecker Require Import TemplateConversionVerdicts.


From MetaRocq.SafeChecker Require Import TemplateNatCheckedHoles TemplateNatCheckedIslandAtom.
(** Recover only a checked successor field. The hole transformation is typed,
    reconstructs the exact original head and never replaces lazy WHNF fields. *)
Definition successor_field_atom declarations universes valid_sort valid_instance guard ind candidate field value raw :=
 if eqb_template_term raw field then p_bind
  (checked_successor_numeral declarations universes valid_sort valid_instance guard ind candidate field value)
  (fun result => p_ret (match result with Some tt => Some (ind,value) | None => None end))
 else p_ret None.
Definition successor_sum_plan ind raw : option (Ast.term * Ast.term) :=
 match raw with
 | Ast.tApp (Ast.tConstruct other 1 []) [Ast.tApp function arguments] =>
   if eqb other ind && arithmetic_addition_hint function then
     match rev arguments with
     | field :: zero :: parameters =>
       Some (field, arithmetic_raw_next ind (arithmetic_raw_call
         (Ast.lift 1 0 (Ast.mkApps function (rev parameters))) (Ast.lift 1 0 zero) (Ast.tRel 0)))
     | _ => None end
   else None
 | _ => None end.
Definition checked_successor_sum_head declarations universes valid_sort valid_instance guard ind candidate raw value :=
 match template_nat_literal_type declarations ind, NatLit.pred_view value, successor_sum_plan ind raw with
 | Some _, Some predecessor, Some (field,body) => direct_bind
  (generic_hole_step
   (successor_field_atom declarations universes valid_sort valid_instance guard ind candidate field predecessor)
   declarations universes valid_sort valid_instance guard ind ind [] raw field body)
  (fun cooked => direct_bind
   (island_atom_native_run_at island_atom_native_fuel declarations universes valid_sort valid_instance guard ind cooked)
   (fun result => let '(family,number) := result in
     p_ret (if eqb family ind && NatLit.eqb number value then Some tt else None)))
 | _,_,_ => p_ret None end.
Fixpoint successor_sum_search declarations universes valid_sort valid_instance guard ind raw value candidates :=
 match candidates with
 | [] => p_ret None
 | candidate::rest => p_bind
    (checked_successor_sum_head declarations universes valid_sort valid_instance guard ind candidate raw value)
    (fun result => match result with Some tt => p_ret (Some tt)
     | None => successor_sum_search declarations universes valid_sort valid_instance guard ind raw value rest end)
 end.
Definition successor_sum_origin declarations universes valid_sort valid_instance guard ind raw value candidates :=
 match template_nat_literal_type declarations ind with
 | None => p_ret None
 | Some _ => direct_bind
  (arithmetic_guarded_term_check declarations universes valid_sort valid_instance guard ind [] raw)
  (fun _ => direct_bind
   (template_split_run declarations universes (split_local (request_whnf [] raw)))
   (fun head => successor_sum_search declarations universes valid_sort valid_instance guard ind head value candidates))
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


Lemma successor_field_atom_correct key candidate field value raw :
 exists result, successor_field_atom declarations (template_universes Σ) valid_sort valid_instance guard
   (mkInd key 0) candidate field value raw ↦ result /\ island_atom_ok Σ raw result.
Proof.
 unfold successor_field_atom. destruct (eqb_template_term_spec raw field) as [same|different];
  [subst raw|exists None;split;[apply hasdef_ret|exact I]].
 destruct (checked_successor_numeral_total wfΣ hInj hHeads hNorm hComparison declarations translated
  valid_sort valid_instance sorts instances guard guard_valid key candidate field value) as [[[]|] computed].
 - exists (Some (mkInd key 0,value)). split.
   + eapply hasdef_bind;[exact computed|apply hasdef_ret].
   + eapply checked_successor_numeral_sound; eassumption.
 - exists None. split;[eapply hasdef_bind;[exact computed|apply hasdef_ret]|exact I].
Qed.
Lemma successor_field_atom_sound key candidate field value raw ind number :
 successor_field_atom declarations (template_universes Σ) valid_sort valid_instance guard (mkInd key 0)
  candidate field value raw ↦ Some (ind,number) ->
 arithmetic_value_correct (Σ:=Σ) (arithmetic_size_literal raw) ind number.
Proof.
 intro run. destruct (successor_field_atom_correct key candidate field value raw) as [result [computed correct]].
 pose proof (direct_hasdef_unique _ _ _ computed run) as same. subst result. exact correct.
Qed.
Lemma successor_field_atom_total key candidate field value raw :
 exists result, successor_field_atom declarations (template_universes Σ) valid_sort valid_instance guard
  (mkInd key 0) candidate field value raw ↦ result.
Proof. destruct (successor_field_atom_correct key candidate field value raw) as [result [computed correct]]. now exists result. Qed.
Lemma checked_successor_sum_head_correct key candidate raw value :
 exists result, checked_successor_sum_head declarations (template_universes Σ) valid_sort valid_instance guard
  (mkInd key 0) candidate raw value ↦ result /\
 (result = Some tt -> arithmetic_value_correct (Σ:=Σ) (arithmetic_size_literal raw) (mkInd key 0) value).
Proof.
 unfold checked_successor_sum_head.
 destruct (template_nat_literal_type declarations (mkInd key 0)) as [native|] eqn:nat_checked;
  [|exists None;split;[apply hasdef_ret|discriminate]].
 destruct (NatLit.pred_view value) as [predecessor|];
  [|exists None;split;[apply hasdef_ret|discriminate]].
 destruct (successor_sum_plan (mkInd key 0) raw) as [[field body]|];
  [|exists None;split;[apply hasdef_ret|discriminate]].
 destruct (template_nat_literal_type_sound Σ wfΣ hNorm hInj declarations [] (mkInd key 0) (NatLit.of_N 0) native
  translated localenv_nil nat_checked) as [[typed_native _]].
 destruct (literal_typed_metadata Σ [] (tNat (mkInd key 0) (NatLit.of_N 0)) (literal_nat_type key) typed_native)
  as [md [[view found] member]].
 pose proof (sorted := literal_rule_type_typing [] key md view localenv_nil found).
 assert (step_total : exists result, generic_hole_step
   (successor_field_atom declarations (template_universes Σ) valid_sort valid_instance guard (mkInd key 0) candidate field predecessor)
   declarations (template_universes Σ) valid_sort valid_instance guard (mkInd key 0) (mkInd key 0) [] raw field body ↦ result).
 { eapply generic_hole_step_total with (Γ:=[]) (T:=literal_nat_type key) (s:=Sort.type1); eauto using successor_field_atom_sound,successor_field_atom_total,localenv_nil. }
 destruct step_total as [[cooked|] computed].
 2: { exists None. split;[now apply direct_bind_none|discriminate]. }
 destruct (island_atom_native_run_at_correct wfΣ hInj hHeads hNorm hComparison declarations translated
  valid_sort valid_instance sorts instances guard guard_valid island_atom_native_fuel key cooked)
  as [[[family number]|] [run_native native_correct]].
 2: { exists None. split;[eapply direct_bind_some;[exact computed|now apply direct_bind_none]|discriminate]. }
 exists (if eqb family (mkInd key 0) && NatLit.eqb number value then Some tt else None). split.
 - eapply direct_bind_some;[exact computed|]. eapply direct_bind_some;[exact run_native|apply hasdef_ret].
 - destruct (eqb family (mkInd key 0) && NatLit.eqb number value) eqn:matched;[|discriminate]. intro accepted.
   apply andb_true_iff in matched as [same_family same_value]. apply eqb_eq in same_family.
   apply NatLit.eqb_eq in same_value. subst family number.
   assert (step_sound : ∥ ∑ left right, (Σ ⨾ [] ⊢ left : literal_nat_type key) *
    (Σ ⨾ [] ⊢ right : literal_nat_type key) * (Σ ⨾ [] ⊢ left ≡ right : literal_nat_type key) *
    (trans left = raw) * (trans right = cooked) ∥).
   { eapply generic_hole_step_sound with (Γ:=[]) (T:=literal_nat_type key) (s:=Sort.type1); eauto using successor_field_atom_sound,successor_field_atom_total,localenv_nil;try reflexivity. }
   destruct step_sound as [[left [right [[[[left_typed right_typed] converted] erased_left] erased_right]]]].
   destruct native_correct as [[destination [[typed_destination erased_destination] converted_destination]]].
   assert (same : trans right = trans destination) by (rewrite erased_right;now symmetry).
   destruct (TemplateConversionErasureCoherence.template_erasure_structural_coherence wfΣ hInj hHeads hNorm hComparison
     same right_typed typed_destination (PCUICConversionChain.chain_nil _ _ _)) as [coherent].
   apply sq. exists left. split;[now split|].
   eapply conv_Trans;[reflexivity|exact converted|].
   eapply conv_Trans;[reflexivity|exact coherent|exact converted_destination].
Qed.
Lemma successor_sum_search_correct key raw value candidates :
 exists result, successor_sum_search declarations (template_universes Σ) valid_sort valid_instance guard
   (mkInd key 0) raw value candidates ↦ result /\
 (result = Some tt -> arithmetic_value_correct (Σ := Σ) (arithmetic_size_literal raw) (mkInd key 0) value).
Proof.
 induction candidates as [|candidate rest IH]; cbn [successor_sum_search].
 - exists None. split; [apply hasdef_ret|discriminate].
 - destruct (checked_successor_sum_head_correct key candidate raw value) as [[[]|] [computed correct]].
   + exists (Some tt). split; [eapply hasdef_bind; [exact computed|apply hasdef_ret]|exact correct].
   + destruct IH as [result [run sound]]. exists result. split;
       [eapply hasdef_bind; [exact computed|exact run]|exact sound].
Qed.
Lemma successor_sum_origin_correct key raw value candidates :
 exists result, successor_sum_origin declarations (template_universes Σ) valid_sort valid_instance guard
   (mkInd key 0) raw value candidates ↦ result /\
 (result = Some tt -> arithmetic_value_correct (Σ := Σ) (arithmetic_size_literal raw) (mkInd key 0) value).
Proof.
 unfold successor_sum_origin.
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
 destruct (successor_sum_search_correct key (trans H) value candidates) as [result [run sound]].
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
