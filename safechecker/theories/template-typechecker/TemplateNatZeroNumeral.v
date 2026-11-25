(* Distributed under the terms of the MIT license. *)
(** Recover a typed source for an already exposed numeral. Inline fixpoints
    in a reference reduct need not pass the deliberately rejecting arithmetic
    guard again. A candidate source is checked independently; its original
    reference weak head must match the reduct exactly. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree PCUICCumulativitySpec
 PCUICAnnotatedCumulTyping PCUICNatLiteralInversion PCUICNatLiteralTyping PCUICNatLiteralSyntax.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
 PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateConversionSplitTotality TemplateDirectCheck
 TemplateNatArithmeticValidation TemplateNatCheckedNumeral TemplateNatArithmeticEvaluator.
From Partial Require Import Partial Util PFix.
Local Open Scope type_scope.

Definition arithmetic_numeral_head_check declarations universes valid_sort valid_instance
 ind candidate raw value :=
 direct_bind (arithmetic_checked_numeral declarations universes valid_sort valid_instance ind candidate value)
  (fun _ => direct_bind
   (template_split_run declarations universes (split_local (request_whnf [] candidate)))
   (fun head => p_ret (if eqb_template_term head raw then Some tt else None))).

Definition arithmetic_zero_numeral_origin declarations ind value :=
 match arithmetic_addition_dependency declarations, NatLit.pred_view value with
 | Some addition, Some previous =>
   Some (Ast.tApp addition [Ast.tNat ind previous; Ast.tNat ind (NatLit.of_N 1)])
 | _, _ => None end.

(** Only nominate the multiplication source of this exposed successor. The
    first argument must retain its constructor syntax: replacing [S 63] by
    compact [64] can change the lazy reference head. Both the nominated value
    and exact head are checked below; this observation supplies no evidence.
    The bound limits scheduling cost, not proof search or semantic evaluation. *)
Definition arithmetic_zero_multiplication_observation (raw : Ast.term) :=
 match raw with
 | Ast.tApp (Ast.tConstruct ind 1 [])
    [Ast.tApp (Ast.tProj _ _) [Ast.tApp (Ast.tProj _ product) [first]]] =>
   match rev (snd (AstUtils.decompose_app product)), arithmetic_scalar_numeral first with
   | Ast.tNat other previous :: _, Some (family,n) =>
     let next := NatLit.succ previous in
     let value := NatLit.mul n next in
     if eqb ind family && eqb ind other && NatLit.leb value (NatLit.of_N 65536)
     then Some (ind,value,first,next) else None
   | _, _ => None end
 | _ => None end.

Definition arithmetic_zero_multiplication_origin declarations ind raw value :=
 match arithmetic_zero_multiplication_observation raw,
       arithmetic_multiplication_dependency declarations with
 | Some (other,n,first,next), Some multiplication =>
   if eqb ind other && NatLit.eqb n value
   then Some (Ast.tApp multiplication [first; Ast.tNat ind next]) else None
 | _, _ => None end.

Definition arithmetic_numeral_origin_check declarations universes valid_sort valid_instance
 ind origin raw value :=
 match origin with
 | Some candidate => arithmetic_numeral_head_check declarations universes valid_sort valid_instance
    ind candidate raw value
 | None => p_ret None end.

(** Preserve both existing successful checks before trying the new origin. *)
Definition arithmetic_zero_numeral_check declarations universes valid_sort valid_instance ind raw value :=
 p_bind (arithmetic_checked_numeral declarations universes valid_sort valid_instance ind raw value)
  (fun checked => match checked with
   | Some _ => p_ret (Some tt)
   | None => p_bind
     (arithmetic_numeral_origin_check declarations universes valid_sort valid_instance ind
       (arithmetic_zero_numeral_origin declarations ind value) raw value)
     (fun recovered => match recovered with
      | Some _ => p_ret (Some tt)
      | None => arithmetic_numeral_origin_check declarations universes valid_sort valid_instance ind
         (arithmetic_zero_multiplication_origin declarations ind raw value) raw value
      end) end).

Definition arithmetic_zero_evaluate declarations universes valid_sort valid_instance :=
 arithmetic_evaluate_with declarations universes valid_sort valid_instance
  (arithmetic_zero_numeral_check declarations universes valid_sort valid_instance).

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 declarations (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 valid_sort valid_instance
 (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u).

Lemma arithmetic_zero_checked_head ind candidate value :
 arithmetic_checked_numeral declarations (template_universes Σ) valid_sort valid_instance ind candidate value ↦ Some tt ->
 ∥ ∑ H, ((Σ ⨾ [] ⊢ H : tInd ind [] []) *
   (Σ ⨾ [] ⊢ H ≡ tNat ind value : tInd ind [] [])) *
   graph (TemplateSplit.step declarations (template_universes Σ))
    (split_local (request_whnf [] candidate)) (Some (trans H)) ∥.
Proof.
 intro checked. destruct (arithmetic_checked_numeral_sound wfΣ hInj hHeads hNorm hComparison
  translated valid_sort valid_instance sorts instances ind candidate value checked)
  as [[source [[typed erased] converted]]].
 pose proof (conv_typing wfΣ _ _ _ _ converted).2 as literal_typed.
 destruct (literal_typed_metadata Σ [] (tNat ind value) (tInd ind [] []) literal_typed)
  as [md [[view found] member]].
 destruct ind as [key index]; cbn in member; subst index.
 destruct (template_split_value_head_total wfΣ hInj hHeads hNorm hComparison translated
  [] source (literal_nat_type key) Sort.type1 typed
  (literal_rule_type_typing [] key md view localenv_nil found) eq_refl)
  as [H [[exposed normal] run]].
 apply sq. exists H. split.
 - split; [exact (conv_typing wfΣ _ _ _ _ exposed).2|].
   eapply conv_Trans; [reflexivity| |exact converted].
   apply conv_Sym; exact exposed.
 - now rewrite erased in run.
Qed.

Lemma arithmetic_numeral_head_check_sound ind candidate raw value :
 arithmetic_numeral_head_check declarations (template_universes Σ) valid_sort valid_instance ind candidate raw value ↦ Some tt ->
 ∥ ∑ source, ((Σ ⨾ [] ⊢ source : tInd ind [] []) * (trans source = raw)) *
   (Σ ⨾ [] ⊢ source ≡ tNat ind value : tInd ind [] []) ∥.
Proof.
 unfold arithmetic_numeral_head_check. intro observed.
 apply arithmetic_validation_bind_inv in observed as [[[]|] [checked observed]];
  [|apply arithmetic_validation_return_inv in observed; discriminate].
 apply arithmetic_validation_bind_inv in observed as [[head|] [computed observed]];
  [|apply arithmetic_validation_return_inv in observed; discriminate].
 cbn in observed. destruct eqb_template_term eqn:same;
  [|apply arithmetic_validation_return_inv in observed; discriminate].
 destruct (eqb_template_term_spec head raw) as [equal|different]; [|discriminate same].
 destruct (arithmetic_zero_checked_head ind candidate value checked) as [[H [[typed converted] run]]].
 apply computational_pfix_graph_iff in run.
 change (template_split_run declarations (template_universes Σ)
  (split_local (request_whnf [] candidate)) ↦ Some (trans H)) in run.
 pose proof (direct_hasdef_unique _ _ _ run computed) as unique. injection unique as unique.
 apply sq. exists H. split; [split; [exact typed|congruence]|exact converted].
Qed.

Lemma arithmetic_numeral_head_check_total ind candidate raw value :
 exists result, arithmetic_numeral_head_check declarations (template_universes Σ) valid_sort valid_instance ind candidate raw value ↦ result.
Proof.
 destruct (arithmetic_checked_numeral_total wfΣ hInj hHeads hNorm hComparison translated
  valid_sort valid_instance sorts instances ind candidate value) as [[[]|] checked].
 - destruct (arithmetic_zero_checked_head ind candidate value checked) as [[H [[typed converted] run]]].
   apply computational_pfix_graph_iff in run.
   exists (if eqb_template_term (trans H) raw then Some tt else None).
   unfold arithmetic_numeral_head_check. eapply direct_bind_some; [exact checked|].
   eapply direct_bind_some; [exact run|]. destruct eqb_template_term; apply hasdef_ret.
 - exists None. unfold arithmetic_numeral_head_check. now apply direct_bind_none.
Qed.

Lemma arithmetic_numeral_origin_check_sound ind origin raw value :
 arithmetic_numeral_origin_check declarations (template_universes Σ) valid_sort valid_instance ind origin raw value ↦ Some tt ->
 ∥ ∑ source, ((Σ ⨾ [] ⊢ source : tInd ind [] []) * (trans source = raw)) *
   (Σ ⨾ [] ⊢ source ≡ tNat ind value : tInd ind [] []) ∥.
Proof.
 destruct origin; cbn [arithmetic_numeral_origin_check].
 - apply arithmetic_numeral_head_check_sound.
 - intro observed. apply arithmetic_validation_return_inv in observed; discriminate.
Qed.

Lemma arithmetic_numeral_origin_check_total ind origin raw value :
 exists result, arithmetic_numeral_origin_check declarations (template_universes Σ) valid_sort valid_instance ind origin raw value ↦ result.
Proof.
 destruct origin; cbn [arithmetic_numeral_origin_check].
 - apply arithmetic_numeral_head_check_total.
 - exists None. apply hasdef_ret.
Qed.

Lemma arithmetic_zero_numeral_check_sound ind raw value :
 arithmetic_zero_numeral_check declarations (template_universes Σ) valid_sort valid_instance ind raw value ↦ Some tt ->
 ∥ ∑ source, ((Σ ⨾ [] ⊢ source : tInd ind [] []) * (trans source = raw)) *
   (Σ ⨾ [] ⊢ source ≡ tNat ind value : tInd ind [] []) ∥.
Proof.
 unfold arithmetic_zero_numeral_check. intro observed.
 apply arithmetic_validation_bind_inv in observed as [[[]|] [checked observed]].
 - eapply arithmetic_checked_numeral_sound; eauto.
 - apply arithmetic_validation_bind_inv in observed as [[[]|] [recovered observed]].
   + eapply arithmetic_numeral_origin_check_sound; exact recovered.
   + eapply arithmetic_numeral_origin_check_sound; exact observed.
Qed.

Lemma arithmetic_zero_numeral_check_total ind raw value :
 exists result, arithmetic_zero_numeral_check declarations (template_universes Σ) valid_sort valid_instance ind raw value ↦ result.
Proof.
 unfold arithmetic_zero_numeral_check.
 destruct (arithmetic_checked_numeral_total wfΣ hInj hHeads hNorm hComparison translated
  valid_sort valid_instance sorts instances ind raw value) as [[[]|] checked].
 - exists (Some tt). eapply hasdef_bind; [exact checked|apply hasdef_ret].
 - destruct (arithmetic_numeral_origin_check_total ind
     (arithmetic_zero_numeral_origin declarations ind value) raw value) as [[[]|] recovered].
   + exists (Some tt). eapply hasdef_bind; [exact checked|].
     eapply hasdef_bind; [exact recovered|apply hasdef_ret].
   + destruct (arithmetic_numeral_origin_check_total ind
       (arithmetic_zero_multiplication_origin declarations ind raw value) raw value) as [result run].
     exists result. eapply hasdef_bind; [exact checked|].
     eapply hasdef_bind; [exact recovered|exact run].
Qed.

Lemma arithmetic_zero_evaluate_sound expression ind value :
 arithmetic_zero_evaluate declarations (template_universes Σ) valid_sort valid_instance expression ↦ Some (ind,value) ->
 arithmetic_value_correct (Σ := Σ) expression ind value.
Proof.
 eapply (arithmetic_evaluate_with_sound wfΣ hInj hHeads hNorm hComparison declarations translated
  valid_sort valid_instance sorts instances); eauto using arithmetic_zero_numeral_check_sound.
Qed.
Lemma arithmetic_zero_evaluate_total expression :
 exists result, arithmetic_zero_evaluate declarations (template_universes Σ) valid_sort valid_instance expression ↦ result.
Proof.
 eapply (arithmetic_evaluate_with_total wfΣ hInj hHeads hNorm hComparison declarations translated
  valid_sort valid_instance sorts instances); eauto using arithmetic_zero_numeral_check_sound, arithmetic_zero_numeral_check_total.
Qed.
End Correctness.
