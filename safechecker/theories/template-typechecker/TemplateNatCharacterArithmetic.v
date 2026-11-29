(* Distributed under the terms of the MIT license. *)
(** Character candidates are checked by an executor using only the earlier
    Boolean evaluator. It cannot recursively certify its own candidates. *)
From Stdlib Require Import List NArith Bool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICPrimitiveFree
 PCUICAnnotatedCumulTyping PCUICNatBoolean PCUICNatLiteralShape PCUICNatLiteralSyntax.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts
 TemplateNatArithmeticEvaluator TemplateNatBooleanEvaluator TemplateNatBooleanCheckedNumeral.
From Partial Require Import Util Partial.
Import ListNotations.
Local Open Scope bs_scope.
Local Open Scope type_scope.

Definition arithmetic_character_hint (key : kername) :=
 String.prefix "[""Char"",""ofNat""]@" key.2.
Definition arithmetic_character_projection_hint (key : kername) :=
 arithmetic_scalar_projection_hint key || String.prefix "[""Char"",""toNat""]@" key.2.
Definition arithmetic_character_value value :=
 let n := NatLit.to_N value in
 if ((n <? 1114112) && ((n <? 55296) || (57343 <? n)))%N then value else NatLit.of_N 0%N.
Fixpoint arithmetic_character_candidate (raw : Ast.term) : option (inductive * NatLit.natlit) :=
 match raw with
 | Ast.tProj _ value => arithmetic_character_candidate value
 | Ast.tApp (Ast.tConst key _) arguments =>
   if arithmetic_character_hint key then
    match arguments with
    | [value] => match arithmetic_scalar_numeral value with
      | Some (ind,n) => Some (ind,arithmetic_character_value n) | None => None end
    | _ => None end
   else if arithmetic_character_projection_hint key then
    match find (fun candidate => match candidate with Some _ => true | None => false end)
      (List.rev (map arithmetic_character_candidate arguments)) with
    | Some candidate => candidate | None => None end
   else arithmetic_scalar_candidate raw
 | _ => arithmetic_scalar_candidate raw end.
Definition arithmetic_character_parse := arithmetic_parse_with arithmetic_character_candidate.
Definition arithmetic_character_boolean_reify raw :=
 match arithmetic_boolean_parse_with arithmetic_character_parse raw with
 | Some expression => if eqb_template_term (arithmetic_boolean_expression_raw expression) raw
    then Some expression else None
 | None => None end.
Lemma arithmetic_character_boolean_reify_exact raw expression :
 arithmetic_character_boolean_reify raw = Some expression ->
 arithmetic_boolean_expression_raw expression = raw.
Proof.
 unfold arithmetic_character_boolean_reify.
 destruct arithmetic_boolean_parse_with as [candidate|]; [|discriminate].
 destruct (eqb_template_term_spec (arithmetic_boolean_expression_raw candidate) raw);
 intro same; [injection same as <-;assumption|discriminate].
Qed.
Definition arithmetic_character_evaluate declarations universes valid_sort valid_instance :=
 arithmetic_evaluate_with declarations universes valid_sort valid_instance
  (arithmetic_boolean_checked_numeral declarations universes valid_sort valid_instance).
Definition arithmetic_character_boolean_evaluate declarations universes valid_sort valid_instance family :=
 arithmetic_boolean_evaluate_with declarations universes valid_sort valid_instance family
  (arithmetic_character_evaluate declarations universes valid_sort valid_instance).
Fixpoint arithmetic_character_term (raw : Ast.term) : bool :=
 match raw with
 | Ast.tConst key _ => arithmetic_character_hint key
 | Ast.tApp function arguments => arithmetic_character_term function || existsb arithmetic_character_term arguments
 | Ast.tProj _ value => arithmetic_character_term value
 | _ => false end.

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
Lemma arithmetic_character_evaluate_sound expression ind value :
 arithmetic_character_evaluate declarations (template_universes Σ) valid_sort valid_instance expression ↦ Some (ind,value) ->
 arithmetic_value_correct (Σ := Σ) expression ind value.
Proof.
 eapply (arithmetic_evaluate_with_sound wfΣ hInj hHeads hNorm hComparison declarations translated valid_sort valid_instance sorts instances).
 intros; eapply arithmetic_boolean_checked_numeral_sound; eauto.
Qed.
Lemma arithmetic_character_evaluate_total expression : exists result,
 arithmetic_character_evaluate declarations (template_universes Σ) valid_sort valid_instance expression ↦ result.
Proof.
 eapply (arithmetic_evaluate_with_total wfΣ hInj hHeads hNorm hComparison declarations translated valid_sort valid_instance sorts instances).
 - intros; eapply arithmetic_boolean_checked_numeral_sound; eauto.
 - intros; eapply arithmetic_boolean_checked_numeral_total; eauto.
Qed.
Context {boolean bmd} (bview : literal_block_view LiteralBool boolean bmd)
 (bfound : lookup_env Σ.1 boolean = Some (PCUICEnvironment.InductiveDecl bmd)).
Lemma arithmetic_character_boolean_evaluate_sound expression value :
 arithmetic_character_boolean_evaluate declarations (template_universes Σ) valid_sort valid_instance
  (mkInd boolean 0) expression ↦ Some value ->
 arithmetic_boolean_value_correct (Σ := Σ) (boolean := boolean) expression value.
Proof.
 eapply (arithmetic_boolean_evaluate_with_sound wfΣ hInj hHeads hNorm hComparison declarations translated valid_sort valid_instance sorts instances bview bfound).
 exact arithmetic_character_evaluate_sound.
Qed.
Lemma arithmetic_character_boolean_evaluate_total expression : exists result,
 arithmetic_character_boolean_evaluate declarations (template_universes Σ) valid_sort valid_instance
  (mkInd boolean 0) expression ↦ result.
Proof.
 eapply (arithmetic_boolean_evaluate_with_total wfΣ hInj hHeads hNorm hComparison declarations translated valid_sort valid_instance sorts instances bview bfound).
 - exact arithmetic_character_evaluate_sound.
 - exact arithmetic_character_evaluate_total.
Qed.
End Correctness.
