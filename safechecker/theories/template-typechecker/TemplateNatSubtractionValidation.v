(* Distributed under the terms of the MIT license. *)
(** Subtraction is authorized by its open equations and an independently
    validated predecessor dependency. All checks use the reference runner. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.Common Require NatLit.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree
 PCUICNatLiteralShape PCUICNatLiteralSyntax PCUICNatLiteralTyping
 PCUICNatArithmetic PCUICNatSubtraction.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
 PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.Template Require Import AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateNatLiteralInference.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts
 TemplateDirectCheck TemplateConversionSplitTotality TemplateNatArithmeticValidation
 TemplateNatBinaryFunction TemplateNatPredecessorValidation.
From Partial Require Import Util Partial.
Local Open Scope type_scope.

Definition subtraction_raw_right (ind : inductive) predecessor function (successor : bool) :=
 if successor then Ast.mkApps predecessor [arithmetic_raw_call function (Ast.tRel 1) (Ast.tRel 0)]
 else Ast.tRel 1.

Definition subtraction_equation_check declarations universes ind predecessor function (successor : bool) :=
 isconv_template_split declarations universes (arithmetic_raw_context ind)
  (arithmetic_raw_nat ind) Sort.type1
  (arithmetic_addition_left ind function successor)
  (subtraction_raw_right ind predecessor function successor).

Definition subtraction_equations_check declarations universes ind predecessor function :=
 p_bind (subtraction_equation_check declarations universes ind predecessor function false)
  (fun zero => match zero with
   | Some true => p_bind (subtraction_equation_check declarations universes ind predecessor function true)
       (fun step => p_ret (match step with Some true => Some tt | _ => None end))
   | _ => p_ret None
   end).

Definition arithmetic_validate_subtraction declarations universes valid_sort valid_instance
 ind predecessor function :=
 match template_nat_literal_type declarations ind with
 | None => p_ret None
 | Some _ => direct_bind
   (arithmetic_binary_function_check declarations universes valid_sort valid_instance ind function)
   (fun _ => direct_bind
     (arithmetic_validate_predecessor declarations universes valid_sort valid_instance ind predecessor)
     (fun _ => subtraction_equations_check declarations universes ind predecessor function))
 end.

Definition subtraction_source_right key predecessor function (successor : bool) :=
 if successor then arithmetic_apply key (literal_nat_type key) predecessor (arithmetic_call key function (tRel 1) (tRel 0))
 else tRel 1.

Lemma subtraction_equation_erasure key predecessor function successor :
 trans (subtraction_source_right key predecessor function successor) =
 subtraction_raw_right (mkInd key 0) (trans predecessor) (trans function) successor.
Proof.
 destruct successor; [|reflexivity].
 change (Ast.mkApps (trans predecessor) [trans (arithmetic_call key function (tRel 1) (tRel 0))] =
   Ast.mkApps (trans predecessor) [arithmetic_raw_call (trans function) (Ast.tRel 1) (Ast.tRel 0)]).
 rewrite arithmetic_call_erasure. reflexivity.
Qed.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 {key md} (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md)).

Lemma subtraction_equation_typing predecessor function successor :
 typing Σ [] predecessor (arithmetic_unary_type key) -> typing Σ [] function (arithmetic_binary_type key) ->
 typing Σ (arithmetic_two_context key) (arithmetic_source_left key function successor) (literal_nat_type key) *
 typing Σ (arithmetic_two_context key) (subtraction_source_right key predecessor function successor) (literal_nat_type key).
Proof.
 intros predecessor_typed function_typed.
 pose proof (arithmetic_source_equation_typing wfΣ view found function function_typed successor).1 as left.
 split; [exact left|].
 pose proof (arithmetic_two_context_wf view found) as local.
 destruct successor; cbn [subtraction_source_right].
 - apply (arithmetic_unary_application view found).
   + exact (arithmetic_closed_unary wfΣ _ predecessor predecessor_typed local).
   + apply (arithmetic_call_typing view found).
     * exact (arithmetic_closed_function wfΣ _ function function_typed local).
     * exact (arithmetic_two_first view found).
     * exact (arithmetic_two_second view found).
 - exact (arithmetic_two_first view found).
Qed.

Lemma subtraction_equation_sound predecessor function successor :
 typing Σ [] predecessor (arithmetic_unary_type key) ->
 typing Σ [] function (arithmetic_binary_type key) ->
 subtraction_equation_check declarations (template_universes Σ) (mkInd key 0)
   (trans predecessor) (trans function) successor ↦ Some true ->
 ∥ convSpec0 typing Σ (arithmetic_two_context key)
   (arithmetic_source_left key function successor)
   (subtraction_source_right key predecessor function successor) (literal_nat_type key) ∥.
Proof.
 intros predecessor_typed function_typed observed.
 destruct (subtraction_equation_typing predecessor function successor predecessor_typed function_typed) as [left right].
 pose proof (literal_rule_type_typing _ _ _ view (typing_wf_local left) found) as sorted.
 destruct (isconv_template_split_total wfΣ hInj hHeads hNorm hComparison translated
   (sq left) (sq right) (sq sorted)) as [answer [[defined get] agrees]].
 destruct (arithmetic_equation_erasure key function successor) as [left_erased _].
 unfold subtraction_equation_check in observed.
 rewrite <- (arithmetic_context_erasure key), <- left_erased,
   <- (subtraction_equation_erasure key predecessor function successor) in observed.
 change (isconv_template_split declarations (template_universes Σ)
   (trans_local (arithmetic_two_context key)) (trans (literal_nat_type key)) Sort.type1
   (trans (arithmetic_source_left key function successor))
   (trans (subtraction_source_right key predecessor function successor)) ↦ Some true) in observed.
 destruct observed as [defined' get'].
 assert (same : Some answer = Some true).
 { rewrite <- (get defined), <- (get' defined). reflexivity. }
 injection same as accepted. exact (proj1 agrees accepted).
Qed.

Lemma subtraction_equations_sound predecessor function :
 typing Σ [] predecessor (arithmetic_unary_type key) ->
 typing Σ [] function (arithmetic_binary_type key) ->
 subtraction_equations_check declarations (template_universes Σ) (mkInd key 0)
   (trans predecessor) (trans function) ↦ Some tt ->
 ∥ arithmetic_open_subtraction_equations (Σ := Σ) (key := key) predecessor function ∥.
Proof.
 intros predecessor_typed function_typed observed. unfold subtraction_equations_check in observed.
 destruct (arithmetic_validation_bind_inv _ _ _ observed) as [[zero|] [zero_run next]]; [destruct zero|];
   try (apply arithmetic_validation_return_inv in next; discriminate).
 destruct (arithmetic_validation_bind_inv _ _ _ next) as [[step|] [step_run returned]]; [destruct step|];
   try (apply arithmetic_validation_return_inv in returned; discriminate).
 destruct (subtraction_equation_sound predecessor function false predecessor_typed function_typed zero_run) as [zero].
 destruct (subtraction_equation_sound predecessor function true predecessor_typed function_typed step_run) as [step].
 exact (sq {| arithmetic_open_subtraction_zero := zero;
              arithmetic_open_subtraction_successor := step |}).
Qed.
Lemma subtraction_equation_total predecessor function successor :
 typing Σ [] predecessor (arithmetic_unary_type key) ->
 typing Σ [] function (arithmetic_binary_type key) ->
 exists answer, subtraction_equation_check declarations (template_universes Σ) (mkInd key 0)
  (trans predecessor) (trans function) successor ↦ Some answer.
Proof.
 intros predecessor_typed function_typed.
 destruct (subtraction_equation_typing predecessor function successor predecessor_typed function_typed) as [left right].
 pose proof (literal_rule_type_typing _ _ _ view (typing_wf_local left) found) as sorted.
 destruct (isconv_template_split_total wfΣ hInj hHeads hNorm hComparison translated
  (sq left) (sq right) (sq sorted)) as [answer [execution agrees]].
 exists answer. destruct (arithmetic_equation_erasure key function successor) as [left_erased _].
 unfold subtraction_equation_check.
 rewrite <- (arithmetic_context_erasure key), <- left_erased,
  <- (subtraction_equation_erasure key predecessor function successor).
 exact execution.
Qed.

Lemma subtraction_equations_total predecessor function :
 typing Σ [] predecessor (arithmetic_unary_type key) ->
 typing Σ [] function (arithmetic_binary_type key) ->
 exists result, subtraction_equations_check declarations (template_universes Σ) (mkInd key 0)
  (trans predecessor) (trans function) ↦ result.
Proof.
 intros predecessor_typed function_typed.
 destruct (subtraction_equation_total predecessor function false predecessor_typed function_typed) as [zero zero_run].
 unfold subtraction_equations_check. destruct zero.
 - destruct (subtraction_equation_total predecessor function true predecessor_typed function_typed) as [step step_run].
   exists (if step then Some tt else None).
   eapply hasdef_bind; [exact zero_run|]. cbn.
   eapply hasdef_bind; [exact step_run|]. destruct step; apply hasdef_ret.
 - exists None. eapply hasdef_bind; [exact zero_run|]. apply hasdef_ret.
Qed.

Context (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
 (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u).

Lemma subtraction_function_checked raw :
 arithmetic_binary_function_check declarations (template_universes Σ)
  valid_sort valid_instance (mkInd key 0) raw ↦ Some tt ->
 ∥ ∑ function, typing Σ [] function (arithmetic_binary_type key) * (trans function = raw) ∥.
Proof.
 intros observed.
 destruct (arithmetic_binary_function_check_correct wfΣ hInj hHeads hNorm hComparison
  translated view found valid_sort valid_instance sorts instances raw) as [result [[defined get] sound]].
 destruct observed as [defined' get'].
 assert (same : result = Some tt).
 { rewrite <- (get defined), <- (get' defined). reflexivity. }
 subst result. exact sound.
Qed.

Theorem arithmetic_subtraction_validation_sound raw_predecessor raw_function :
 arithmetic_validate_subtraction declarations (template_universes Σ)
  valid_sort valid_instance (mkInd key 0) raw_predecessor raw_function ↦ Some tt ->
 ∥ ∑ predecessor, ∑ function,
   ((typing Σ [] predecessor (arithmetic_unary_type key) * (trans predecessor = raw_predecessor)) *
    arithmetic_open_predecessor_equations (Σ := Σ) (key := key) predecessor) *
   ((typing Σ [] function (arithmetic_binary_type key) * (trans function = raw_function)) *
    arithmetic_open_subtraction_equations (Σ := Σ) (key := key) predecessor function) ∥.
Proof.
 intros observed. unfold arithmetic_validate_subtraction in observed.
 destruct template_nat_literal_type; [|apply arithmetic_validation_return_inv in observed; discriminate].
 unfold direct_bind in observed.
 destruct (arithmetic_validation_bind_inv _ _ _ observed) as [[checked|] [function_run rest]];
  [|apply arithmetic_validation_return_inv in rest; discriminate].
 destruct checked.
 destruct (subtraction_function_checked raw_function function_run) as [[function [typed erased]]].
 destruct (arithmetic_validation_bind_inv _ _ _ rest) as [[checked|] [predecessor_run equations]];
  [|apply arithmetic_validation_return_inv in equations; discriminate].
 destruct checked.
 destruct (arithmetic_predecessor_validation_sound wfΣ hInj hHeads hNorm hComparison
  translated view found valid_sort valid_instance sorts instances raw_predecessor predecessor_run)
  as [[predecessor [[predecessor_typed predecessor_erased] predecessor_laws]]].
 rewrite <- erased, <- predecessor_erased in equations.
 destruct (subtraction_equations_sound predecessor function predecessor_typed typed equations) as [laws].
 apply sq. exists predecessor. exists function.
 exact (((predecessor_typed,predecessor_erased),predecessor_laws),((typed,erased),laws)).
Qed.
Lemma arithmetic_subtraction_validation_total raw_predecessor raw_function :
 exists result, arithmetic_validate_subtraction declarations (template_universes Σ)
  valid_sort valid_instance (mkInd key 0) raw_predecessor raw_function ↦ result.
Proof.
 destruct (arithmetic_binary_function_check_correct wfΣ hInj hHeads hNorm hComparison
  translated view found valid_sort valid_instance sorts instances raw_function)
  as [[checked|] [function_run sound]].
 - destruct checked. destruct sound as [[function [typed erased]]].
   destruct (arithmetic_predecessor_validation_total wfΣ hInj hHeads hNorm hComparison
    translated view found valid_sort valid_instance sorts instances raw_predecessor)
    as [[checked|] predecessor_run].
   + destruct checked.
     destruct (arithmetic_predecessor_validation_sound wfΣ hInj hHeads hNorm hComparison
      translated view found valid_sort valid_instance sorts instances raw_predecessor predecessor_run)
      as [[predecessor [[predecessor_typed predecessor_erased] laws]]].
     destruct (subtraction_equations_total predecessor function predecessor_typed typed) as [result equations_run].
     exists result. unfold arithmetic_validate_subtraction.
     rewrite (template_nat_literal_type_complete Σ declarations [] (mkInd key 0)
       (NatLit.of_N 0) (literal_nat_type key) translated
       (type_Nat Σ [] key (NatLit.of_N 0) md view localenv_nil found)).
     eapply direct_bind_some; [exact function_run|].
     eapply direct_bind_some; [exact predecessor_run|].
     rewrite <- erased, <- predecessor_erased. exact equations_run.
   + exists None. unfold arithmetic_validate_subtraction.
     destruct template_nat_literal_type; [|apply hasdef_ret].
     eapply direct_bind_some; [exact function_run|]. now apply direct_bind_none.
 - exists None. unfold arithmetic_validate_subtraction.
   destruct template_nat_literal_type; [|apply hasdef_ret]. now apply direct_bind_none.
Qed.
End Correctness.
