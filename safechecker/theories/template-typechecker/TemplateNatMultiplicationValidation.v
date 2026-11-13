(* Distributed under the terms of the MIT license. *)
(** Multiplication is authorized by its open equations and an independently
    validated addition dependency. All checks use the reference runner. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.Common Require NatLit.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree
 PCUICNatLiteralShape PCUICNatLiteralSyntax PCUICNatLiteralTyping
 PCUICNatArithmetic PCUICNatMultiplication.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
 PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.Template Require Import AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateNatLiteralInference.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts
 TemplateDirectCheck TemplateConversionSplitTotality TemplateNatArithmeticValidation
 TemplateNatBinaryFunction.
From Partial Require Import Util Partial.
Local Open Scope type_scope.

Definition multiplication_raw_right ind addition function (successor : bool) :=
 if successor then
  arithmetic_raw_call addition
   (arithmetic_raw_call function (Ast.tRel 1) (Ast.tRel 0)) (Ast.tRel 1)
 else Ast.tNat ind (NatLit.of_N 0).

Definition multiplication_equation_check declarations universes ind addition function (successor : bool) :=
 isconv_template_split declarations universes (arithmetic_raw_context ind)
  (arithmetic_raw_nat ind) Sort.type1
  (arithmetic_addition_left ind function successor)
  (multiplication_raw_right ind addition function successor).

Definition multiplication_equations_check declarations universes ind addition function :=
 p_bind (multiplication_equation_check declarations universes ind addition function false)
  (fun zero => match zero with
   | Some true => p_bind (multiplication_equation_check declarations universes ind addition function true)
       (fun step => p_ret (match step with Some true => Some tt | _ => None end))
   | _ => p_ret None
   end).

Definition arithmetic_validate_multiplication declarations universes valid_sort valid_instance
 ind addition function :=
 match template_nat_literal_type declarations ind with
 | None => p_ret None
 | Some _ => direct_bind
   (arithmetic_binary_function_check declarations universes valid_sort valid_instance ind function)
   (fun _ => direct_bind
     (arithmetic_validate_addition_term declarations universes valid_sort valid_instance ind addition)
     (fun _ => multiplication_equations_check declarations universes ind addition function))
 end.

Definition multiplication_source_right key addition function (successor : bool) :=
 if successor then
  arithmetic_call key addition (arithmetic_call key function (tRel 1) (tRel 0)) (tRel 1)
 else tNat (mkInd key 0) (NatLit.of_N 0).

Lemma multiplication_equation_erasure key addition function successor :
 trans (multiplication_source_right key addition function successor) =
 multiplication_raw_right (mkInd key 0) (trans addition) (trans function) successor.
Proof.
 destruct successor; unfold multiplication_source_right, multiplication_raw_right;
   [rewrite !arithmetic_call_erasure; reflexivity|reflexivity].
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

Lemma multiplication_equation_typing addition function successor :
 typing Σ [] addition (arithmetic_binary_type key) ->
 typing Σ [] function (arithmetic_binary_type key) ->
 typing Σ (arithmetic_two_context key) (arithmetic_source_left key function successor) (literal_nat_type key) *
 typing Σ (arithmetic_two_context key) (multiplication_source_right key addition function successor) (literal_nat_type key).
Proof.
 intros addition_typed function_typed.
 pose proof (arithmetic_two_context_wf view found) as local.
 pose proof (arithmetic_closed_function wfΣ _ _ function_typed local) as function_local.
 pose proof (arithmetic_closed_function wfΣ _ _ addition_typed local) as addition_local.
 pose proof (arithmetic_two_first view found) as first.
 pose proof (arithmetic_two_second view found) as second.
 split.
 - exact (arithmetic_source_equation_typing wfΣ view found function function_typed successor).1.
 - destruct successor; cbn [multiplication_source_right].
   + eapply (arithmetic_call_typing (md := md) view found); [exact addition_local| |exact first].
     eapply (arithmetic_call_typing (md := md) view found); eassumption.
   + now apply type_Nat with (view := view).
Qed.

Lemma multiplication_equation_sound addition function successor :
 typing Σ [] addition (arithmetic_binary_type key) ->
 typing Σ [] function (arithmetic_binary_type key) ->
 multiplication_equation_check declarations (template_universes Σ) (mkInd key 0)
   (trans addition) (trans function) successor ↦ Some true ->
 ∥ convSpec0 typing Σ (arithmetic_two_context key)
   (arithmetic_source_left key function successor)
   (multiplication_source_right key addition function successor) (literal_nat_type key) ∥.
Proof.
 intros addition_typed function_typed observed.
 destruct (multiplication_equation_typing addition function successor addition_typed function_typed) as [left right].
 pose proof (literal_rule_type_typing _ _ _ view (typing_wf_local left) found) as sorted.
 destruct (isconv_template_split_total wfΣ hInj hHeads hNorm hComparison translated
   (sq left) (sq right) (sq sorted)) as [answer [[defined get] agrees]].
 destruct (arithmetic_equation_erasure key function successor) as [left_erased _].
 unfold multiplication_equation_check in observed.
 rewrite <- (arithmetic_context_erasure key), <- left_erased,
   <- (multiplication_equation_erasure key addition function successor) in observed.
 change (isconv_template_split declarations (template_universes Σ)
   (trans_local (arithmetic_two_context key)) (trans (literal_nat_type key)) Sort.type1
   (trans (arithmetic_source_left key function successor))
   (trans (multiplication_source_right key addition function successor)) ↦ Some true) in observed.
 destruct observed as [defined' get'].
 assert (same : Some answer = Some true).
 { rewrite <- (get defined), <- (get' defined). reflexivity. }
 injection same as accepted. exact (proj1 agrees accepted).
Qed.

Lemma multiplication_equations_sound addition function :
 typing Σ [] addition (arithmetic_binary_type key) ->
 typing Σ [] function (arithmetic_binary_type key) ->
 multiplication_equations_check declarations (template_universes Σ) (mkInd key 0)
   (trans addition) (trans function) ↦ Some tt ->
 ∥ arithmetic_open_multiplication_equations (Σ := Σ) (key := key) addition function ∥.
Proof.
 intros addition_typed function_typed observed. unfold multiplication_equations_check in observed.
 destruct (arithmetic_validation_bind_inv _ _ _ observed) as [[zero|] [zero_run next]]; [destruct zero|];
   try (apply arithmetic_validation_return_inv in next; discriminate).
 destruct (arithmetic_validation_bind_inv _ _ _ next) as [[step|] [step_run returned]]; [destruct step|];
   try (apply arithmetic_validation_return_inv in returned; discriminate).
 destruct (multiplication_equation_sound addition function false addition_typed function_typed zero_run) as [zero].
 destruct (multiplication_equation_sound addition function true addition_typed function_typed step_run) as [step].
 exact (sq {| arithmetic_open_multiplication_zero := zero;
              arithmetic_open_multiplication_successor := step |}).
Qed.
Lemma multiplication_equation_total addition function successor :
 typing Σ [] addition (arithmetic_binary_type key) ->
 typing Σ [] function (arithmetic_binary_type key) ->
 exists answer, multiplication_equation_check declarations (template_universes Σ) (mkInd key 0)
  (trans addition) (trans function) successor ↦ Some answer.
Proof.
 intros addition_typed function_typed.
 destruct (multiplication_equation_typing addition function successor addition_typed function_typed) as [left right].
 pose proof (literal_rule_type_typing _ _ _ view (typing_wf_local left) found) as sorted.
 destruct (isconv_template_split_total wfΣ hInj hHeads hNorm hComparison translated
  (sq left) (sq right) (sq sorted)) as [answer [execution agrees]].
 exists answer. destruct (arithmetic_equation_erasure key function successor) as [left_erased _].
 unfold multiplication_equation_check.
 rewrite <- (arithmetic_context_erasure key), <- left_erased,
  <- (multiplication_equation_erasure key addition function successor).
 exact execution.
Qed.

Lemma multiplication_equations_total addition function :
 typing Σ [] addition (arithmetic_binary_type key) ->
 typing Σ [] function (arithmetic_binary_type key) ->
 exists result, multiplication_equations_check declarations (template_universes Σ) (mkInd key 0)
  (trans addition) (trans function) ↦ result.
Proof.
 intros addition_typed function_typed.
 destruct (multiplication_equation_total addition function false addition_typed function_typed) as [zero zero_run].
 unfold multiplication_equations_check. destruct zero.
 - destruct (multiplication_equation_total addition function true addition_typed function_typed) as [step step_run].
   exists (if step then Some tt else None).
   eapply hasdef_bind; [exact zero_run|]. cbn.
   eapply hasdef_bind; [exact step_run|]. destruct step; apply hasdef_ret.
 - exists None. eapply hasdef_bind; [exact zero_run|]. apply hasdef_ret.
Qed.

Context (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
 (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u).

Lemma multiplication_function_checked raw :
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

Theorem arithmetic_multiplication_validation_sound raw_addition raw_function :
 arithmetic_validate_multiplication declarations (template_universes Σ)
  valid_sort valid_instance (mkInd key 0) raw_addition raw_function ↦ Some tt ->
 ∥ ∑ addition, ∑ function,
   ((typing Σ [] addition (arithmetic_binary_type key) * (trans addition = raw_addition)) *
    arithmetic_open_addition_equations (Σ := Σ) (key := key) addition) *
   ((typing Σ [] function (arithmetic_binary_type key) * (trans function = raw_function)) *
    arithmetic_open_multiplication_equations (Σ := Σ) (key := key) addition function) ∥.
Proof.
 intros observed. unfold arithmetic_validate_multiplication in observed.
 destruct template_nat_literal_type; [|apply arithmetic_validation_return_inv in observed; discriminate].
 unfold direct_bind in observed.
 destruct (arithmetic_validation_bind_inv _ _ _ observed) as [[checked|] [function_run rest]];
  [|apply arithmetic_validation_return_inv in rest; discriminate].
 destruct checked.
 destruct (multiplication_function_checked raw_function function_run) as [[function [typed erased]]].
 destruct (arithmetic_validation_bind_inv _ _ _ rest) as [[checked|] [addition_run equations]];
  [|apply arithmetic_validation_return_inv in equations; discriminate].
 destruct checked.
 destruct (arithmetic_full_addition_validation_sound wfΣ hInj hHeads hNorm hComparison
  translated view found valid_sort valid_instance sorts instances raw_addition addition_run)
  as [[addition [[addition_typed addition_erased] addition_laws]]].
 rewrite <- erased, <- addition_erased in equations.
 destruct (multiplication_equations_sound addition function addition_typed typed equations) as [laws].
 apply sq. exists addition. exists function.
 exact (((addition_typed,addition_erased),addition_laws),((typed,erased),laws)).
Qed.
Lemma arithmetic_multiplication_validation_total raw_addition raw_function :
 exists result, arithmetic_validate_multiplication declarations (template_universes Σ)
  valid_sort valid_instance (mkInd key 0) raw_addition raw_function ↦ result.
Proof.
 destruct (arithmetic_binary_function_check_correct wfΣ hInj hHeads hNorm hComparison
  translated view found valid_sort valid_instance sorts instances raw_function)
  as [[checked|] [function_run sound]].
 - destruct checked. destruct sound as [[function [typed erased]]].
   destruct (arithmetic_full_addition_validation_total wfΣ hInj hHeads hNorm hComparison
    translated view found valid_sort valid_instance sorts instances raw_addition)
    as [[checked|] addition_run].
   + destruct checked.
     destruct (arithmetic_full_addition_validation_sound wfΣ hInj hHeads hNorm hComparison
      translated view found valid_sort valid_instance sorts instances raw_addition addition_run)
      as [[addition [[addition_typed addition_erased] laws]]].
     destruct (multiplication_equations_total addition function addition_typed typed) as [result equations_run].
     exists result. unfold arithmetic_validate_multiplication.
     rewrite (template_nat_literal_type_complete Σ declarations [] (mkInd key 0)
       (NatLit.of_N 0) (literal_nat_type key) translated
       (type_Nat Σ [] key (NatLit.of_N 0) md view localenv_nil found)).
     eapply direct_bind_some; [exact function_run|].
     eapply direct_bind_some; [exact addition_run|].
     rewrite <- erased, <- addition_erased. exact equations_run.
   + exists None. unfold arithmetic_validate_multiplication.
     destruct template_nat_literal_type; [|apply hasdef_ret].
     eapply direct_bind_some; [exact function_run|]. now apply direct_bind_none.
 - exists None. unfold arithmetic_validate_multiplication.
   destruct template_nat_literal_type; [|apply hasdef_ret]. now apply direct_bind_none.
Qed.
End Correctness.
