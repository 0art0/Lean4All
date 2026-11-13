(* Distributed under the terms of the MIT license. *)
(** Left shift is authorized by its open equations and an independently
    validated multiplication dependency. All checks use the reference runner. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.Common Require NatLit.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree
 PCUICNatLiteralShape PCUICNatLiteralSyntax PCUICNatLiteralTyping
 PCUICNatArithmetic PCUICNatMultiplication PCUICNatShiftLeft.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
 PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.Template Require Import AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateNatLiteralInference.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts
 TemplateDirectCheck TemplateConversionSplitTotality TemplateNatArithmeticValidation
 TemplateNatBinaryFunction TemplateNatMultiplicationValidation.
From Partial Require Import Util Partial.
Local Open Scope type_scope.

Definition shift_left_raw_right ind multiplication function (successor : bool) :=
 if successor then arithmetic_raw_call function
   (arithmetic_raw_call multiplication (Ast.tNat ind (NatLit.of_N 2)) (Ast.tRel 1)) (Ast.tRel 0)
 else Ast.tRel 1.

Definition shift_left_equation_check declarations universes ind multiplication function (successor : bool) :=
 isconv_template_split declarations universes (arithmetic_raw_context ind)
  (arithmetic_raw_nat ind) Sort.type1
  (arithmetic_addition_left ind function successor)
  (shift_left_raw_right ind multiplication function successor).

Definition shift_left_equations_check declarations universes ind multiplication function :=
 p_bind (shift_left_equation_check declarations universes ind multiplication function false)
  (fun zero => match zero with
   | Some true => p_bind (shift_left_equation_check declarations universes ind multiplication function true)
       (fun step => p_ret (match step with Some true => Some tt | _ => None end))
   | _ => p_ret None
   end).

Definition arithmetic_validate_shift_left declarations universes valid_sort valid_instance
 ind addition multiplication function :=
 match template_nat_literal_type declarations ind with
 | None => p_ret None
 | Some _ => direct_bind
   (arithmetic_binary_function_check declarations universes valid_sort valid_instance ind function)
   (fun _ => direct_bind
     (arithmetic_validate_multiplication declarations universes valid_sort valid_instance ind addition multiplication)
     (fun _ => shift_left_equations_check declarations universes ind multiplication function))
 end.

Definition shift_left_source_right key multiplication function (successor : bool) :=
 if successor then arithmetic_call key function
   (arithmetic_call key multiplication (tNat (mkInd key 0) (NatLit.of_N 2)) (tRel 1)) (tRel 0)
 else tRel 1.

Lemma shift_left_equation_erasure key multiplication function successor :
 trans (shift_left_source_right key multiplication function successor) =
 shift_left_raw_right (mkInd key 0) (trans multiplication) (trans function) successor.
Proof.
 destruct successor; unfold shift_left_source_right, shift_left_raw_right;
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

Lemma shift_left_equation_typing multiplication function successor :
 typing Σ [] multiplication (arithmetic_binary_type key) ->
 typing Σ [] function (arithmetic_binary_type key) ->
 typing Σ (arithmetic_two_context key) (arithmetic_source_left key function successor) (literal_nat_type key) *
 typing Σ (arithmetic_two_context key) (shift_left_source_right key multiplication function successor) (literal_nat_type key).
Proof.
 intros multiplication_typed function_typed.
 pose proof (arithmetic_two_context_wf view found) as local.
 pose proof (arithmetic_closed_function wfΣ _ _ function_typed local) as function_local.
 pose proof (arithmetic_closed_function wfΣ _ _ multiplication_typed local) as multiplication_local.
 pose proof (arithmetic_two_first view found) as first.
 pose proof (arithmetic_two_second view found) as second.
 split.
 - exact (arithmetic_source_equation_typing wfΣ view found function function_typed successor).1.
 - destruct successor; cbn [shift_left_source_right].
   + eapply (arithmetic_call_typing (md := md) view found); [exact function_local| |exact second].
     eapply (arithmetic_call_typing (md := md) view found);
       [exact multiplication_local|now apply type_Nat with (view := view)|exact first].
   + exact first.
Qed.

Lemma shift_left_equation_sound multiplication function successor :
 typing Σ [] multiplication (arithmetic_binary_type key) ->
 typing Σ [] function (arithmetic_binary_type key) ->
 shift_left_equation_check declarations (template_universes Σ) (mkInd key 0)
   (trans multiplication) (trans function) successor ↦ Some true ->
 ∥ convSpec0 typing Σ (arithmetic_two_context key)
   (arithmetic_source_left key function successor)
   (shift_left_source_right key multiplication function successor) (literal_nat_type key) ∥.
Proof.
 intros multiplication_typed function_typed observed.
 destruct (shift_left_equation_typing multiplication function successor multiplication_typed function_typed) as [left right].
 pose proof (literal_rule_type_typing _ _ _ view (typing_wf_local left) found) as sorted.
 destruct (isconv_template_split_total wfΣ hInj hHeads hNorm hComparison translated
   (sq left) (sq right) (sq sorted)) as [answer [[defined get] agrees]].
 destruct (arithmetic_equation_erasure key function successor) as [left_erased _].
 unfold shift_left_equation_check in observed.
 rewrite <- (arithmetic_context_erasure key), <- left_erased,
   <- (shift_left_equation_erasure key multiplication function successor) in observed.
 change (isconv_template_split declarations (template_universes Σ)
   (trans_local (arithmetic_two_context key)) (trans (literal_nat_type key)) Sort.type1
   (trans (arithmetic_source_left key function successor))
   (trans (shift_left_source_right key multiplication function successor)) ↦ Some true) in observed.
 destruct observed as [defined' get'].
 assert (same : Some answer = Some true).
 { rewrite <- (get defined), <- (get' defined). reflexivity. }
 injection same as accepted. exact (proj1 agrees accepted).
Qed.

Lemma shift_left_equations_sound multiplication function :
 typing Σ [] multiplication (arithmetic_binary_type key) ->
 typing Σ [] function (arithmetic_binary_type key) ->
 shift_left_equations_check declarations (template_universes Σ) (mkInd key 0)
   (trans multiplication) (trans function) ↦ Some tt ->
 ∥ arithmetic_open_shift_left_equations (Σ := Σ) (key := key) multiplication function ∥.
Proof.
 intros multiplication_typed function_typed observed. unfold shift_left_equations_check in observed.
 destruct (arithmetic_validation_bind_inv _ _ _ observed) as [[zero|] [zero_run next]]; [destruct zero|];
   try (apply arithmetic_validation_return_inv in next; discriminate).
 destruct (arithmetic_validation_bind_inv _ _ _ next) as [[step|] [step_run returned]]; [destruct step|];
   try (apply arithmetic_validation_return_inv in returned; discriminate).
 destruct (shift_left_equation_sound multiplication function false multiplication_typed function_typed zero_run) as [zero].
 destruct (shift_left_equation_sound multiplication function true multiplication_typed function_typed step_run) as [step].
 exact (sq {| arithmetic_open_shift_left_zero := zero;
              arithmetic_open_shift_left_successor := step |}).
Qed.
Lemma shift_left_equation_total multiplication function successor :
 typing Σ [] multiplication (arithmetic_binary_type key) ->
 typing Σ [] function (arithmetic_binary_type key) ->
 exists answer, shift_left_equation_check declarations (template_universes Σ) (mkInd key 0)
  (trans multiplication) (trans function) successor ↦ Some answer.
Proof.
 intros multiplication_typed function_typed.
 destruct (shift_left_equation_typing multiplication function successor multiplication_typed function_typed) as [left right].
 pose proof (literal_rule_type_typing _ _ _ view (typing_wf_local left) found) as sorted.
 destruct (isconv_template_split_total wfΣ hInj hHeads hNorm hComparison translated
  (sq left) (sq right) (sq sorted)) as [answer [execution agrees]].
 exists answer. destruct (arithmetic_equation_erasure key function successor) as [left_erased _].
 unfold shift_left_equation_check.
 rewrite <- (arithmetic_context_erasure key), <- left_erased,
  <- (shift_left_equation_erasure key multiplication function successor).
 exact execution.
Qed.

Lemma shift_left_equations_total multiplication function :
 typing Σ [] multiplication (arithmetic_binary_type key) ->
 typing Σ [] function (arithmetic_binary_type key) ->
 exists result, shift_left_equations_check declarations (template_universes Σ) (mkInd key 0)
  (trans multiplication) (trans function) ↦ result.
Proof.
 intros multiplication_typed function_typed.
 destruct (shift_left_equation_total multiplication function false multiplication_typed function_typed) as [zero zero_run].
 unfold shift_left_equations_check. destruct zero.
 - destruct (shift_left_equation_total multiplication function true multiplication_typed function_typed) as [step step_run].
   exists (if step then Some tt else None).
   eapply hasdef_bind; [exact zero_run|]. cbn.
   eapply hasdef_bind; [exact step_run|]. destruct step; apply hasdef_ret.
 - exists None. eapply hasdef_bind; [exact zero_run|]. apply hasdef_ret.
Qed.

Context (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
 (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u).

Theorem arithmetic_shift_left_validation_sound raw_addition raw_multiplication raw_function :
 arithmetic_validate_shift_left declarations (template_universes Σ)
  valid_sort valid_instance (mkInd key 0) raw_addition raw_multiplication raw_function ↦ Some tt ->
 ∥ ∑ addition, ∑ multiplication, ∑ function,
  (((typing Σ [] addition (arithmetic_binary_type key) * (trans addition = raw_addition)) *
    arithmetic_open_addition_equations (Σ := Σ) (key := key) addition) *
   ((typing Σ [] multiplication (arithmetic_binary_type key) * (trans multiplication = raw_multiplication)) *
    arithmetic_open_multiplication_equations (Σ := Σ) (key := key) addition multiplication)) *
   ((typing Σ [] function (arithmetic_binary_type key) * (trans function = raw_function)) *
    arithmetic_open_shift_left_equations (Σ := Σ) (key := key) multiplication function) ∥.
Proof.
 intros observed. unfold arithmetic_validate_shift_left in observed.
 destruct template_nat_literal_type; [|apply arithmetic_validation_return_inv in observed; discriminate].
 unfold direct_bind in observed.
 destruct (arithmetic_validation_bind_inv _ _ _ observed) as [[checked|] [function_run rest]];
  [|apply arithmetic_validation_return_inv in rest; discriminate].
 destruct checked.
 destruct (multiplication_function_checked wfΣ hInj hHeads hNorm hComparison
  translated view found valid_sort valid_instance sorts instances raw_function function_run)
  as [[function [typed erased]]].
 destruct (arithmetic_validation_bind_inv _ _ _ rest) as [[checked|] [multiplication_run equations]];
  [|apply arithmetic_validation_return_inv in equations; discriminate].
 destruct checked.
 destruct (arithmetic_multiplication_validation_sound wfΣ hInj hHeads hNorm hComparison
  translated view found valid_sort valid_instance sorts instances raw_addition raw_multiplication multiplication_run)
  as [[addition [multiplication [[[addition_typed addition_erased] addition_laws]
     [[multiplication_typed multiplication_erased] multiplication_laws]]]]].
 rewrite <- erased, <- multiplication_erased in equations.
 destruct (shift_left_equations_sound multiplication function multiplication_typed typed equations) as [laws].
 apply sq. exists addition. exists multiplication. exists function.
 exact ((((addition_typed,addition_erased),addition_laws),
    ((multiplication_typed,multiplication_erased),multiplication_laws)),((typed,erased),laws)).
Qed.

Lemma arithmetic_shift_left_validation_total raw_addition raw_multiplication raw_function :
 exists result, arithmetic_validate_shift_left declarations (template_universes Σ)
  valid_sort valid_instance (mkInd key 0) raw_addition raw_multiplication raw_function ↦ result.
Proof.
 destruct (arithmetic_binary_function_check_correct wfΣ hInj hHeads hNorm hComparison
  translated view found valid_sort valid_instance sorts instances raw_function)
  as [[checked|] [function_run sound]].
 - destruct checked. destruct sound as [[function [typed erased]]].
   destruct (arithmetic_multiplication_validation_total wfΣ hInj hHeads hNorm hComparison
    translated view found valid_sort valid_instance sorts instances raw_addition raw_multiplication)
    as [[checked|] multiplication_run].
   + destruct checked.
     destruct (arithmetic_multiplication_validation_sound wfΣ hInj hHeads hNorm hComparison
      translated view found valid_sort valid_instance sorts instances raw_addition raw_multiplication multiplication_run)
      as [[addition [multiplication [addition_data [[multiplication_typed multiplication_erased] laws]]]]].
     destruct (shift_left_equations_total multiplication function multiplication_typed typed) as [result equations_run].
     exists result. unfold arithmetic_validate_shift_left.
     rewrite (template_nat_literal_type_complete Σ declarations [] (mkInd key 0)
       (NatLit.of_N 0) (literal_nat_type key) translated
       (type_Nat Σ [] key (NatLit.of_N 0) md view localenv_nil found)).
     eapply direct_bind_some; [exact function_run|].
     eapply direct_bind_some; [exact multiplication_run|].
     rewrite <- erased, <- multiplication_erased. exact equations_run.
   + exists None. unfold arithmetic_validate_shift_left.
     destruct template_nat_literal_type; [|apply hasdef_ret].
     eapply direct_bind_some; [exact function_run|]. now apply direct_bind_none.
 - exists None. unfold arithmetic_validate_shift_left.
   destruct template_nat_literal_type; [|apply hasdef_ret]. now apply direct_bind_none.
Qed.
End Correctness.
