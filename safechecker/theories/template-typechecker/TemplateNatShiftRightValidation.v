(* Distributed under the terms of the MIT license. *)
(** ShiftRight is authorized by its open equations and an independently
    validated division dependency. All checks use the reference runner. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.Common Require NatLit.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree
 PCUICNatLiteralShape PCUICNatLiteralSyntax PCUICNatLiteralTyping
 PCUICNatArithmetic PCUICNatMultiplication PCUICNatShiftRight.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
 PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.Template Require Import AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateNatLiteralInference.
From MetaRocq.SafeChecker Require Import TemplateNatWorkerBinaryFunction TemplateConversion TemplateConversionTwoContexts
 TemplateDirectCheck TemplateConversionSplitTotality TemplateNatArithmeticValidation
 TemplateNatBinaryFunction TemplateNatMultiplicationValidation TemplateNatWorkerCandidates TemplateNatWorkerEntryResult TemplateNatWorkerEntryRegistration.
From Partial Require Import Util Partial.
Local Open Scope type_scope.

Definition shift_right_raw_right ind division function (successor : bool) :=
 if successor then
  arithmetic_raw_call division
   (arithmetic_raw_call function (Ast.tRel 1) (Ast.tRel 0)) (Ast.tNat ind (NatLit.of_N 2))
 else Ast.tRel 1.

Definition shift_right_equation_check declarations universes ind division function (successor : bool) :=
 isconv_template_split declarations universes (arithmetic_raw_context ind)
  (arithmetic_raw_nat ind) Sort.type1
  (arithmetic_addition_left ind function successor)
  (shift_right_raw_right ind division function successor).

Definition shift_right_equations_check declarations universes ind division function :=
 p_bind (shift_right_equation_check declarations universes ind division function false)
  (fun zero => match zero with
   | Some true => p_bind (shift_right_equation_check declarations universes ind division function true)
       (fun step => p_ret (match step with Some true => Some tt | _ => None end))
   | _ => p_ret None
   end).

Definition arithmetic_validate_shift_right declarations universes valid_sort valid_instance
 ind boolean division function :=
 direct_bind (arithmetic_worker_entry_check declarations universes valid_sort valid_instance ind boolean
  (arithmetic_worker_entry_candidate_in declarations ind boolean division true)) (fun _ =>
 direct_bind (arithmetic_worker_binary_function_check declarations universes valid_sort valid_instance ind function)
  (fun _ => shift_right_equations_check declarations universes ind division function)).

Definition shift_right_source_right key division function (successor : bool) :=
 if successor then
  arithmetic_call key division (arithmetic_call key function (tRel 1) (tRel 0)) (tNat (mkInd key 0) (NatLit.of_N 2))
 else tRel 1.

Lemma shift_right_equation_erasure key division function successor :
 trans (shift_right_source_right key division function successor) =
 shift_right_raw_right (mkInd key 0) (trans division) (trans function) successor.
Proof.
 destruct successor; unfold shift_right_source_right, shift_right_raw_right;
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

Lemma shift_right_equation_typing division function successor :
 typing Σ [] division (arithmetic_binary_type key) ->
 typing Σ [] function (arithmetic_binary_type key) ->
 typing Σ (arithmetic_two_context key) (arithmetic_source_left key function successor) (literal_nat_type key) *
 typing Σ (arithmetic_two_context key) (shift_right_source_right key division function successor) (literal_nat_type key).
Proof.
 intros division_typed function_typed.
 pose proof (arithmetic_two_context_wf view found) as local.
 pose proof (arithmetic_closed_function wfΣ _ _ function_typed local) as function_local.
 pose proof (arithmetic_closed_function wfΣ _ _ division_typed local) as division_local.
 pose proof (arithmetic_two_first view found) as first.
 pose proof (arithmetic_two_second view found) as second.
 split.
 - exact (arithmetic_source_equation_typing wfΣ view found function function_typed successor).1.
 - destruct successor; cbn [shift_right_source_right].
   + eapply (arithmetic_call_typing (md := md) view found); [exact division_local| |now apply type_Nat with (view := view)].
     eapply (arithmetic_call_typing (md := md) view found); eassumption.
   + exact first.
Qed.

Lemma shift_right_equation_sound division function successor :
 typing Σ [] division (arithmetic_binary_type key) ->
 typing Σ [] function (arithmetic_binary_type key) ->
 shift_right_equation_check declarations (template_universes Σ) (mkInd key 0)
   (trans division) (trans function) successor ↦ Some true ->
 ∥ convSpec0 typing Σ (arithmetic_two_context key)
   (arithmetic_source_left key function successor)
   (shift_right_source_right key division function successor) (literal_nat_type key) ∥.
Proof.
 intros division_typed function_typed observed.
 destruct (shift_right_equation_typing division function successor division_typed function_typed) as [left right].
 pose proof (literal_rule_type_typing _ _ _ view (typing_wf_local left) found) as sorted.
 destruct (isconv_template_split_total wfΣ hInj hHeads hNorm hComparison translated
   (sq left) (sq right) (sq sorted)) as [answer [[defined get] agrees]].
 destruct (arithmetic_equation_erasure key function successor) as [left_erased _].
 unfold shift_right_equation_check in observed.
 rewrite <- (arithmetic_context_erasure key), <- left_erased,
   <- (shift_right_equation_erasure key division function successor) in observed.
 change (isconv_template_split declarations (template_universes Σ)
   (trans_local (arithmetic_two_context key)) (trans (literal_nat_type key)) Sort.type1
   (trans (arithmetic_source_left key function successor))
   (trans (shift_right_source_right key division function successor)) ↦ Some true) in observed.
 destruct observed as [defined' get'].
 assert (same : Some answer = Some true).
 { rewrite <- (get defined), <- (get' defined). reflexivity. }
 injection same as accepted. exact (proj1 agrees accepted).
Qed.

Lemma shift_right_equations_sound division function :
 typing Σ [] division (arithmetic_binary_type key) ->
 typing Σ [] function (arithmetic_binary_type key) ->
 shift_right_equations_check declarations (template_universes Σ) (mkInd key 0)
   (trans division) (trans function) ↦ Some tt ->
 ∥ arithmetic_open_shift_right_equations (Σ := Σ) (key := key) division function ∥.
Proof.
 intros division_typed function_typed observed. unfold shift_right_equations_check in observed.
 destruct (arithmetic_validation_bind_inv _ _ _ observed) as [[zero|] [zero_run next]]; [destruct zero|];
   try (apply arithmetic_validation_return_inv in next; discriminate).
 destruct (arithmetic_validation_bind_inv _ _ _ next) as [[step|] [step_run returned]]; [destruct step|];
   try (apply arithmetic_validation_return_inv in returned; discriminate).
 destruct (shift_right_equation_sound division function false division_typed function_typed zero_run) as [zero].
 destruct (shift_right_equation_sound division function true division_typed function_typed step_run) as [step].
 exact (sq {| arithmetic_open_shift_right_zero := zero;
              arithmetic_open_shift_right_successor := step |}).
Qed.
Lemma shift_right_equation_total division function successor :
 typing Σ [] division (arithmetic_binary_type key) ->
 typing Σ [] function (arithmetic_binary_type key) ->
 exists answer, shift_right_equation_check declarations (template_universes Σ) (mkInd key 0)
  (trans division) (trans function) successor ↦ Some answer.
Proof.
 intros division_typed function_typed.
 destruct (shift_right_equation_typing division function successor division_typed function_typed) as [left right].
 pose proof (literal_rule_type_typing _ _ _ view (typing_wf_local left) found) as sorted.
 destruct (isconv_template_split_total wfΣ hInj hHeads hNorm hComparison translated
  (sq left) (sq right) (sq sorted)) as [answer [execution agrees]].
 exists answer. destruct (arithmetic_equation_erasure key function successor) as [left_erased _].
 unfold shift_right_equation_check.
 rewrite <- (arithmetic_context_erasure key), <- left_erased,
  <- (shift_right_equation_erasure key division function successor).
 exact execution.
Qed.

Lemma shift_right_equations_total division function :
 typing Σ [] division (arithmetic_binary_type key) ->
 typing Σ [] function (arithmetic_binary_type key) ->
 exists result, shift_right_equations_check declarations (template_universes Σ) (mkInd key 0)
  (trans division) (trans function) ↦ result.
Proof.
 intros division_typed function_typed.
 destruct (shift_right_equation_total division function false division_typed function_typed) as [zero zero_run].
 unfold shift_right_equations_check. destruct zero.
 - destruct (shift_right_equation_total division function true division_typed function_typed) as [step step_run].
   exists (if step then Some tt else None).
   eapply hasdef_bind; [exact zero_run|]. cbn.
   eapply hasdef_bind; [exact step_run|]. destruct step; apply hasdef_ret.
 - exists None. eapply hasdef_bind; [exact zero_run|]. apply hasdef_ret.
Qed.

Context {boolean bmd} (bview : literal_block_view LiteralBool boolean bmd)
 (bfound : lookup_env Σ.1 boolean = Some (InductiveDecl bmd))
 (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
 (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u).
Theorem arithmetic_shift_right_validation_sound raw_division raw_function :
 arithmetic_validate_shift_right declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) (mkInd boolean 0) raw_division raw_function ↦ Some tt ->
 ∥ ∑ certificate : arithmetic_worker_entry_certificate Σ key boolean
     (arithmetic_worker_entry_candidate_in declarations (mkInd key 0) (mkInd boolean 0) raw_division true),
    ∑ function, (typing Σ [] function (arithmetic_binary_type key) * (trans function = raw_function)) *
      arithmetic_open_shift_right_equations (Σ := Σ) (key := key)
        (entry_source_function _ _ _ _ certificate) function ∥.
Proof.
 unfold arithmetic_validate_shift_right,direct_bind;intros executed.
 destruct (arithmetic_validation_bind_inv _ _ _ executed) as [[ok|] [entered rest]];
   [destruct ok|apply arithmetic_validation_return_inv in rest;discriminate].
 destruct (arithmetic_worker_entry_check_sound wfΣ hInj hHeads hNorm hComparison translated
   view found bview bfound valid_sort valid_instance sorts instances _ entered) as [certificate].
 destruct (arithmetic_validation_bind_inv _ _ _ rest) as [[ok|] [checked equations_run]];
   [destruct ok|apply arithmetic_validation_return_inv in equations_run;discriminate].
 destruct (arithmetic_worker_binary_function_check_correct wfΣ hInj hHeads hNorm hComparison translated
   view found valid_sort valid_instance sorts instances raw_function)
   as [result [execution accepted]].
 assert (same : result = Some tt) by now apply (direct_hasdef_unique _ _ _ execution checked).
 subst result;destruct accepted as [[function [typed erased]]].
 pose proof (entry_function_erased _ _ _ _ certificate) as division_erased.
 change (trans (entry_source_function _ _ _ _ certificate) = raw_division) in division_erased.
 rewrite <-erased, <-division_erased in equations_run.
 change (shift_right_equations_check declarations (template_universes Σ) (mkInd key 0)
    (trans (entry_source_function _ _ _ _ certificate)) (trans function) ↦ Some tt) in equations_run.
 destruct (shift_right_equations_sound _ _ (entry_function_typed _ _ _ _ certificate) typed equations_run) as [equations].
 apply sq;exists certificate;exists function;exact ((typed,erased),equations).
Qed.
Lemma arithmetic_shift_right_validation_total raw_division raw_function :
 exists result,arithmetic_validate_shift_right declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) (mkInd boolean 0) raw_division raw_function ↦ result.
Proof.
 destruct (arithmetic_worker_entry_check_total wfΣ hInj hHeads hNorm hComparison translated
   view found bview bfound valid_sort valid_instance sorts instances
   (arithmetic_worker_entry_candidate_in declarations (mkInd key 0) (mkInd boolean 0) raw_division true))
   as [[ok|] entered].
 2:{ exists None;unfold arithmetic_validate_shift_right;now apply direct_bind_none. }
 destruct ok.
 destruct (arithmetic_worker_entry_check_sound wfΣ hInj hHeads hNorm hComparison translated
   view found bview bfound valid_sort valid_instance sorts instances _ entered) as [certificate].
 destruct (arithmetic_worker_binary_function_check_correct wfΣ hInj hHeads hNorm hComparison translated
   view found valid_sort valid_instance sorts instances raw_function)
   as [[ok|] [checked accepted]].
 2:{ exists None;unfold arithmetic_validate_shift_right;eapply direct_bind_some;[exact entered|now apply direct_bind_none]. }
 destruct ok;destruct accepted as [[function [typed erased]]].
 destruct (shift_right_equations_total _ _ (entry_function_typed _ _ _ _ certificate) typed) as [result equations].
 exists result;unfold arithmetic_validate_shift_right;eapply direct_bind_some;[exact entered|];
 eapply direct_bind_some;[exact checked|].
 change (shift_right_equations_check declarations (template_universes Σ) (mkInd key 0)
   (entry_function (arithmetic_worker_entry_candidate_in declarations (mkInd key 0) (mkInd boolean 0) raw_division true)) raw_function ↦ result).
 rewrite <-erased, <-(entry_function_erased _ _ _ _ certificate);exact equations.
Qed.
End Correctness.
