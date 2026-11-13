(* Distributed under the terms of the MIT license. *)
(** Certify an actual bitwise recomposition frame through its four Boolean boundaries. *)
From Stdlib Require Import NArith.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.Common Require NatLit.
From MetaRocq.Common Require Import NatArithmeticBits.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree
 PCUICNatArithmetic PCUICNatBoolean PCUICNatBooleanArgument PCUICNatTwoBooleanArguments PCUICNatLiteralShape PCUICNatLiteralSyntax
 PCUICNatLiteralTyping PCUICWeakeningTyp PCUICClosedTyp PCUICLiftSubst PCUICSubslet PCUICSubstCongr PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateDirectCheck TemplateConversionFoundations
 TemplateDirectConversionModel TemplateConversionEnvironmentModel TemplateNatArithmeticValidation
 TemplateNatEagerValidation TemplateNatBooleanValidation TemplateNatBooleanFrameValidation TemplateNatWorkerEquation
 TemplateNatWorkerConversion TemplateNatWorkerPoint TemplateNatUnaryFunction TemplateNatGcdWorkerRegistration.
From Partial Require Import Util Partial.
Local Open Scope type_scope.

Definition arithmetic_raw_nat_two_boolean_type ind boolean :=
 Ast.tProd arithmetic_raw_binder (Ast.tInd ind [])
  (Ast.tProd arithmetic_raw_binder (Ast.tInd boolean [])
   (Ast.tProd arithmetic_raw_binder (Ast.tInd boolean []) (Ast.tInd ind []))).
Definition arithmetic_nat_two_boolean_function_check declarations universes valid_sort valid_instance ind boolean function :=
 direct_check declarations universes []
  (arithmetic_frame_infer declarations universes valid_sort valid_instance function [])
  (arithmetic_raw_nat_two_boolean_type ind boolean).
Record arithmetic_bit_frame_input := {
 bit_frame_operation : bit_operation;
 bit_frame_addition : Ast.term;
 bit_frame_function : Ast.term
}.
Definition arithmetic_bit_frame_left boolean e first second :=
 Ast.mkApps e.(bit_frame_function) [Ast.tRel 0;arithmetic_raw_boolean boolean first;arithmetic_raw_boolean boolean second].
Definition arithmetic_bit_frame_right ind e first second :=
 let sum := arithmetic_raw_call e.(bit_frame_addition) (Ast.tRel 0) (Ast.tRel 0) in
 if bit_function e.(bit_frame_operation) first second then arithmetic_raw_next ind sum else sum.
Fixpoint arithmetic_bit_frame_boundary_checks declarations universes valid_sort valid_instance ind boolean e inputs :=
 match inputs with
 | [] => p_ret (Some tt)
 | (first,second)::rest =>
   direct_bind (arithmetic_worker_equation_check declarations universes valid_sort valid_instance ind
    (arithmetic_raw_eager_context ind) (arithmetic_bit_frame_left boolean e first second)
    (arithmetic_bit_frame_right ind e first second)) (fun _ =>
   arithmetic_bit_frame_boundary_checks declarations universes valid_sort valid_instance ind boolean e rest)
 end.
Definition arithmetic_bit_frame_inputs := [(false,false);(false,true);(true,false);(true,true)].
Definition arithmetic_bit_frame_check declarations universes valid_sort valid_instance ind boolean e :=
 direct_bind (arithmetic_validate_addition_term declarations universes valid_sort valid_instance ind e.(bit_frame_addition)) (fun _ =>
 direct_bind (arithmetic_nat_two_boolean_function_check declarations universes valid_sort valid_instance ind boolean e.(bit_frame_function)) (fun _ =>
 arithmetic_bit_frame_boundary_checks declarations universes valid_sort valid_instance ind boolean e arithmetic_bit_frame_inputs)).
Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations} (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 {key md boolean bmd} (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md))
 (bview : literal_block_view LiteralBool boolean bmd)
 (bfound : lookup_env Σ.1 boolean = Some (InductiveDecl bmd))
 valid_sort valid_instance
 (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u).

Lemma arithmetic_nat_two_boolean_function_check_correct function :
 exists result, arithmetic_nat_two_boolean_function_check declarations (template_universes Σ)
  valid_sort valid_instance (mkInd key 0) (mkInd boolean 0) function ↦ result /\
 match result with None => True | Some _ =>
 ∥ ∑ source, typing Σ [] source (arithmetic_nat_two_boolean_type key boolean) * (trans source = function) ∥ end.
Proof.
 unfold arithmetic_nat_two_boolean_function_check.
 change (arithmetic_raw_nat_two_boolean_type (mkInd key 0) (mkInd boolean 0))
  with (trans (arithmetic_nat_two_boolean_type key boolean)).
 eapply direct_check_correct with (Γ := []) (A := arithmetic_nat_two_boolean_type key boolean) (s := Sort.type1);
 [exact wfΣ|exact hInj|exact hNorm|exact hComparison| | | |].
 - exact (completed_direct_environment_contract wfΣ declarations translated).
 - exact (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated).
 - exact (arithmetic_nat_two_boolean_type_sorted wfΣ view found bview bfound [] localenv_nil).
 - exact (arithmetic_frame_infer_correct wfΣ hInj hHeads hNorm hComparison translated
    valid_sort valid_instance sorts instances [] function localenv_nil).
Qed.

Record arithmetic_bit_frame_certificate e := {
 bit_frame_source_addition : term;
 bit_frame_addition_typed : typing Σ [] bit_frame_source_addition (arithmetic_binary_type key);
 bit_frame_addition_erased : trans bit_frame_source_addition = e.(bit_frame_addition);
 bit_frame_addition_laws : arithmetic_open_addition_equations (Σ := Σ) (key := key) bit_frame_source_addition;
 bit_frame_source_function : term;
 bit_frame_function_typed : typing Σ [] bit_frame_source_function (arithmetic_nat_two_boolean_type key boolean);
 bit_frame_function_erased : trans bit_frame_source_function = e.(bit_frame_function);
 bit_frame_boundaries : forall first second, arithmetic_worker_conversion Σ (arithmetic_eager_context key) key
  (arithmetic_bit_frame_left (mkInd boolean 0) e first second) (arithmetic_bit_frame_right (mkInd key 0) e first second)
}.
Lemma arithmetic_bit_frame_equation_accepted lhs rhs :
 arithmetic_worker_equation_check declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) (arithmetic_raw_eager_context (mkInd key 0)) lhs rhs ↦ Some tt ->
 arithmetic_worker_conversion Σ (arithmetic_eager_context key) key lhs rhs.
Proof.
 intros checked. change (arithmetic_raw_eager_context (mkInd key 0)) with (trans_local (arithmetic_eager_context key)) in checked.
 destruct (arithmetic_worker_equation_check_sound_in_context wfΣ hInj hHeads hNorm hComparison translated
  valid_sort valid_instance sorts instances view found (arithmetic_eager_context key) lhs rhs
  (arithmetic_context view found [] localenv_nil) checked) as [[certificate pinned]].
 exact (arithmetic_worker_certificate_at_context _ _ _ certificate pinned).
Qed.

Lemma arithmetic_bit_frame_boundaries_correct e inputs :
 arithmetic_unit_validation_spec
 (arithmetic_bit_frame_boundary_checks declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) (mkInd boolean 0) e inputs)
 (forall first second, List.In (first,second) inputs ->
 arithmetic_worker_conversion Σ (arithmetic_eager_context key) key
  (arithmetic_bit_frame_left (mkInd boolean 0) e first second) (arithmetic_bit_frame_right (mkInd key 0) e first second)).
Proof.
 induction inputs as [|[first second] rest ih].
 - exists (Some tt);split;[apply hasdef_ret|intros b c impossible;contradiction].
 - cbn [arithmetic_bit_frame_boundary_checks].
   eapply arithmetic_unit_validation_bind.
   + eapply arithmetic_unit_validation_observed.
     * exact (arithmetic_worker_equation_check_total wfΣ hInj hHeads hNorm hComparison translated
        valid_sort valid_instance sorts instances view found _ _ _).
     * exact (arithmetic_bit_frame_equation_accepted _ _).
   + intro equation. eapply arithmetic_unit_validation_weaken;[|exact ih].
     intros equations b c [same|inside];[injection same as <- <-;exact equation|exact (equations b c inside)].
Qed.
Theorem arithmetic_bit_frame_check_correct e :
 arithmetic_unit_validation_spec
 (arithmetic_bit_frame_check declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) (mkInd boolean 0) e) (∥ arithmetic_bit_frame_certificate e ∥).
Proof.
 unfold arithmetic_bit_frame_check.
 eapply arithmetic_unit_validation_bind.
 - eapply arithmetic_unit_validation_observed.
   + exact (arithmetic_full_addition_validation_total wfΣ hInj hHeads hNorm hComparison translated
      view found valid_sort valid_instance sorts instances e.(bit_frame_addition)).
   + exact (arithmetic_full_addition_validation_sound wfΣ hInj hHeads hNorm hComparison translated
      view found valid_sort valid_instance sorts instances e.(bit_frame_addition)).
 - intros [[addition [[addition_typed addition_erased] addition_laws]]].
   eapply arithmetic_unit_validation_bind.
   + exact (arithmetic_nat_two_boolean_function_check_correct e.(bit_frame_function)).
   + intros [[frame [frame_typed frame_erased]]].
     eapply arithmetic_unit_validation_weaken;[|exact (arithmetic_bit_frame_boundaries_correct e arithmetic_bit_frame_inputs)].
     intros equations;apply sq.
     refine {| bit_frame_source_addition := addition; bit_frame_addition_typed := addition_typed;
      bit_frame_addition_erased := addition_erased; bit_frame_addition_laws := addition_laws;
      bit_frame_source_function := frame;bit_frame_function_typed := frame_typed;
      bit_frame_function_erased := frame_erased |}.
     intros b c;apply (equations b c);destruct b,c;cbv [arithmetic_bit_frame_inputs List.In];auto 10.
Qed.
Theorem arithmetic_bit_frame_check_sound e :
 arithmetic_bit_frame_check declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) (mkInd boolean 0) e ↦ Some tt -> ∥ arithmetic_bit_frame_certificate e ∥.
Proof.
 intros checked;destruct (arithmetic_bit_frame_check_correct e) as [result [run accepted]].
 rewrite (direct_hasdef_unique _ _ _ run checked) in accepted;exact accepted.
Qed.
Theorem arithmetic_bit_frame_check_total e :
 exists result, arithmetic_bit_frame_check declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) (mkInd boolean 0) e ↦ result.
Proof. destruct (arithmetic_bit_frame_check_correct e) as [result [run _]];eauto. Qed.
End Correctness.
