(* Distributed under the terms of the MIT license. *)
(** Register the actual measure worker, recursive proof mapper, and remainder
    dependencies before interpreting bitwise steps. Names choose candidates only. *)
From Stdlib Require Import Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.Common Require NatLit.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree
 PCUICNatLiteralShape PCUICNatLiteralSyntax PCUICNatLiteralTyping PCUICNatPredicates
 PCUICNatArithmetic PCUICNatBoolean PCUICNatChoice PCUICNatMeasureWorker PCUICLiftSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateNatMeasureWorkerSignature
 TemplateNatMeasureWorkerStep TemplateNatWorkerEquation TemplateNatWorkerConversion
 TemplateNatModWrapperRegistration TemplateNatWorkerEntryRegistration TemplateNatWorkerRegistration
 TemplateNatArithmeticValidation TemplateNatBooleanFrameValidation TemplateConversionFoundations
 TemplateDirectConversionModel TemplateConversionEnvironmentModel TemplateDirectCheck TemplateConversion.
From Partial Require Import Util Partial.
Local Open Scope type_scope.

From MetaRocq.Common Require Import NatArithmeticBits.
From MetaRocq.SafeChecker Require Import TemplateNatGcdWorkerRegistration TemplateNatBitFrameValidation TemplateNatBooleanValidation TemplateNatBitEqualityValidation.

Inductive arithmetic_bit_worker_case := bit_worker_left | bit_worker_right | bit_worker_step.
Definition arithmetic_bit_worker_positive c := match c with bit_worker_left => false | _ => true end.
Record arithmetic_bit_worker_input := {
 bit_bound : Ast.term; bit_function_term : Ast.term;
 bit_division : arithmetic_worker_entry_input;
 bit_remainder_core : arithmetic_worker_entry_input; bit_remainder : Ast.term;
 bit_equality : Ast.term; bit_worker_frame : arithmetic_bit_frame_input;
 bit_recursive_proof : Ast.term
}.
Definition arithmetic_bit_recursive_type key bound division :=
 arithmetic_predicate_call key bound
  (arithmetic_call key division (literal_nat_next key (tRel 2))
   (tNat (mkInd key 0) (NatLit.of_N 2))) (tRel 3).
Definition arithmetic_raw_bit_recursive_type ind bound division :=
 arithmetic_raw_call bound
  (arithmetic_raw_call division (arithmetic_raw_next ind (Ast.tRel 2)) (Ast.tNat ind (NatLit.of_N 2))) (Ast.tRel 3).
Definition arithmetic_bit_recursive_check declarations universes valid_sort valid_instance ind bound division proof :=
 direct_check declarations universes (arithmetic_raw_measure_step_context ind bound true)
  (arithmetic_frame_infer declarations universes valid_sort valid_instance proof
   (arithmetic_raw_measure_step_context ind bound true))
  (arithmetic_raw_bit_recursive_type ind bound division).
Definition arithmetic_raw_bit_worker_lhs ind function c :=
 Ast.mkApps function [arithmetic_raw_next ind (Ast.tRel 3);
  match c with bit_worker_left => Ast.tNat ind (NatLit.of_N 0) | _ => arithmetic_raw_next ind (Ast.tRel 2) end;
  match c with bit_worker_left => Ast.tRel 1 | bit_worker_right => Ast.tNat ind (NatLit.of_N 0)
   | bit_worker_step => arithmetic_raw_next ind (Ast.tRel 1) end;Ast.tRel 0].
Definition arithmetic_bit_recursive_rhs ind r :=
 let two := Ast.tNat ind (NatLit.of_N 2) in
 let x := arithmetic_raw_next ind (Ast.tRel 2) in
 let y := arithmetic_raw_next ind (Ast.tRel 1) in
 let half := fun z => arithmetic_raw_call r.(bit_division).(entry_function) z two in
 let parity := fun z => arithmetic_raw_call r.(bit_equality)
  (arithmetic_raw_call r.(bit_remainder) z two) (Ast.tNat ind (NatLit.of_N 1)) in
 Ast.mkApps r.(bit_worker_frame).(bit_frame_function)
  [Ast.mkApps r.(bit_function_term) [Ast.tRel 3;half x;half y;r.(bit_recursive_proof)];parity x;parity y].
Definition arithmetic_bit_worker_rhs ind r c :=
 match c with
 | bit_worker_left => if bit_function r.(bit_worker_frame).(bit_frame_operation) false true
   then Ast.tRel 1 else Ast.tNat ind (NatLit.of_N 0)
 | bit_worker_right => if bit_function r.(bit_worker_frame).(bit_frame_operation) true false
   then arithmetic_raw_next ind (Ast.tRel 2) else Ast.tNat ind (NatLit.of_N 0)
 | bit_worker_step => arithmetic_bit_recursive_rhs ind r
 end.
Fixpoint arithmetic_bit_worker_equation_checks declarations universes valid_sort valid_instance ind r cases :=
 match cases with
 | [] => p_ret (Some tt)
 | c::rest => direct_bind (arithmetic_worker_equation_check declarations universes valid_sort valid_instance ind
   (arithmetic_raw_measure_step_context ind r.(bit_bound) (arithmetic_bit_worker_positive c))
   (arithmetic_raw_bit_worker_lhs ind r.(bit_function_term) c) (arithmetic_bit_worker_rhs ind r c))
   (fun _ => arithmetic_bit_worker_equation_checks declarations universes valid_sort valid_instance ind r rest)
 end.
Definition arithmetic_bit_worker_cases := [bit_worker_left;bit_worker_right;bit_worker_step].
Definition arithmetic_bit_worker_check declarations universes valid_sort valid_instance ind boolean r :=
 if r.(bit_division).(entry_registration).(registration_quotient) then
 if r.(bit_remainder_core).(entry_registration).(registration_quotient) then p_ret None else
 direct_bind (arithmetic_measure_signature_check declarations universes valid_sort valid_instance ind r.(bit_bound) r.(bit_function_term)) (fun _ =>
 direct_bind (arithmetic_worker_entry_check declarations universes valid_sort valid_instance ind boolean r.(bit_division)) (fun _ =>
 direct_bind (arithmetic_mod_check declarations universes valid_sort valid_instance ind boolean r.(bit_remainder_core) r.(bit_remainder)) (fun _ =>
 direct_bind (arithmetic_bit_validate_boolean declarations universes valid_sort valid_instance ind boolean r.(bit_equality)) (fun _ =>
 direct_bind (arithmetic_bit_frame_check declarations universes valid_sort valid_instance ind boolean r.(bit_worker_frame)) (fun _ =>
 direct_bind (arithmetic_bit_recursive_check declarations universes valid_sort valid_instance ind r.(bit_bound)
  r.(bit_division).(entry_function) r.(bit_recursive_proof)) (fun _ =>
 arithmetic_bit_worker_equation_checks declarations universes valid_sort valid_instance ind r arithmetic_bit_worker_cases))))))
 else p_ret None.
Lemma arithmetic_bit_recursive_type_erasure key bound division :
 trans (arithmetic_bit_recursive_type key bound division) =
 arithmetic_raw_bit_recursive_type (mkInd key 0) (trans bound) (trans division).
Proof.
 unfold arithmetic_bit_recursive_type,arithmetic_raw_bit_recursive_type,arithmetic_predicate_call,
 arithmetic_call,arithmetic_apply,arithmetic_raw_call,arithmetic_raw_next.
 cbn [trans literal_nat_next]. try rewrite !AstUtils.mkApps_app;reflexivity.
Qed.
Record arithmetic_bit_worker_certificate {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) key boolean r := {
 bit_descriptor : arithmetic_measure_signature_witness Σ key r.(bit_bound) r.(bit_function_term);
 bit_division_certificate : arithmetic_worker_entry_certificate Σ key boolean r.(bit_division);
 bit_division_role : r.(bit_division).(entry_registration).(registration_quotient) = true;
 bit_remainder_certificate : arithmetic_mod_certificate Σ key boolean r.(bit_remainder_core) r.(bit_remainder);
 bit_remainder_role : r.(bit_remainder_core).(entry_registration).(registration_quotient) = false;
 bit_source_equality : term;
 bit_equality_typed : typing Σ [] bit_source_equality (arithmetic_boolean_binary_type key boolean);
 bit_equality_erased : trans bit_source_equality = r.(bit_equality);
 bit_equality_laws : arithmetic_bit_parity_equations (Σ := Σ) key boolean bit_source_equality;
 bit_worker_frame_certificate : arithmetic_bit_frame_certificate (Σ := Σ) (key := key) (boolean := boolean) r.(bit_worker_frame);
 bit_mapper : term;
 bit_mapper_typed : typing Σ (arithmetic_measure_step_context key (checked_measure_bound_function _ _ _ _ bit_descriptor) true)
  bit_mapper (arithmetic_bit_recursive_type key (checked_measure_bound_function _ _ _ _ bit_descriptor)
   (entry_source_function _ _ _ _ bit_division_certificate));
 bit_mapper_erased : trans bit_mapper = r.(bit_recursive_proof);
 bit_worker_equations : forall c, arithmetic_worker_conversion Σ
  (arithmetic_measure_step_context key (checked_measure_bound_function _ _ _ _ bit_descriptor) (arithmetic_bit_worker_positive c)) key
  (arithmetic_raw_bit_worker_lhs (mkInd key 0) r.(bit_function_term) c) (arithmetic_bit_worker_rhs (mkInd key 0) r c)
}.
Section Mapper.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations} (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 valid_sort valid_instance
 (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u)
 {key md} (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md))
 (sprop_valid : wf_sort Σ sSProp) bound division
 (bound_typed : typing Σ [] bound (arithmetic_predicate_binary_type key))
 (division_typed : typing Σ [] division (arithmetic_binary_type key)).

Lemma arithmetic_bit_recursive_type_sorted :
 typing Σ (arithmetic_measure_step_context key bound true)
  (arithmetic_bit_recursive_type key bound division) (tSort sSProp).
Proof.
 pose proof (arithmetic_measure_step_context_wf wfΣ view found bound true sprop_valid bound_typed) as local.
 unfold arithmetic_bit_recursive_type.
 apply (arithmetic_predicate_call_typing view found sprop_valid);
 [exact local|exact (arithmetic_predicate_closed_function wfΣ _ _ bound_typed local)| |].
 - apply (arithmetic_call_typing view found).
   + exact (arithmetic_closed_function wfΣ _ _ division_typed local).
   + apply (literal_rule_next_typing wfΣ _ key md view _ local found).
     exact (arithmetic_measure_variable _ 2 local eq_refl).
   + exact (type_Nat Σ _ key (NatLit.of_N 2) md view local found).
 - exact (arithmetic_measure_variable _ 3 local eq_refl).
Qed.

Theorem arithmetic_bit_recursive_check_correct proof :
 exists result, arithmetic_bit_recursive_check declarations (template_universes Σ)
  valid_sort valid_instance (mkInd key 0) (trans bound) (trans division) proof ↦ result /\
 match result with None => True | Some _ =>
 ∥ ∑ recovered, typing Σ (arithmetic_measure_step_context key bound true)
  recovered (arithmetic_bit_recursive_type key bound division) * (trans recovered = proof) ∥ end.
Proof.
 unfold arithmetic_bit_recursive_check.
 rewrite <- arithmetic_measure_step_context_erasure, <- arithmetic_bit_recursive_type_erasure.
 pose proof (arithmetic_measure_step_context_wf wfΣ view found bound true sprop_valid bound_typed) as local.
 pose proof (completed_direct_environment_contract wfΣ declarations translated) as environment.
 pose proof (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated) as comparison.
 eapply direct_check_correct with (Γ := arithmetic_measure_step_context key bound true)
  (A := arithmetic_bit_recursive_type key bound division) (s := sSProp);
 [exact wfΣ|exact hInj|exact hNorm|exact hComparison|exact environment|exact comparison| |].
 - exact arithmetic_bit_recursive_type_sorted.
 - exact (arithmetic_frame_infer_correct wfΣ hInj hHeads hNorm hComparison translated
    valid_sort valid_instance sorts instances _ proof local).
Qed.
End Mapper.

Section Registration.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations} (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 valid_sort valid_instance
 (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u)
 {key md} (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md))
 {boolean bmd} (bview : literal_block_view LiteralBool boolean bmd)
 (bfound : lookup_env Σ.1 boolean = Some (InductiveDecl bmd)).


Lemma arithmetic_bit_equations_correct r
 (descriptor : arithmetic_measure_signature_witness Σ key r.(bit_bound) r.(bit_function_term)) cases :
 arithmetic_unit_validation_spec
 (arithmetic_bit_worker_equation_checks declarations (template_universes Σ) valid_sort valid_instance (mkInd key 0) r cases)
 (forall c, List.In c cases -> arithmetic_worker_conversion Σ
  (arithmetic_measure_step_context key (checked_measure_bound_function _ _ _ _ descriptor) (arithmetic_bit_worker_positive c)) key
  (arithmetic_raw_bit_worker_lhs (mkInd key 0) r.(bit_function_term) c) (arithmetic_bit_worker_rhs (mkInd key 0) r c)).
Proof.
 induction cases as [|c rest ih].
 - exists (Some tt);split;[apply hasdef_ret|intros c impossible;contradiction].
 - cbn [arithmetic_bit_worker_equation_checks].
   eapply arithmetic_unit_validation_bind.
   + eapply arithmetic_unit_validation_observed.
     * exact (arithmetic_worker_equation_check_total wfΣ hInj hHeads hNorm hComparison translated
       valid_sort valid_instance sorts instances view found _ _ _).
     * intros executed. pose proof (arithmetic_measure_step_context_erasure key
        (checked_measure_bound_function _ _ _ _ descriptor) (arithmetic_bit_worker_positive c)) as erased.
       rewrite (checked_measure_bound_erasure _ _ _ _ descriptor) in erased.
       rewrite <- erased in executed.
       pose proof (arithmetic_measure_step_context_wf wfΣ view found _ (arithmetic_bit_worker_positive c)
        (checked_measure_sprop_valid _ _ _ _ descriptor) (checked_measure_bound_typing _ _ _ _ descriptor)) as local.
       destruct (arithmetic_worker_equation_check_sound_in_context wfΣ hInj hHeads hNorm hComparison
        translated valid_sort valid_instance sorts instances view found _ _ _ local executed) as [[equation same]].
       exact (arithmetic_worker_certificate_at_context _ _ _ equation same).
   + intro equation. eapply arithmetic_unit_validation_weaken;[|exact ih].
     intros equations c' [same|inside];[now subst c'|exact (equations c' inside)].
Qed.
Theorem arithmetic_bit_worker_check_correct r :
 arithmetic_unit_validation_spec
 (arithmetic_bit_worker_check declarations (template_universes Σ) valid_sort valid_instance (mkInd key 0) (mkInd boolean 0) r)
 (∥ arithmetic_bit_worker_certificate Σ key boolean r ∥).
Proof.
 unfold arithmetic_bit_worker_check.
 destruct (registration_quotient (entry_registration (bit_division r))) eqn:division_role;
 [|exists None;split;[apply hasdef_ret|exact I]].
 destruct (registration_quotient (entry_registration (bit_remainder_core r))) eqn:remainder_role;
 [exists None;split;[apply hasdef_ret|exact I]|].
 eapply arithmetic_unit_validation_bind.
 - exact (arithmetic_measure_signature_check_correct wfΣ hInj hHeads hNorm hComparison translated
    valid_sort valid_instance sorts instances view found _ _).
 - intros [descriptor]. eapply arithmetic_unit_validation_bind.
   + eapply arithmetic_unit_validation_observed.
     * exact (arithmetic_worker_entry_check_total wfΣ hInj hHeads hNorm hComparison translated view found bview bfound
        valid_sort valid_instance sorts instances _).
     * exact (arithmetic_worker_entry_check_sound wfΣ hInj hHeads hNorm hComparison translated view found bview bfound
        valid_sort valid_instance sorts instances _).
   + intros [division]. eapply arithmetic_unit_validation_bind.
     * eapply arithmetic_unit_validation_observed.
       -- exact (arithmetic_mod_check_total wfΣ hInj hHeads hNorm hComparison translated view found bview bfound
          valid_sort valid_instance sorts instances _ _).
       -- exact (arithmetic_mod_check_sound wfΣ hInj hHeads hNorm hComparison translated view found bview bfound
          valid_sort valid_instance sorts instances _ _).
     * intros [modulus]. eapply arithmetic_unit_validation_bind.
       -- eapply arithmetic_unit_validation_observed.
          ++ exact (arithmetic_bit_boolean_validation_total wfΣ hInj hHeads hNorm hComparison translated view found bview bfound
            valid_sort valid_instance sorts instances _).
          ++ exact (arithmetic_bit_boolean_validation_sound wfΣ hInj hHeads hNorm hComparison translated view found bview bfound
            valid_sort valid_instance sorts instances _).
       -- intros [[equal [[equal_typed equal_erased] equal_laws]]]. eapply arithmetic_unit_validation_bind.
          ++ exact (arithmetic_bit_frame_check_correct wfΣ hInj hHeads hNorm hComparison translated view found bview bfound
             valid_sort valid_instance sorts instances _).
          ++ intros [frame].
             pose proof (arithmetic_bit_recursive_check_correct wfΣ hInj hHeads hNorm hComparison translated
              valid_sort valid_instance sorts instances view found (checked_measure_sprop_valid _ _ _ _ descriptor)
              (checked_measure_bound_function _ _ _ _ descriptor) (entry_source_function _ _ _ _ division)
              (checked_measure_bound_typing _ _ _ _ descriptor) (entry_function_typed _ _ _ _ division)
              r.(bit_recursive_proof)) as mapper_checked.
             rewrite (checked_measure_bound_erasure _ _ _ _ descriptor), (entry_function_erased _ _ _ _ division) in mapper_checked.
             eapply arithmetic_unit_validation_bind;[exact mapper_checked|].
             intros [[mapper [mapper_typed mapper_erased]]].
             eapply arithmetic_unit_validation_weaken;[|exact (arithmetic_bit_equations_correct r descriptor arithmetic_bit_worker_cases)].
             intros equations;apply sq.
             refine {| bit_descriptor := descriptor;bit_division_certificate := division;bit_division_role := division_role;
              bit_remainder_certificate := modulus;bit_remainder_role := remainder_role;
              bit_source_equality := equal;bit_equality_typed := equal_typed;bit_equality_erased := equal_erased;
              bit_equality_laws := equal_laws;bit_worker_frame_certificate := frame;
              bit_mapper := mapper;bit_mapper_typed := mapper_typed;bit_mapper_erased := mapper_erased |}.
             intro c;apply (equations c);destruct c;cbv [arithmetic_bit_worker_cases List.In];auto.
Qed.
Theorem arithmetic_bit_worker_check_sound r :
 arithmetic_bit_worker_check declarations (template_universes Σ) valid_sort valid_instance (mkInd key 0) (mkInd boolean 0) r ↦ Some tt ->
 ∥ arithmetic_bit_worker_certificate Σ key boolean r ∥.
Proof.
 intro executed;destruct (arithmetic_bit_worker_check_correct r) as [result [run accepted]].
 rewrite (direct_hasdef_unique _ _ _ run executed) in accepted;exact accepted.
Qed.
Theorem arithmetic_bit_worker_check_total r :
 exists result, arithmetic_bit_worker_check declarations (template_universes Σ) valid_sort valid_instance
 (mkInd key 0) (mkInd boolean 0) r ↦ result.
Proof. destruct (arithmetic_bit_worker_check_correct r) as [result [run _]];eauto. Qed.
End Registration.
