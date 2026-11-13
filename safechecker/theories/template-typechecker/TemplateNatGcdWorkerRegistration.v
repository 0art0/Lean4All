(* Distributed under the terms of the MIT license. *)
(** Register the actual measure worker, recursive proof mapper, and remainder
    dependency before interpreting gcd steps. Names choose candidates only. *)
From Stdlib Require Import Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.Common Require NatLit.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree
 PCUICNatLiteralShape PCUICNatLiteralSyntax PCUICNatLiteralTyping PCUICNatPredicates
 PCUICNatArithmetic PCUICNatChoice PCUICNatMeasureWorker PCUICLiftSubst.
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

Record arithmetic_gcd_worker_input := {
 gcd_bound : Ast.term;
 gcd_function : Ast.term;
 gcd_remainder_core : arithmetic_worker_entry_input;
 gcd_remainder : Ast.term;
 gcd_recursive_proof : Ast.term
}.
Definition arithmetic_gcd_recursive_type key bound remainder :=
 arithmetic_predicate_call key bound
  (arithmetic_call key remainder (tRel 1) (literal_nat_next key (tRel 2))) (tRel 3).
Definition arithmetic_raw_gcd_recursive_type ind bound remainder :=
 arithmetic_raw_call bound
  (arithmetic_raw_call remainder (Ast.tRel 1) (arithmetic_raw_next ind (Ast.tRel 2))) (Ast.tRel 3).
Definition arithmetic_gcd_recursive_check declarations universes valid_sort valid_instance
 ind bound remainder proof :=
 direct_check declarations universes (arithmetic_raw_measure_step_context ind bound true)
  (arithmetic_frame_infer declarations universes valid_sort valid_instance proof
   (arithmetic_raw_measure_step_context ind bound true))
  (arithmetic_raw_gcd_recursive_type ind bound remainder).
Definition arithmetic_gcd_recursive_rhs ind r :=
 Ast.mkApps r.(gcd_function) [Ast.tRel 3;
  arithmetic_raw_call r.(gcd_remainder) (Ast.tRel 1) (arithmetic_raw_next ind (Ast.tRel 2));
  arithmetic_raw_next ind (Ast.tRel 2);r.(gcd_recursive_proof)].
Definition arithmetic_gcd_worker_check declarations universes valid_sort valid_instance ind boolean r :=
 if r.(gcd_remainder_core).(entry_registration).(registration_quotient) then p_ret None else
 direct_bind (arithmetic_measure_signature_check declarations universes valid_sort valid_instance
  ind r.(gcd_bound) r.(gcd_function)) (fun _ =>
 direct_bind (arithmetic_mod_check declarations universes valid_sort valid_instance ind boolean
  r.(gcd_remainder_core) r.(gcd_remainder)) (fun _ =>
 direct_bind (arithmetic_gcd_recursive_check declarations universes valid_sort valid_instance
  ind r.(gcd_bound) r.(gcd_remainder) r.(gcd_recursive_proof)) (fun _ =>
 direct_bind (arithmetic_worker_equation_check declarations universes valid_sort valid_instance ind
  (arithmetic_raw_measure_step_context ind r.(gcd_bound) false)
  (arithmetic_raw_measure_step_lhs ind r.(gcd_function) false) (Ast.tRel 1)) (fun _ =>
 arithmetic_worker_equation_check declarations universes valid_sort valid_instance ind
  (arithmetic_raw_measure_step_context ind r.(gcd_bound) true)
  (arithmetic_raw_measure_step_lhs ind r.(gcd_function) true) (arithmetic_gcd_recursive_rhs ind r))))).

Lemma arithmetic_gcd_recursive_type_erasure key bound remainder :
 trans (arithmetic_gcd_recursive_type key bound remainder) =
 arithmetic_raw_gcd_recursive_type (mkInd key 0) (trans bound) (trans remainder).
Proof.
 unfold arithmetic_gcd_recursive_type,arithmetic_raw_gcd_recursive_type,
  arithmetic_predicate_call,arithmetic_call,arithmetic_apply,arithmetic_raw_call,arithmetic_raw_next.
 cbn [trans literal_nat_next]. try rewrite !AstUtils.mkApps_app;reflexivity.
Qed.

(** Sequencing checks whose recovery evidence is used only in Prop. *)
Definition arithmetic_unit_validation_spec (p : partial (option unit)) (P : Prop) : Prop :=
 exists result, p ↦ result /\ match result with None => True | Some _ => P end.
Lemma arithmetic_unit_validation_bind p q P Q :
 arithmetic_unit_validation_spec p P -> (P -> arithmetic_unit_validation_spec q Q) ->
 arithmetic_unit_validation_spec (direct_bind p (fun _ => q)) Q.
Proof.
 intros [[[]|] [first accepted]] next.
 - destruct (next accepted) as [result [second sound]]. exists result;split;
   [eapply direct_bind_some;[exact first|exact second]|exact sound].
 - exists None;split;[now apply direct_bind_none|exact I].
Qed.
Lemma arithmetic_unit_validation_weaken p P Q :
 (P -> Q) -> arithmetic_unit_validation_spec p P -> arithmetic_unit_validation_spec p Q.
Proof.
 intros map [[[]|] [executed accepted]];eexists;split;[exact executed|now apply map|exact executed|exact I].
Qed.
Lemma arithmetic_unit_validation_observed p P :
 (exists result, p ↦ result) -> (p ↦ Some tt -> P) -> arithmetic_unit_validation_spec p P.
Proof.
 intros [[[]|] executed] sound; eexists;split;[exact executed|now apply sound|exact executed|exact I].
Qed.

Record arithmetic_gcd_worker_certificate {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) key boolean r := {
 gcd_descriptor : arithmetic_measure_signature_witness Σ key r.(gcd_bound) r.(gcd_function);
 gcd_remainder_certificate : arithmetic_mod_certificate Σ key boolean r.(gcd_remainder_core) r.(gcd_remainder);
 gcd_remainder_role : r.(gcd_remainder_core).(entry_registration).(registration_quotient) = false;
 gcd_mapper : term;
 gcd_mapper_typed : typing Σ
  (arithmetic_measure_step_context key (checked_measure_bound_function _ _ _ _ gcd_descriptor) true)
  gcd_mapper (arithmetic_gcd_recursive_type key (checked_measure_bound_function _ _ _ _ gcd_descriptor)
   (mod_source_function _ _ _ _ _ gcd_remainder_certificate));
 gcd_mapper_erased : trans gcd_mapper = r.(gcd_recursive_proof);
 gcd_zero_equation : arithmetic_worker_conversion Σ
  (arithmetic_measure_step_context key (checked_measure_bound_function _ _ _ _ gcd_descriptor) false) key
  (arithmetic_raw_measure_step_lhs (mkInd key 0) r.(gcd_function) false) (Ast.tRel 1);
 gcd_successor_equation : arithmetic_worker_conversion Σ
  (arithmetic_measure_step_context key (checked_measure_bound_function _ _ _ _ gcd_descriptor) true) key
  (arithmetic_raw_measure_step_lhs (mkInd key 0) r.(gcd_function) true)
  (arithmetic_gcd_recursive_rhs (mkInd key 0) r)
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
 (sprop_valid : wf_sort Σ sSProp) bound remainder
 (bound_typed : typing Σ [] bound (arithmetic_predicate_binary_type key))
 (remainder_typed : typing Σ [] remainder (arithmetic_binary_type key)).

Lemma arithmetic_gcd_recursive_type_sorted :
 typing Σ (arithmetic_measure_step_context key bound true)
  (arithmetic_gcd_recursive_type key bound remainder) (tSort sSProp).
Proof.
 pose proof (arithmetic_measure_step_context_wf wfΣ view found bound true sprop_valid bound_typed) as local.
 unfold arithmetic_gcd_recursive_type.
 apply (arithmetic_predicate_call_typing view found sprop_valid);
 [exact local|exact (arithmetic_predicate_closed_function wfΣ _ _ bound_typed local)| |].
 - apply (arithmetic_call_typing view found).
   + exact (arithmetic_closed_function wfΣ _ _ remainder_typed local).
   + exact (arithmetic_measure_variable _ 1 local eq_refl).
   + apply (literal_rule_next_typing wfΣ _ key md view _ local found).
     exact (arithmetic_measure_variable _ 2 local eq_refl).
 - exact (arithmetic_measure_variable _ 3 local eq_refl).
Qed.

Theorem arithmetic_gcd_recursive_check_correct proof :
 exists result, arithmetic_gcd_recursive_check declarations (template_universes Σ)
  valid_sort valid_instance (mkInd key 0) (trans bound) (trans remainder) proof ↦ result /\
 match result with None => True | Some _ =>
 ∥ ∑ recovered, typing Σ (arithmetic_measure_step_context key bound true)
  recovered (arithmetic_gcd_recursive_type key bound remainder) * (trans recovered = proof) ∥ end.
Proof.
 unfold arithmetic_gcd_recursive_check.
 rewrite <- arithmetic_measure_step_context_erasure, <- arithmetic_gcd_recursive_type_erasure.
 pose proof (arithmetic_measure_step_context_wf wfΣ view found bound true sprop_valid bound_typed) as local.
 pose proof (completed_direct_environment_contract wfΣ declarations translated) as environment.
 pose proof (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated) as comparison.
 eapply direct_check_correct with (Γ := arithmetic_measure_step_context key bound true)
  (A := arithmetic_gcd_recursive_type key bound remainder) (s := sSProp);
 [exact wfΣ|exact hInj|exact hNorm|exact hComparison|exact environment|exact comparison| |].
 - exact arithmetic_gcd_recursive_type_sorted.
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

Lemma arithmetic_gcd_equation_accepted raw_bound raw_worker
 (descriptor : arithmetic_measure_signature_witness Σ key raw_bound raw_worker) positive rhs :
 arithmetic_worker_equation_check declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) (arithmetic_raw_measure_step_context (mkInd key 0) raw_bound positive)
  (arithmetic_raw_measure_step_lhs (mkInd key 0) raw_worker positive) rhs ↦ Some tt ->
 arithmetic_worker_conversion Σ
  (arithmetic_measure_step_context key (checked_measure_bound_function _ _ _ _ descriptor) positive) key
  (arithmetic_raw_measure_step_lhs (mkInd key 0) raw_worker positive) rhs.
Proof.
 intros executed.
 pose proof (arithmetic_measure_step_context_erasure key
  (checked_measure_bound_function _ _ _ _ descriptor) positive) as erased.
 rewrite (checked_measure_bound_erasure _ _ _ _ descriptor) in erased.
 rewrite <- erased in executed.
 pose proof (arithmetic_measure_step_context_wf wfΣ view found
  (checked_measure_bound_function _ _ _ _ descriptor) positive
  (checked_measure_sprop_valid _ _ _ _ descriptor)
  (checked_measure_bound_typing _ _ _ _ descriptor)) as local.
 destruct (arithmetic_worker_equation_check_sound_in_context wfΣ hInj hHeads hNorm hComparison
  translated valid_sort valid_instance sorts instances view found _ _ _ local executed)
  as [[equation same]].
 exact (arithmetic_worker_certificate_at_context _ _ _ equation same).
Qed.

Theorem arithmetic_gcd_worker_check_correct r :
 arithmetic_unit_validation_spec
  (arithmetic_gcd_worker_check declarations (template_universes Σ) valid_sort valid_instance
   (mkInd key 0) (mkInd boolean 0) r)
  (∥ arithmetic_gcd_worker_certificate Σ key boolean r ∥).
Proof.
 unfold arithmetic_gcd_worker_check.
 destruct (registration_quotient (entry_registration (gcd_remainder_core r))) eqn:role.
 { exists None;split;[apply hasdef_ret|exact I]. }
 eapply arithmetic_unit_validation_bind with
  (P := ∥ arithmetic_measure_signature_witness Σ key r.(gcd_bound) r.(gcd_function) ∥).
 - exact (arithmetic_measure_signature_check_correct wfΣ hInj hHeads hNorm hComparison
    translated valid_sort valid_instance sorts instances view found _ _).
 - intros [descriptor].
   eapply arithmetic_unit_validation_bind with
    (P := ∥ arithmetic_mod_certificate Σ key boolean r.(gcd_remainder_core) r.(gcd_remainder) ∥).
   + eapply arithmetic_unit_validation_observed.
     * exact (arithmetic_mod_check_total wfΣ hInj hHeads hNorm hComparison translated view found
        bview bfound valid_sort valid_instance sorts instances _ _).
     * exact (arithmetic_mod_check_sound wfΣ hInj hHeads hNorm hComparison translated view found
        bview bfound valid_sort valid_instance sorts instances _ _).
   + intros [modulus].
     pose proof (arithmetic_gcd_recursive_check_correct wfΣ hInj hHeads hNorm hComparison
      translated valid_sort valid_instance sorts instances view found
      (checked_measure_sprop_valid _ _ _ _ descriptor)
      (checked_measure_bound_function _ _ _ _ descriptor) (mod_source_function _ _ _ _ _ modulus)
      (checked_measure_bound_typing _ _ _ _ descriptor) (mod_function_typed _ _ _ _ _ modulus)
      r.(gcd_recursive_proof)) as mapper_checked.
     rewrite (checked_measure_bound_erasure _ _ _ _ descriptor),
      (mod_function_erased _ _ _ _ _ modulus) in mapper_checked.
     eapply arithmetic_unit_validation_bind;[exact mapper_checked|].
     intros [[mapper [mapper_typed mapper_erased]]].
     eapply arithmetic_unit_validation_bind with
      (P := arithmetic_worker_conversion Σ
       (arithmetic_measure_step_context key (checked_measure_bound_function _ _ _ _ descriptor) false) key
       (arithmetic_raw_measure_step_lhs (mkInd key 0) r.(gcd_function) false) (Ast.tRel 1)).
     * eapply arithmetic_unit_validation_observed.
       -- exact (arithmetic_worker_equation_check_total wfΣ hInj hHeads hNorm hComparison
           translated valid_sort valid_instance sorts instances view found _ _ _).
       -- exact (arithmetic_gcd_equation_accepted _ _ descriptor false _).
     * intros zero.
       eapply arithmetic_unit_validation_weaken.
       2:{ eapply arithmetic_unit_validation_observed.
           - exact (arithmetic_worker_equation_check_total wfΣ hInj hHeads hNorm hComparison
              translated valid_sort valid_instance sorts instances view found _ _ _).
           - exact (arithmetic_gcd_equation_accepted _ _ descriptor true _). }
       intros successor. apply sq.
       exact {| gcd_descriptor := descriptor; gcd_remainder_certificate := modulus;
        gcd_remainder_role := role; gcd_mapper := mapper; gcd_mapper_typed := mapper_typed;
        gcd_mapper_erased := mapper_erased; gcd_zero_equation := zero; gcd_successor_equation := successor |}.
Qed.

Theorem arithmetic_gcd_worker_check_sound r :
 arithmetic_gcd_worker_check declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) (mkInd boolean 0) r ↦ Some tt ->
 ∥ arithmetic_gcd_worker_certificate Σ key boolean r ∥.
Proof.
 intros executed. destruct (arithmetic_gcd_worker_check_correct r) as [result [computed sound]].
 assert (same : result = Some tt) by (eapply direct_hasdef_unique;[exact computed|exact executed]).
 now subst result.
Qed.
Lemma arithmetic_gcd_worker_check_total r :
 exists result, arithmetic_gcd_worker_check declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) (mkInd boolean 0) r ↦ result.
Proof. destruct (arithmetic_gcd_worker_check_correct r) as [result [computed _]]. now exists result. Qed.
End Registration.
